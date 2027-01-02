! Call CUCALLN, which calls the whole convection scheme, on made-up columns. Written for this project.
! Usage: call OUTPUT_FILE. Double precision only.
!
! The routine at the end of this file stands between CUCALLN and CUMASTRN. It writes down the arguments and calls the real
! one. There are four runs of the same 40 columns with other rates of change. In the first, radiation is computed in
! every step. The others are steps 0, 1 and 3 with radiation in every fourth step, and what is kept for the radiation goes
! from one to the next. In the last two the pressure for the fluxes differs from that for the scheme, as in the model, where
! the ground pressure changes in the step.
program call
  use parkind1, only : jpim, jprb
  use yomcst, only : rcpd, retv, rg, rlvtt, rlstt, ra, rpi
  use yom_ygfl, only : type_gfld
  use yomchem, only : tchem
  use yoerad, only : terad
  use yomct3, only : nstep
  use yomphyder, only : state_type
  use model_physics_ecmwf_mod, only : model_physics_ecmwf_type
  use model_physics_simplinear_mod, only : model_physics_simplinear_type
  use spp_mod, only : tspp_config
  use columns, only : nc, nl, u, rand, put
  use moist_air, only : make_air
  use record, only : first, int1, real1, real2
  implicit none
  type(model_physics_ecmwf_type) :: ec
  type(model_physics_simplinear_type) :: linear
  type(type_gfld) :: gfl
  type(tchem) :: chem
  type(terad) :: rad
  type(tspp_config) :: spp
  type(state_type) :: cml, loc, dyn
  integer(kind=jpim), parameter :: nt = 1, steps(0:3) = [0, 0, 1, 3]
  integer(kind=jpim) :: i, k, run
  integer(kind=jpim), dimension(nc) :: topc, basec, ktype, kbot, ktop, kbotsc, kbot_l, ktop_l
  logical, dimension(nc) :: land, cum, sc, cum_l, shallow
  real(kind=jprb) :: dt, x
  real(kind=jprb), dimension(nc,nl) :: t, q, wu, wv, geo, qs, cloud, omega, aero, p, lu, plude, mfu, mfd, lrain, mfude, mfdde, &
    & diss
  real(kind=jprb), dimension(nc,nl+1) :: ph, phm, geoh, heat, moisture, difcq, difcs, fhpcl, fhpcn, fplcl, fplcn, strcu, strcv, &
    & fcqlf, fcqif
  real(kind=jprb) :: pludeli(nc,nl,4), snde(nc,nl,2), rsud(nc,nl,2), tracer(nc,nl,nt), tentr(nc,nl,nt), scav(nt), &
    & perturb(nc,1)
  real(kind=jprb), dimension(nc) :: stress, area, pattern, arprc, cape, wmean, vdis
  character(len=512) :: path

  call get_command_argument(1, path)
  call make_air(ph, geoh, geo, t, q, qs, heat, moisture, stress)
  p = 0.5_jprb * (ph(:,1:nl) + ph(:,2:))
  ! The levels where the model looks for clouds, as in sucumf.F90, but for the air of column 1.
  associate (cumf => ec%yrecumf)
    cumf%njkt1 = count(p(1,:) <= 3.5e4_jprb) + 1; cumf%njkt2 = count(p(1,:) <= 6.0e3_jprb) + 1
    cumf%njkt3 = min(nl - 2, count(p(1,:) <= 9.5e4_jprb) + 1); cumf%njkt5 = count(p(1,:) <= 5.0e4_jprb) + 1
    cumf%njkt7 = count(p(1,:) <= 1.0e4_jprb) + 1
  end associate
  open(newunit=u, file=trim(path), status='replace', action='write')
  call put('const', 0, 0, rcpd); call put('const', 1, 0, retv); call put('const', 2, 0, rg); call put('const', 3, 0, rlvtt)
  call put('const', 4, 0, rlstt); call put('const', 5, 0, real(ec%yrecumf%njkt2, jprb))
  call put('const', 6, 0, ec%yrecnd%repqmi)
  perturb = 0.0_jprb; cloud = 0.0_jprb; aero = 0.0_jprb; pattern = 1.0_jprb; tracer = 0.0_jprb; scav = 0.0_jprb
  shallow = .true.; tentr = 0.0_jprb
  ! Old values that the first run must replace.
  arprc = 1.0e-3_jprb; topc = 20; basec = 58
  allocate(cml%u(nc,nl), cml%v(nc,nl), cml%t(nc,nl), cml%q(nc,nl))
  loc = cml; dyn = cml
  do run = 0, 3
    first = nc * run; nstep = steps(run); rad%nradfr = merge(1, 4, run == 0)
    dt = merge(900.0_jprb, 3600.0_jprb, mod(run, 2) == 0)
    ! The first run leaves nothing to the others.
    if (run == 1) then
      arprc = 0.0_jprb; topc = 1; basec = 1
    end if
    phm = ph
    do i = 1, nc
      if (run > 1) phm(i,:) = ph(i,:) * (1.0_jprb + 4.0e-3_jprb * (rand() - 0.5_jprb))
      land(i) = rand() < 0.5_jprb
      area(i) = (80.0_jprb * 4000.0_jprb**rand() / (2.0_jprb * ra))**2 / rpi
      x = 3.0e-4_jprb * (rand() - 0.15_jprb)
      do k = 1, nl
        wu(i,k) = 30.0_jprb * (rand() - 0.5_jprb); wv(i,k) = 20.0_jprb * (rand() - 0.5_jprb)
        omega(i,k) = -1.5_jprb * rand()
        dyn%t(i,k) = 2.0e-4_jprb * (rand() - 0.5_jprb); dyn%q(i,k) = 1.0e-7_jprb * (rand() - 0.3_jprb)
        cml%t(i,k) = dyn%t(i,k) + x * rand(); cml%q(i,k) = dyn%q(i,k) + 0.3e-3_jprb * x * rand()
        cml%u(i,k) = 1.0e-4_jprb * (rand() - 0.5_jprb); cml%v(i,k) = 1.0e-4_jprb * (rand() - 0.5_jprb)
        ! In some places the other processes take more vapour than there is.
        if (mod(i, 5) == 2 .and. k < 20) cml%q(i,k) = -2.0_jprb * q(i,k) / dt * rand()
      end do
    end do
    call real2('t0', t); call real2('q0', q); call real2('u0', wu); call real2('v0', wv); call real2('p', p)
    call real2('ph', phm); call real2('ct', cml%t); call real2('cq', cml%q); call real2('cu', cml%u); call real2('cv', cml%v)
    call real1('arprc0', arprc); call int1('topc0', topc); call int1('basec0', basec)
    call put('step', 0, run, dt); call put('step', 1, run, real(nstep, jprb)); call put('step', 2, run, real(rad%nradfr, jprb))
    call cucalln(rad, linear, ec, gfl, chem, spp, 1, nc, nc, 0, nl, land, .false., dt, 1.0_jprb, t, q, wu, wv, cloud, omega, &
      & moisture, heat, phm, p, ph, geo, geoh, area, pattern, perturb, cml, loc, dyn, arprc, topc, basec, ktype, kbot, ktop, &
      & kbotsc, cum, sc, kbot_l, ktop_l, cum_l, shallow, aero, lu, plude, pludeli, snde, mfu, mfd, difcq, difcs, fhpcl, fhpcn, &
      & fplcl, fplcn, lrain, rsud, strcu, strcv, fcqlf, fcqif, mfude, mfdde, cape, wmean, vdis, diss, nt, tracer, tentr, scav)
    call real1('vdis', vdis); call real1('arprc', arprc); call int1('topc', topc); call int1('basec', basec)
    call real2('difcq', difcq); call real2('difcs', difcs); call real2('fhpcl', fhpcl); call real2('fhpcn', fhpcn)
    call real2('strcu', strcu); call real2('strcv', strcv); call real2('fcqlf', fcqlf); call real2('fcqif', fcqif)
    call real2('lt', loc%t); call real2('lq', loc%q); call real2('lu', loc%u); call real2('lv', loc%v)
  end do
  close(u)
end program call

subroutine cumastrn(ydml_phy_slin, ydml_phy_ec, ygfl, ydchem, ydspp_config, kidia, kfdia, klon, klev, ldland, ptsphy, &
    & pten, pqen, puen, pven, plitot, pvervel, pqsen, pqhfl, pahfs, pap, paph, pgeo, pgeoh, pgaw, pcuconvca, pgp2dspp, &
    & ptent, ptenq, ptenu, ptenv, ptenta, ptenqa, ldcum, ktype, kcbot, kctop, ldcum_lig, kcbot_lig, kctop_lig, kbotsc, &
    & ldsc, ldshcv, plcrit_aer, ptu, pqu, plu, plude, pludeli, psnde, penth, pmflxr, pmflxs, prain, plrain, prsud, &
    & pmfu, pmfd, pmfude_rate, pmfdde_rate, pcape, pwmean, pvdiscu, pdiss, ktrac, pcen, ptenc, pscav)
  use parkind1, only : jpim, jprb
  use yom_ygfl, only : type_gfld
  use yomchem, only : tchem
  use model_physics_ecmwf_mod, only : model_physics_ecmwf_type
  use model_physics_simplinear_mod, only : model_physics_simplinear_type
  use spp_mod, only : tspp_config
  use record, only : int1, real1, real2, log1
  implicit none
  type(model_physics_ecmwf_type) :: ydml_phy_ec
  type(model_physics_simplinear_type) :: ydml_phy_slin
  type(type_gfld) :: ygfl
  type(tchem) :: ydchem
  type(tspp_config) :: ydspp_config
  integer(kind=jpim) :: kidia, kfdia, klon, klev, ktrac, ktype(klon), kcbot(klon), kctop(klon), kcbot_lig(klon), &
    & kctop_lig(klon), kbotsc(klon)
  logical :: ldland(klon), ldcum(klon), ldcum_lig(klon), ldsc(klon), ldshcv(klon)
  real(kind=jprb) :: ptsphy, pten(klon,klev), pqen(klon,klev), puen(klon,klev), pven(klon,klev), plitot(klon,klev), &
    & pvervel(klon,klev), pqsen(klon,klev), pqhfl(klon,klev+1), pahfs(klon,klev+1), pap(klon,klev), paph(klon,klev+1), &
    & pgeo(klon,klev), pgeoh(klon,klev+1), pgaw(klon), pcuconvca(klon), pgp2dspp(klon,ydspp_config%sm%nrftotal), &
    & ptent(klon,klev), ptenq(klon,klev), ptenu(klon,klev), ptenv(klon,klev), ptenta(klon,klev), ptenqa(klon,klev), &
    & plcrit_aer(klon,klev), ptu(klon,klev), pqu(klon,klev), plu(klon,klev), plude(klon,klev), pludeli(klon,klev,4), &
    & psnde(klon,klev,2), penth(klon,klev), pmflxr(klon,klev+1), pmflxs(klon,klev+1), prain(klon), plrain(klon,klev), &
    & prsud(klon,klev,2), pmfu(klon,klev), pmfd(klon,klev), pmfude_rate(klon,klev), pmfdde_rate(klon,klev), &
    & pcape(klon), pwmean(klon), pvdiscu(klon), pdiss(klon,klev), pcen(klon,klev,ktrac), ptenc(klon,klev,ktrac), &
    & pscav(ktrac)
  call real2('t', pten); call real2('q', pqen); call real2('u', puen); call real2('v', pven); call real2('qs', pqsen)
  call real_cumastrn(ydml_phy_slin, ydml_phy_ec, ygfl, ydchem, ydspp_config, kidia, kfdia, klon, klev, ldland, ptsphy, &
    & pten, pqen, puen, pven, plitot, pvervel, pqsen, pqhfl, pahfs, pap, paph, pgeo, pgeoh, pgaw, pcuconvca, pgp2dspp, &
    & ptent, ptenq, ptenu, ptenv, ptenta, ptenqa, ldcum, ktype, kcbot, kctop, ldcum_lig, kcbot_lig, kctop_lig, kbotsc, &
    & ldsc, ldshcv, plcrit_aer, ptu, pqu, plu, plude, pludeli, psnde, penth, pmflxr, pmflxs, prain, plrain, prsud, &
    & pmfu, pmfd, pmfude_rate, pmfdde_rate, pcape, pwmean, pvdiscu, pdiss, ktrac, pcen, ptenc, pscav)
  call log1('cum', ldcum); call int1('base', kcbot); call int1('top', kctop); call real1('rain', prain)
  call real2('tent', ptent); call real2('tenq', ptenq); call real2('tenu', ptenu); call real2('tenv', ptenv)
  call real2('qu', pqu); call real2('lup', plu); call real2('mfu', pmfu); call real2('flxr', pmflxr); call real2('flxs', pmflxs)
  call real2('liquid', pludeli(:,:,1)); call real2('ice', pludeli(:,:,2)); call real2('rains', psnde(:,:,1))
  call real2('snows', psnde(:,:,2)); call real2('plude', plude)
end subroutine cumastrn
