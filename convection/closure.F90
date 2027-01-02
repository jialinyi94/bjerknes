! Call CUMASTRN, which calls the other routines of the convection scheme, on made-up columns. Written for this project.
! Usage: closure OUTPUT_FILE SECOND_FILE. The first file is for what happens up to the call of CUFLXN, the second for the
! rest. Double precision only.
!
! CUMASTRN returns the mass fluxes only after CUFLXN has changed them. So build.sh compiles seven routines under the names
! REAL_CUBASEN and so on, and the routines at the end of this file stand between them and CUMASTRN. They write down the
! arguments and call the real ones.
!
! There are four runs with 40 columns each. The air is that of the comparison of CUBASEN, with two changes. In one of
! three columns of each run the air at the middle levels is dry, which helps the downdraught to form. In one of ten
! columns dry air lies below a moist layer and warm dry air above it, so that mid-level convection is possible. The time
! step, the distances between the grid points, the tendencies and the winds differ from run to run. In the last run
! clouds up to 600 hPa deep count as shallow, not 200 hPa, because thinner clouds seldom have a downdraught here.
module record
  use parkind1, only : jpim, jprb
  use columns, only : nc, nl, put
  implicit none
  integer(kind=jpim) :: first = 0, second
contains

  subroutine real1(name, a)
    character(len=*), intent(in) :: name
    real(kind=jprb), intent(in) :: a(nc)
    integer(kind=jpim) :: i
    do i = 1, nc
      call put(name, 0, first + i, a(i))
    end do
  end subroutine real1

  subroutine int1(name, a)
    character(len=*), intent(in) :: name
    integer(kind=jpim), intent(in) :: a(nc)
    call real1(name, real(a, jprb))
  end subroutine int1

  subroutine log1(name, a)
    character(len=*), intent(in) :: name
    logical, intent(in) :: a(nc)
    call real1(name, merge(1.0_jprb, 0.0_jprb, a))
  end subroutine log1

  subroutine real2(name, a)
    character(len=*), intent(in) :: name
    real(kind=jprb), intent(in) :: a(:,:)
    integer(kind=jpim) :: i, k
    do i = 1, nc
      do k = 1, size(a, 2)
        call put(name, k - 1, first + i, a(i,k))
      end do
    end do
  end subroutine real2

end module record

program closure
  use parkind1, only : jpim, jprb
  use yomcst, only : rcpd, retv, rd, rg, rlvtt, ra, rpi
  use yom_ygfl, only : type_gfld
  use yomchem, only : tchem
  use model_physics_ecmwf_mod, only : model_physics_ecmwf_type
  use model_physics_simplinear_mod, only : model_physics_simplinear_type
  use spp_mod, only : tspp_config
  use columns, only : nc, nl, u, rand, put
  use moist_air, only : make_air, saturated
  use record, only : first, second, int1, real1, real2, log1
  implicit none
  type(model_physics_ecmwf_type) :: ec
  type(model_physics_simplinear_type) :: linear
  type(type_gfld) :: gfl
  type(tchem) :: chem
  type(tspp_config) :: spp
  integer(kind=jpim), parameter :: nt = 1
  integer(kind=jpim) :: i, k, run, main
  integer(kind=jpim), dimension(nc) :: ktype, kbot, ktop, kbot_l, ktop_l, kbotsc
  logical, dimension(nc) :: land, cum, cum_l, sc, shallow
  real(kind=jprb) :: dt, x
  real(kind=jprb), dimension(nc,nl) :: p, geo, t0, q0, qs0, t, q, qs, wu, wv, cloud, omega, tent, tenq, tenu, tenv, tenta, &
    & tenqa, aero, tu, qu, lu, plude, enth, lrain, mfu, mfd, mfude, mfdde, diss
  real(kind=jprb), dimension(nc,nl+1) :: ph, geoh, heat, moisture, flxr, flxs
  real(kind=jprb) :: pludeli(nc,nl,4), snde(nc,nl,2), rsud(nc,nl,2), tracer(nc,nl,nt), tentr(nc,nl,nt), scav(nt)
  real(kind=jprb), dimension(nc) :: stress, area, pattern, rain, cape, wmean, vdis
  real(kind=jprb) :: perturb(nc,1)
  character(len=512) :: path, path2

  call get_command_argument(1, path); call get_command_argument(2, path2)
  call make_air(ph, geoh, geo, t0, q0, qs0, heat, moisture, stress)
  p = 0.5_jprb * (ph(:,1:nl) + ph(:,2:))
  ! The levels where the model looks for clouds, as in sucumf.F90, but for the air of column 1.
  associate (cumf => ec%yrecumf)
    cumf%njkt1 = count(p(1,:) <= 3.5e4_jprb) + 1; cumf%njkt2 = count(p(1,:) <= 6.0e3_jprb) + 1
    cumf%njkt3 = min(nl - 2, count(p(1,:) <= 9.5e4_jprb) + 1); cumf%njkt5 = count(p(1,:) <= 5.0e4_jprb) + 1
    cumf%njkt7 = count(p(1,:) <= 1.0e4_jprb) + 1
    open(newunit=second, file=trim(path2), status='replace', action='write')
    u = second
    call put('const', 0, 0, rcpd); call put('const', 1, 0, retv); call put('const', 2, 0, rg); call put('const', 3, 0, rd)
    open(newunit=main, file=trim(path), status='replace', action='write')
    u = main
    call put('const', 0, 0, rcpd); call put('const', 1, 0, retv); call put('const', 2, 0, rlvtt)
    call put('const', 3, 0, rg); call put('const', 4, 0, ra); call put('const', 5, 0, rpi)
    call put('const', 6, 0, real(cumf%njkt2, jprb)); call put('const', 7, 0, real(cumf%njkt3, jprb))
    call put('const', 8, 0, real(cumf%njkt5, jprb))
  end associate
  perturb = 0.0_jprb; cloud = 0.0_jprb; aero = 0.0_jprb; pattern = 1.0_jprb; tracer = 0.0_jprb; scav = 0.0_jprb
  shallow = .true.
  do run = 0, 3
    first = nc * run
    dt = 400.0_jprb * 3.0_jprb**mod(run, 3)
    if (run == 3) ec%yrecumf%rdepths = 6.0e4_jprb
    do i = 1, nc
      land(i) = rand() < 0.5_jprb
      ! From 50 m to 320 km. The routine takes at least 100 m.
      x = 80.0_jprb * 4000.0_jprb**rand()
      if (mod(i, 20) == 8) x = 50.0_jprb
      if (mod(i, 20) == 12) x = 7.5e3_jprb
      area(i) = (x / (2.0_jprb * ra))**2 / rpi
      x = 3.0e-4_jprb * (rand() - 0.15_jprb)
      ! In some columns the layers below the clouds lose energy.
      if (mod(i, 5) == 3) x = -x
      do k = 1, nl
        wu(i,k) = 30.0_jprb * (rand() - 0.5_jprb); wv(i,k) = 20.0_jprb * (rand() - 0.5_jprb)
        omega(i,k) = -1.5_jprb * rand()
        ! In one of ten columns the air rises faster than the limit that the routine knows.
        if (mod(i, 10) == 9) omega(i,k) = -101.0_jprb
        tenta(i,k) = 2.0e-4_jprb * (rand() - 0.5_jprb); tenqa(i,k) = 1.0e-7_jprb * (rand() - 0.3_jprb)
        ! In some columns the wind brings much moisture, or in every other run much dry air.
        if (mod(i, 4) == 3) tenqa(i,k) = merge(1.0e-5_jprb, -5.0e-6_jprb, mod(run, 2) == 0) * rand()
        tent(i,k) = tenta(i,k) + x * rand(); tenq(i,k) = tenqa(i,k) + 0.3e-3_jprb * x * rand()
        tenu(i,k) = 1.0e-4_jprb * (rand() - 0.5_jprb); tenv(i,k) = 1.0e-4_jprb * (rand() - 0.5_jprb)
      end do
    end do
    t = t0; q = q0; qs = qs0; tentr = 0.0_jprb; u = main
    do i = 1, nc
      if (mod(i + run, 3) == 0) where (p(i,:) > 3.0e4_jprb .and. p(i,:) < 7.5e4_jprb) q(i,:) = 0.3_jprb * q0(i,:)
      if (mod(i, 10) == 6) then
        x = 6.5e4_jprb - 1.0e4_jprb * rand()
        where (p(i,:) < x)
          t(i,:) = t(i,:) + 6.0_jprb; q(i,:) = 0.3_jprb * q(i,:)
        else where (p(i,:) < x + 1.5e4_jprb)
          q(i,:) = 0.97_jprb * qs(i,:)
        else where
          q(i,:) = 0.3_jprb * qs(i,:)
        end where
      end if
    end do
    qs = saturated(t, p)
    call real2('ten', t); call real2('qen', q); call real2('qs', qs); call real2('geo', geo); call real2('p', p)
    call real2('ph', ph); call real2('geoh', geoh); call real2('wu', wu); call real2('wv', wv); call real2('omega', omega)
    call real2('tent', tent); call real2('tenq', tenq); call real2('tenta', tenta); call real2('tenqa', tenqa)
    call real1('area', area); call log1('land', land); call real1('heat', heat(:,nl+1))
    call real1('moisture', moisture(:,nl+1)); call put('step', 0, run, dt)
    call put('depth', 0, run, ec%yrecumf%rdepths)
    u = second
    call real2('ten', t); call real2('qen', q); call real2('p', p); call real2('ph', ph); call real2('geoh', geoh)
    call real2('wu', wu); call real2('wv', wv); call real2('tenu0', tenu); call real2('tenv0', tenv); call put('step', 0, run, dt)
    u = main
    call cumastrn(linear, ec, gfl, chem, spp, 1, nc, nc, nl, land, dt, t, q, wu, wv, cloud, omega, qs, moisture, heat, p, ph, &
      & geo, geoh, area, pattern, perturb, tent, tenq, tenu, tenv, tenta, tenqa, cum, ktype, kbot, ktop, cum_l, kbot_l, &
      & ktop_l, kbotsc, sc, shallow, aero, tu, qu, lu, plude, pludeli, snde, enth, flxr, flxs, rain, lrain, rsud, mfu, mfd, &
      & mfude, mfdde, cape, wmean, vdis, diss, nt, tracer, tentr, scav)
    call real2('tent2', tent); call real2('tuo', tu); call real2('quo', qu); call real2('pludeo', plude)
    call real2('liquido', pludeli(:,:,1)); call real2('iceo', pludeli(:,:,2)); call real2('excessq', pludeli(:,:,3))
    call real2('excesst', pludeli(:,:,4)); call real2('mfuo', mfu); call real2('mfdo', mfd); call real2('mfudeo', mfude)
    call real2('mfddeo', mfdde); call real2('rsudr', rsud(:,:,1)); call real2('rsuds', rsud(:,:,2)); call real2('diss', diss)
    call real1('vdis', vdis); call real2('luo', lu); call real2('entho', enth); call real2('rainso', snde(:,:,1))
    call real2('snowso', snde(:,:,2))
  end do
  close(main); close(second)
end program closure

subroutine cubasen(ydephli, ydecldp, ydecumf, ydspp_config, kidia, kfdia, klon, klev, kindex, ldmixs, ptenh, pqenh, pgeoh, paph, &
    & pqhfl, pahfs, pgp2dspp, pkmfl, pten, pqen, pqsen, pgeo, ptu, pqu, plu, pwu2h, pwubase, klab, ldcum, ldsc, &
    & kcbot, kbotsc, kctop, kdpl, pcape)
  use parkind1, only : jpim, jprb
  use yoephli, only : tephli
  use yoecldp, only : tecldp
  use yoecumf, only : tecumf
  use spp_mod, only : tspp_config
  use record, only : int1, real1, real2, log1
  implicit none
  integer(kind=jpim) :: kidia, kfdia, klon, klev, kindex, klab(klon,klev), kcbot(klon), kbotsc(klon), kctop(klon), kdpl(klon)
  type(tecldp) :: ydecldp
  type(tecumf) :: ydecumf
  type(tephli) :: ydephli
  type(tspp_config) :: ydspp_config
  logical :: ldmixs, ldcum(klon), ldsc(klon)
  real(kind=jprb) :: ptenh(klon,klev), pqenh(klon,klev), pten(klon,klev), pqen(klon,klev), pqsen(klon,klev), pgeo(klon,klev), &
      & ptu(klon,klev), pqu(klon,klev), plu(klon,klev), pwu2h(klon,klev), pgeoh(klon,klev+1), paph(klon,klev+1), &
      & pqhfl(klon,klev+1), pahfs(klon,klev+1), pgp2dspp(klon,ydspp_config%sm%nrftotal), pkmfl(klon), &
      & pwubase(klon), pcape(klon)
  call real_cubasen(ydephli, ydecldp, ydecumf, ydspp_config, kidia, kfdia, klon, klev, kindex, ldmixs, ptenh, pqenh, pgeoh, paph, &
    & pqhfl, pahfs, pgp2dspp, pkmfl, pten, pqen, pqsen, pgeo, ptu, pqu, plu, pwu2h, pwubase, klab, ldcum, ldsc, &
    & kcbot, kbotsc, kctop, kdpl, pcape)
  call log1('cum0', ldcum); call int1('base0', kcbot); call int1('top0', kctop); call int1('departure', kdpl)
end subroutine cubasen

subroutine cuascn(ydephli, ydecldp, ydecumf, ydspp_config, ygfl, kidia, kfdia, klon, klev, ptsphy, ptenh, pqenh, puen, pven, &
    & pten, pqen, pqsen, plitot, pgeo, pgeoh, pap, paph, pvervel, pwubase, pgp2dspp, ldland, ldcum, ktype, klab, &
    & lscvflag, ptu, pqu, plu, plrain, pmfu, pmfub, plglac, pmfus, pmfuq, pmful, plude, pludeli, pdmfup, &
    & plcrit_aer, pdmfen, kcbot, kctop, kctop0, kdpl, pmfude_rate, pkineu, pwmean)
  use parkind1, only : jpim, jprb
  use yoephli, only : tephli
  use yoecldp, only : tecldp
  use yoecumf, only : tecumf
  use spp_mod, only : tspp_config
  use yom_ygfl, only : type_gfld
  use columns, only : u
  use record, only : second, int1, real1, real2, log1
  implicit none
  integer(kind=jpim) :: main, kidia, kfdia, klon, klev, ktype(klon), kcbot(klon), kctop(klon), kctop0(klon), kdpl(klon), &
    & klab(klon,klev)
  type(tecldp) :: ydecldp
  type(tecumf) :: ydecumf
  type(tephli) :: ydephli
  type(tspp_config) :: ydspp_config
  type(type_gfld) :: ygfl
  logical :: ldland(klon), ldcum(klon), lscvflag(klon)
  real(kind=jprb) :: ptsphy, ptenh(klon,klev), pqenh(klon,klev), puen(klon,klev), pven(klon,klev), pten(klon,klev), &
      & pqen(klon,klev), pqsen(klon,klev), plitot(klon,klev), pgeo(klon,klev), pap(klon,klev), &
      & pvervel(klon,klev), ptu(klon,klev), pqu(klon,klev), plu(klon,klev), plrain(klon,klev), pmfu(klon,klev), &
      & plglac(klon,klev), pmfus(klon,klev), pmfuq(klon,klev), pmful(klon,klev), plude(klon,klev), &
      & pdmfup(klon,klev), plcrit_aer(klon,klev), pdmfen(klon,klev), pmfude_rate(klon,klev), pkineu(klon,klev), &
      & pgeoh(klon,klev+1), paph(klon,klev+1), pwubase(klon), pmfub(klon), pwmean(klon), &
      & pgp2dspp(klon,ydspp_config%sm%nrftotal), pludeli(klon,klev,2)
  call real2('tu0', ptu)
  call real2('qu0', pqu)
  call real2('lu0', plu)
  call real1('first0', pmfub); call log1('cum1', ldcum); call int1('type1', ktype)
  call real_cuascn(ydephli, ydecldp, ydecumf, ydspp_config, ygfl, kidia, kfdia, klon, klev, ptsphy, ptenh, pqenh, puen, pven, &
    & pten, pqen, pqsen, plitot, pgeo, pgeoh, pap, paph, pvervel, pwubase, pgp2dspp, ldland, ldcum, ktype, klab, &
    & lscvflag, ptu, pqu, plu, plrain, pmfu, pmfub, plglac, pmfus, pmfuq, pmful, plude, pludeli, pdmfup, &
    & plcrit_aer, pdmfen, kcbot, kctop, kctop0, kdpl, pmfude_rate, pkineu, pwmean)
  call real1('first', pmfub); call log1('cum2', ldcum); call int1('type2', ktype)
  call int1('base', kcbot); call int1('top', kctop); call real1('wmean', pwmean)
  call real2('tu', ptu)
  call real2('qu', pqu)
  call real2('lu', plu)
  call real2('mfu0', pmfu)
  call real2('mfus0', pmfus)
  call real2('mfuq0', pmfuq)
  call real2('mful0', pmful)
  call real2('plude0', plude)
  call real2('liquid0', pludeli(:,:,1))
  call real2('ice0', pludeli(:,:,2))
  call real2('dmfup0', pdmfup)
  call real2('mfude0', pmfude_rate)
  main = u; u = second
  call real2('tu', ptu); call real2('qu', pqu); call real2('lu', plu); call int1('departure', kdpl)
  u = main
end subroutine cuascn

subroutine cudlfsn(ydephli, ydecumf, kidia, kfdia, klon, klev, kcbot, kctop, ldcum, ptenh, pqenh, pten, pqsen, pgeo, pgeoh, &
    & paph, ptu, pqu, pmfub, prfl, ptd, pqd, pmfd, pmfds, pmfdq, pdmfdp, kdtop, lddraf)
  use parkind1, only : jpim, jprb
  use yoephli, only : tephli
  use yoecumf, only : tecumf
  use record, only : int1, real1, real2, log1
  implicit none
  integer(kind=jpim) :: kidia, kfdia, klon, klev, kcbot(klon), kctop(klon), kdtop(klon)
  type(tecumf) :: ydecumf
  type(tephli) :: ydephli
  logical :: ldcum(klon), lddraf(klon)
  real(kind=jprb) :: ptenh(klon,klev), pqenh(klon,klev), pten(klon,klev), pqsen(klon,klev), pgeo(klon,klev), ptu(klon,klev), &
      & pqu(klon,klev), ptd(klon,klev), pqd(klon,klev), pmfd(klon,klev), pmfds(klon,klev), pmfdq(klon,klev), &
      & pdmfdp(klon,klev), pgeoh(klon,klev+1), paph(klon,klev+1), pmfub(klon), prfl(klon)
  call real_cudlfsn(ydephli, ydecumf, kidia, kfdia, klon, klev, kcbot, kctop, ldcum, ptenh, pqenh, pten, pqsen, pgeo, pgeoh, &
    & paph, ptu, pqu, pmfub, prfl, ptd, pqd, pmfd, pmfds, pmfdq, pdmfdp, kdtop, lddraf)
  call int1('kdown0', kdtop)
end subroutine cudlfsn

subroutine cuddrafn(ydephli, ydecumf, kidia, kfdia, klon, klev, lddraf, ptenh, pqenh, pqsen, pgeo, pgeoh, paph, prfl, ptd, pqd, &
    & pmfu, pmfd, pmfds, pmfdq, pdmfdp, pdmfde, pmfdde_rate, pkined)
  use parkind1, only : jpim, jprb
  use yoephli, only : tephli
  use yoecumf, only : tecumf
  use columns, only : u
  use record, only : second, int1, real1, real2, log1
  implicit none
  integer(kind=jpim) :: main, kidia, kfdia, klon, klev
  type(tecumf) :: ydecumf
  type(tephli) :: ydephli
  logical :: lddraf(klon)
  real(kind=jprb) :: ptenh(klon,klev), pqenh(klon,klev), pqsen(klon,klev), pgeo(klon,klev), ptd(klon,klev), pqd(klon,klev), &
      & pmfu(klon,klev), pmfd(klon,klev), pmfds(klon,klev), pmfdq(klon,klev), pdmfdp(klon,klev), &
      & pdmfde(klon,klev), pmfdde_rate(klon,klev), pkined(klon,klev), pgeoh(klon,klev+1), paph(klon,klev+1), &
      & prfl(klon)
  call real_cuddrafn(ydephli, ydecumf, kidia, kfdia, klon, klev, lddraf, ptenh, pqenh, pqsen, pgeo, pgeoh, paph, prfl, ptd, pqd, &
    & pmfu, pmfd, pmfds, pmfdq, pdmfdp, pdmfde, pmfdde_rate, pkined)
  call log1('down', lddraf)
  call real2('td', ptd)
  call real2('qd', pqd)
  call real2('mfd0', pmfd)
  call real2('mfds0', pmfds)
  call real2('mfdq0', pmfdq)
  call real2('dmfdp0', pdmfdp)
  call real2('mfdde0', pmfdde_rate)
  main = u; u = second
  call real2('td', ptd); call real2('qd', pqd)
  u = main
end subroutine cuddrafn

subroutine cuflxn(ydephli, ydecumf, kidia, kfdia, klon, klev, ptsphy, pten, pqen, pqsen, ptenh, pqenh, paph, pap, pgeoh, &
    & ldland, ldcum, kcbot, kctop, kdtop, ktopm2, ktype, lddraf, pmfu, pmfd, pmfus, pmfds, pmfuq, pmfdq, pmful, &
    & plude, pludeli, plrain, psnde, pdmfup, pdmfdp, pdpmel, plglac, pmflxr, pmflxs, prain, pmfude_rate, &
    & pmfdde_rate)
  use parkind1, only : jpim, jprb
  use yoephli, only : tephli
  use yoecumf, only : tecumf
  use columns, only : u
  use record, only : second, int1, real1, real2, log1
  implicit none
  integer(kind=jpim) :: i, kidia, kfdia, klon, klev, ktopm2, kcbot(klon), kctop(klon), kdtop(klon), ktype(klon)
  real(kind=jprb) :: x
  type(tecumf) :: ydecumf
  type(tephli) :: ydephli
  logical :: ldland(klon), ldcum(klon), lddraf(klon)
  real(kind=jprb) :: ptsphy, pten(klon,klev), pqen(klon,klev), pqsen(klon,klev), ptenh(klon,klev), pqenh(klon,klev), &
      & pap(klon,klev), pmfu(klon,klev), pmfd(klon,klev), pmfus(klon,klev), pmfds(klon,klev), pmfuq(klon,klev), &
      & pmfdq(klon,klev), pmful(klon,klev), plude(klon,klev), plrain(klon,klev), pdmfup(klon,klev), &
      & pdmfdp(klon,klev), pdpmel(klon,klev), plglac(klon,klev), pmfude_rate(klon,klev), pmfdde_rate(klon,klev), &
      & paph(klon,klev+1), pgeoh(klon,klev+1), pmflxr(klon,klev+1), pmflxs(klon,klev+1), pludeli(klon,klev,2), &
      & psnde(klon,klev,2), prain(klon)
  call log1('cum3', ldcum); call int1('type3', ktype); call int1('kdown', kdtop)
  call real2('th', ptenh)
  call real2('qh', pqenh)
  call real2('mfu', pmfu)
  call real2('mfd', pmfd)
  call real2('mfus', pmfus)
  call real2('mfds', pmfds)
  call real2('mfuq', pmfuq)
  call real2('mfdq', pmfdq)
  call real2('mful', pmful)
  call real2('plude', plude)
  call real2('liquid', pludeli(:,:,1))
  call real2('ice', pludeli(:,:,2))
  call real2('dmfup', pdmfup)
  call real2('dmfdp', pdmfdp)
  call real2('mfude', pmfude_rate)
  call real2('mfdde', pmfdde_rate)
  ! From here on the numbers go to the second file.
  u = second
  call real_cuflxn(ydephli, ydecumf, kidia, kfdia, klon, klev, ptsphy, pten, pqen, pqsen, ptenh, pqenh, paph, pap, pgeoh, &
    & ldland, ldcum, kcbot, kctop, kdtop, ktopm2, ktype, lddraf, pmfu, pmfd, pmfus, pmfds, pmfuq, pmfdq, pmful, &
    & plude, pludeli, plrain, psnde, pdmfup, pdmfdp, pdpmel, plglac, pmflxr, pmflxs, prain, pmfude_rate, &
    & pmfdde_rate)
  ! Change some of the results, so that what follows has more cases to treat.
  do i = 1, klon
    x = 1.0_jprb
    if (mod(i, 4) == 1) x = 10.0_jprb
    if (mod(i, 4) == 2) x = 3.0_jprb
    if (mod(i, 8) == 3) x = -1.0_jprb
    plude(i,:) = x * plude(i,:); pludeli(i,:,:) = x * pludeli(i,:,:)
    if (mod(i, 3) == 0) where (pmfd(i,1:klev-1) == 0.0_jprb) pmfdde_rate(i,2:) = pmfdde_rate(i,2:) + 0.01_jprb
    if (.not. ldcum(i)) pmfude_rate(i,:) = 0.01_jprb
  end do
  call log1('cum', ldcum); call log1('down', lddraf); call int1('type', ktype)
  call int1('base', kcbot); call int1('top', kctop); call int1('kdown', kdtop); call real1('rain', prain)
  call real2('th', ptenh)
  call real2('qh', pqenh)
  call real2('mfu2', pmfu)
  call real2('mfd2', pmfd)
  call real2('mfus2', pmfus)
  call real2('mfds2', pmfds)
  call real2('mfuq2', pmfuq)
  call real2('mfdq2', pmfdq)
  call real2('mful2', pmful)
  call real2('dmfup2', pdmfup)
  call real2('plude2', plude)
  call real2('liquid2', pludeli(:,:,1))
  call real2('ice2', pludeli(:,:,2))
  call real2('mfude2', pmfude_rate)
  call real2('mfdde2', pmfdde_rate)
  call real2('rains', psnde(:,:,1))
  call real2('snows', psnde(:,:,2))
  call real2('flxr', pmflxr)
  call real2('flxs', pmflxs)
end subroutine cuflxn

subroutine cudtdqn(ydephli, ydphnc, ydecumf, ydephy, kidia, kfdia, klon, klev, ktopm2, ktype, kctop, kcbot, kdtop, ldcum, &
    & lddraf, lscvflag, ptsphy, paph, pap, pgeoh, pgeo, pten, ptenh, pqen, pqenh, pqsen, plglac, plude, pludeli, &
    & psnde, pmfu, pmfd, pmfus, pmfds, pmfuq, pmfdq, pmful, pdmfup, pdpmel, pmflxr, pmflxs, ptent, ptenq, penth)
  use parkind1, only : jpim, jprb
  use yoephli, only : tephli
  use yophnc, only : tphnc
  use yoecumf, only : tecumf
  use yoephy, only : tephy
  use record, only : int1, real1, real2, log1
  implicit none
  integer(kind=jpim) :: kidia, kfdia, klon, klev, ktopm2, ktype(klon), kctop(klon), kcbot(klon), kdtop(klon)
  type(tecumf) :: ydecumf
  type(tephli) :: ydephli
  type(tephy) :: ydephy
  type(tphnc) :: ydphnc
  logical :: ldcum(klon), lddraf(klon), lscvflag(klon)
  real(kind=jprb) :: ptsphy, paph(klon,klev+1), pgeoh(klon,klev+1), pmflxr(klon,klev+1), pmflxs(klon,klev+1), pap(klon,klev), &
      & pgeo(klon,klev), pten(klon,klev), ptenh(klon,klev), pqen(klon,klev), pqenh(klon,klev), pqsen(klon,klev), &
      & plglac(klon,klev), plude(klon,klev), pmfu(klon,klev), pmfd(klon,klev), pmfus(klon,klev), &
      & pmfds(klon,klev), pmfuq(klon,klev), pmfdq(klon,klev), pmful(klon,klev), pdmfup(klon,klev), &
      & pdpmel(klon,klev), ptent(klon,klev), ptenq(klon,klev), penth(klon,klev), pludeli(klon,klev,2), &
      & psnde(klon,klev,2)
  call real2('mfu3', pmfu)
  call real2('mfd3', pmfd)
  call real2('mfus3', pmfus)
  call real2('mfds3', pmfds)
  call real2('mfuq3', pmfuq)
  call real2('mfdq3', pmfdq)
  call real2('mful3', pmful)
  call real2('dmfup3', pdmfup)
  call real2('plude3', plude)
  call real2('liquid3', pludeli(:,:,1))
  call real2('ice3', pludeli(:,:,2))
  call real_cudtdqn(ydephli, ydphnc, ydecumf, ydephy, kidia, kfdia, klon, klev, ktopm2, ktype, kctop, kcbot, kdtop, ldcum, &
    & lddraf, lscvflag, ptsphy, paph, pap, pgeoh, pgeo, pten, ptenh, pqen, pqenh, pqsen, plglac, plude, pludeli, &
    & psnde, pmfu, pmfd, pmfus, pmfds, pmfuq, pmfdq, pmful, pdmfup, pdpmel, pmflxr, pmflxs, ptent, ptenq, penth)
  call real2('tent1', ptent); call real2('enth', penth)
end subroutine cudtdqn

subroutine cududv(ydecumf, ydspp_config, kidia, kfdia, klon, klev, ktopm2, ktype, kcbot, kctop, ldcum, ptsphy, paph, pap, puen, &
    & pven, pmfu, pmfd, pmfuo, pmfdo, puu, pud, pvu, pvd, pgp2dspp, ptenu, ptenv)
  use parkind1, only : jpim, jprb
  use yoecumf, only : tecumf
  use spp_mod, only : tspp_config
  use record, only : int1, real1, real2, log1
  implicit none
  integer(kind=jpim) :: kidia, kfdia, klon, klev, ktopm2, ktype(klon), kcbot(klon), kctop(klon)
  type(tecumf) :: ydecumf
  type(tspp_config) :: ydspp_config
  logical :: ldcum(klon)
  real(kind=jprb) :: ptsphy, paph(klon,klev+1), pap(klon,klev), puen(klon,klev), pven(klon,klev), pmfu(klon,klev), &
      & pmfd(klon,klev), pmfuo(klon,klev), pmfdo(klon,klev), puu(klon,klev), pud(klon,klev), pvu(klon,klev), &
      & pvd(klon,klev), ptenu(klon,klev), ptenv(klon,klev), pgp2dspp(klon,ydspp_config%sm%nrftotal)
  call real2('mfu4', pmfu)
  call real2('mfd4', pmfd)
  call real2('uu', puu)
  call real2('ud', pud)
  call real2('vu', pvu)
  call real2('vd', pvd)
  call real_cududv(ydecumf, ydspp_config, kidia, kfdia, klon, klev, ktopm2, ktype, kcbot, kctop, ldcum, ptsphy, paph, pap, puen, &
    & pven, pmfu, pmfd, pmfuo, pmfdo, puu, pud, pvu, pvd, pgp2dspp, ptenu, ptenv)
  call real2('tenu1', ptenu)
  call real2('tenv1', ptenv)
end subroutine cududv
