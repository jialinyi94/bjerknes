! Call CUASCN, which calls CUBASMCN, CUENTR and CUADJTQ, on made-up columns. Written for this project.
! Usage: ascent OUTPUT_FILE. Double precision only.
program ascent
  use parkind1, only : jpim, jprb
  use yomcst, only : rg, rcpd, retv, rlvtt, rlstt, rtt
  use yoethf, only : r2es, ralvdcp, ralsdcp, ralfdcp
  use yoephli, only : tephli
  use yoecldp, only : tecldp
  use yoecumf, only : tecumf
  use yom_ygfl, only : type_gfld
  use spp_mod, only : tspp_config
  use columns, only : nc, nl, u, rand, put, put2
  implicit none
  type(tephli) :: phli
  type(tecldp) :: cldp
  type(tecumf) :: cumf
  type(type_gfld) :: gfl
  type(tspp_config) :: spp
  real(kind=jprb), parameter :: dt = 1800.0_jprb
  integer(kind=jpim) :: i, k, kind(nc), base(nc), top(nc), top0(nc), depart(nc), lab(nc,nl)
  logical :: land(nc), active(nc), liquid(nc)
  real(kind=jprb), dimension(nc,nl) :: th, qh, t, q, qs, lit, geo, p, w, zero, tu, qu, lu, rain, mfu, glac, mfus, &
    & mfuq, mful, lude, mfup, crit, mfen, rate, kin
  real(kind=jprb), dimension(nc,nl+1) :: ph, geoh
  real(kind=jprb) :: ludeli(nc,nl,2), mfub(nc), wbase(nc), wmean(nc), perturb(nc,1), moist, power
  character(len=512) :: path

  call get_command_argument(1, path)
  cumf%njkt7 = 20
  zero = 0.0_jprb; crit = 0.0_jprb; perturb = 0.0_jprb; land = .false.; lab = 0
  do i = 1, nc
    ! Kind 0 may become mid-level convection.
    kind(i) = merge(1, 2, mod(i, 4) == 1)
    if (mod(i, 4) == 3) kind(i) = 0
    active(i) = kind(i) > 0
    power = 0.16_jprb + 0.01_jprb * mod(i, 5)
    do k = 1, nl + 1
      ph(i,k) = 100.0_jprb + (9.7e4_jprb + 1.0e2_jprb * i) * (real(k - 1, jprb) / nl)**1.6_jprb
      geoh(i,k) = 7.5e4_jprb * log(1.02e5_jprb / ph(i,k))
    end do
    do k = 1, nl
      p(i,k) = 0.5_jprb * (ph(i,k) + ph(i,k+1))
      geo(i,k) = 7.5e4_jprb * log(1.02e5_jprb / p(i,k))
      t(i,k) = max(200.0_jprb, 302.0_jprb * (p(i,k) / 1.0e5_jprb)**power) + 0.3_jprb * rand()
      ! In some columns the air is warmer from a level up, and the updraught runs into it.
      if (mod(i, 3) == 1 .and. k <= 40 + mod(i, 7)) t(i,k) = t(i,k) + 1.0_jprb + 1.1_jprb * mod(i, 7)
      qs(i,k) = min(0.5_jprb, r2es * exp(17.502_jprb * (t(i,k) - rtt) / (t(i,k) - 32.19_jprb)) / p(i,k))
      ! Some columns are moist, and some have layers above saturation.
      moist = 0.5_jprb + 0.1_jprb * mod(i, 5)
      ! Some are dry, and in two the air is moist only above the highest level where mid-level convection may begin.
      if (mod(i, 8) == 1) moist = 0.1_jprb
      if (i == 15 .or. i == 35) moist = merge(0.9_jprb, 0.3_jprb, k <= cumf%njkt7)
      ! In one the air between the layers is so warm that mid-level convection ends where it begins.
      if (i == 31) moist = 0.85_jprb
      q(i,k) = qs(i,k) * (moist + 0.2_jprb * rand())
      lit(i,k) = max(0.0_jprb, 1.0e-4_jprb * (rand() - 0.5_jprb))
      w(i,k) = merge(30.0_jprb, 3.0_jprb, mod(i, 8) == 3) * (rand() - 0.7_jprb)
      if (k > 1) then
        th(i,k) = 0.5_jprb * (t(i,k) + t(i,k-1)) + 0.2_jprb * (rand() - 0.5_jprb)
        qh(i,k) = 0.5_jprb * (q(i,k) + q(i,k-1)) * (0.95_jprb + 0.1_jprb * rand())
      else
        th(i,k) = t(i,k); qh(i,k) = q(i,k)
      end if
    end do
    base(i) = 57 - mod(7 * i, 12); depart(i) = min(nl, base(i) + mod(i, 4))
    ! One cloud begins high up and with little water, and little condenses from level to level.
    if (i == 5) then
      base(i) = 22; depart(i) = 23
    end if
    if (kind(i) == 0) depart(i) = nl
    wbase(i) = 0.5_jprb + 2.0_jprb * rand()
    if (mod(i, 10) == 0) wbase(i) = 0.1_jprb
    mfub(i) = 0.3_jprb * rand()
    if (mod(i, 9) == 0) mfub(i) = 5.0_jprb * mfub(i)
  end do
  th(31,:) = th(31,:) + 2.0_jprb
  tu = th; qu = qh; lu = 0.0_jprb; rain = 0.0_jprb; mfu = 0.0_jprb; top = 0; top0 = 0
  do i = 1, nc
    if (.not. active(i)) cycle
    lab(i,base(i)) = 2; lab(i,base(i)+1:nl) = 1
    tu(i,base(i)+1:nl) = th(i,base(i)+1:nl) + 1.0_jprb; qu(i,base(i)+1:nl) = 1.1_jprb * qh(i,base(i)+1:nl)
    k = base(i)
    tu(i,k) = th(i,k) + merge(-1.5_jprb, 1.5_jprb, mod(i, 10) == 0) * rand()
    qu(i,k) = r2es * exp(17.502_jprb * (tu(i,k) - rtt) / (tu(i,k) - 32.19_jprb)) / ph(i,k)
    lu(i,k) = merge(1.0e-4_jprb, 1.0e-3_jprb, mod(i, 3) == 0) * rand()
    if (i == 5) then
      lu(i,k) = 2.0e-5_jprb; wbase(i) = 8.0_jprb; mfub(i) = 0.02_jprb
    end if
  end do

  open(newunit=u, file=trim(path), status='replace', action='write')
  call put('const', 0, 0, r2es); call put('const', 1, 0, retv); call put('const', 2, 0, ralvdcp)
  call put('const', 3, 0, ralsdcp); call put('const', 4, 0, ralfdcp); call put('const', 5, 0, rcpd)
  call put('const', 6, 0, rg); call put('const', 7, 0, dt); call put('const', 8, 0, cumf%rmfcfl)
  call put('const', 9, 0, cumf%entrorg); call put('const', 10, 0, cumf%entshalp); call put('const', 11, 0, cumf%detrpen)
  call put('const', 12, 0, cumf%rprcon); call put('const', 13, 0, cumf%rmfcmin); call put('const', 14, 0, cumf%rmflia)
  call put('const', 15, 0, cldp%rlmin); call put('const', 16, 0, real(cumf%njkt7, jprb))
  call put2('th0', th); call put2('qh0', qh); call put2('ten', t); call put2('qen', q); call put2('qs', qs)
  call put2('lit', lit); call put2('geo', geo); call put2('pap', p); call put2('vervel', w)
  call put2('tu0', tu); call put2('qu0', qu); call put2('lu0', lu); call put2('lab0', real(lab, jprb))
  do i = 1, nc
    call put('kind0', 0, i, real(kind(i), jprb)); call put('base0', 0, i, real(base(i), jprb))
    call put('depart', 0, i, real(depart(i), jprb)); call put('wbase', 0, i, wbase(i)); call put('mfub0', 0, i, mfub(i))
    do k = 1, nl + 1
      call put('ph', k - 1, i, ph(i,k)); call put('geoh', k - 1, i, geoh(i,k))
    end do
  end do
  call cuascn(phli, cldp, cumf, spp, gfl, 1, nc, nc, nl, dt, th, qh, zero, zero, t, q, qs, lit, geo, geoh, p, ph, w, &
    & wbase, perturb, land, active, kind, lab, liquid, tu, qu, lu, rain, mfu, mfub, glac, mfus, mfuq, mful, lude, &
    & ludeli, mfup, crit, mfen, base, top, top0, depart, rate, kin, wmean)
  call put2('th', th); call put2('qh', qh); call put2('tu', tu); call put2('qu', qu); call put2('lu', lu)
  call put2('rain', rain); call put2('mfu', mfu); call put2('glac', glac); call put2('mfus', mfus)
  call put2('mfuq', mfuq)
  call put2('mful', mful); call put2('lude', lude); call put2('ludel', ludeli(:,:,1)); call put2('ludei', ludeli(:,:,2))
  call put2('mfup', mfup); call put2('mfen', mfen); call put2('rate', rate); call put2('kin', kin)
  call put2('lab', real(lab, jprb))
  do i = 1, nc
    call put('active', 0, i, merge(1.0_jprb, 0.0_jprb, active(i))); call put('kind', 0, i, real(kind(i), jprb))
    call put('mfub', 0, i, mfub(i)); call put('wmean', 0, i, wmean(i))
    ! Where there is no convection these are -1.
    call put('base', 0, i, real(base(i), jprb)); call put('top', 0, i, real(top(i), jprb))
  end do
  close(u)
  do i = 1, nc
    write(*, '(7(1x,i3),2(1x,es9.2))') i, kind(i), merge(1, 0, active(i)), base(i), top(i), depart(i), &
      & count(mfup(i,:) > 0), maxval(mfu(i,:)), maxval(lu(i,:))
  end do
end program ascent
