! Call CUFLXN on made-up columns. Written for this project. Usage: fluxes OUTPUT_FILE.
!
! The fluxes of the draughts are random numbers of realistic size. They do not come from a computation of draughts. In
! some columns the downdraught takes up more than falls, or is stronger than the updraught. Double precision only.
program fluxes
  use parkind1, only : jpim, jprb
  use yomcst, only : rcpd, rlvtt, rlstt, rlmlt, rg, rd, rv
  use yoephli, only : tephli
  use yoecumf, only : tecumf
  use columns, only : nc, nl, u, rand, put, put2
  implicit none
  type(tephli) :: phli
  type(tecumf) :: cumf
  integer(kind=jpim) :: i, k, first, ktype(nc), ktop(nc), kbase(nc), kdown(nc), kend(nc)
  logical :: active(nc), down(nc), land(nc)
  real(kind=jprb) :: dt, mu, md, es, strong
  real(kind=jprb), dimension(nc,nl) :: p, t, q, qs, th, qh, glac, plude, mfu, mfd, mfus, mfds, mfuq, mfdq, mful, &
    & lrain, dmfup, dmfdp, melt, mfude, mfdde
  real(kind=jprb), dimension(nc,nl,2) :: pludeli, snde
  real(kind=jprb), dimension(nc,nl+1) :: ph, geoh, flxr, flxs
  real(kind=jprb) :: prain(nc)
  character(len=512) :: path

  call get_command_argument(1, path)
  dt = 1800.0_jprb
  do i = 1, nc
    ktype(i) = 1 + mod(i, 3)
    ktop(i) = 8 + mod(7 * i, 17)
    kbase(i) = 45 + mod(i, 8)
    ! Mid-level convection starts higher up, in air below 0 C.
    if (ktype(i) == 3) kbase(i) = 32 + mod(i, 11)
    kdown(i) = ktop(i) + 5
    ! Here the routine takes the downdraught out.
    if (i == 9) kdown(i) = ktop(i) - 2
    ! The downdraught reaches the ground, or ends in the cloud, or just below the cloud base.
    kend(i) = nl
    if (mod(i, 5) == 1) kend(i) = kbase(i) - 2
    if (mod(i, 5) == 2) kend(i) = kbase(i) + 1
    active(i) = mod(i, 20) /= 0
    down(i) = mod(i, 4) /= 0
    land(i) = mod(i, 7) < 3
    strong = merge(30.0_jprb, 1.0_jprb, mod(i, 6) == 1)
    do k = 1, nl + 1
      ph(i,k) = 100.0_jprb + (9.7e4_jprb + 1.0e2_jprb * i) * (real(k - 1, jprb) / nl)**1.6_jprb
      geoh(i,k) = 7.5e4_jprb * log(1.02e5_jprb / ph(i,k))
    end do
    do k = 1, nl
      p(i,k) = 0.5_jprb * (ph(i,k) + ph(i,k+1))
      t(i,k) = max(200.0_jprb, 302.0_jprb * (p(i,k) / 1.0e5_jprb)**0.19_jprb) + 2.0_jprb * rand()
      ! Some mid-level convection has a layer where a part of the snow melts, and below it three layers colder than 0 C,
      ! in humid air, so that rain and snow fall through them.
      if (mod(i, 6) == 2 .and. k == kbase(i) + 1) t(i,k) = 275.5_jprb
      if (mod(i, 6) == 2 .and. k > kbase(i) + 1 .and. k <= kbase(i) + 4) t(i,k) = 266.0_jprb + 4.0_jprb * rand()
      es = 611.21_jprb * exp(17.502_jprb * (t(i,k) - 273.16_jprb) / (t(i,k) - 32.19_jprb))
      qs(i,k) = rd / rv * min(0.5_jprb, es / p(i,k))
      q(i,k) = qs(i,k) * (0.3_jprb + 0.8_jprb * rand())
      if (mod(i, 6) == 2 .and. k >= kbase(i)) q(i,k) = qs(i,k) * (0.9_jprb + 0.1_jprb * rand())
    end do
    do k = 1, nl
      th(i,k) = t(i,max(k-1,1)) + 2.0_jprb * rand()
      qh(i,k) = q(i,max(k-1,1)) * (0.9_jprb + 0.3_jprb * rand())
      mu = 0.15_jprb * rand() * (ph(i,nl+1) - ph(i,k)) / ph(i,nl+1)
      md = 0.0_jprb
      if (k >= kdown(i) .and. k <= kend(i)) md = -mu * merge(1.4_jprb, 0.9_jprb, mod(i, 8) == 1) * rand()
      mfu(i,k) = mu; mfd(i,k) = md
      mfus(i,k) = mu * (rcpd * (th(i,k) + 3.0_jprb * rand()) + geoh(i,k))
      mfds(i,k) = md * (rcpd * (th(i,k) - 3.0_jprb * rand()) + geoh(i,k))
      mfuq(i,k) = mu * qh(i,k) * (1.0_jprb + 0.5_jprb * rand())
      mfdq(i,k) = md * qh(i,k) * (0.6_jprb + 0.4_jprb * rand())
      mful(i,k) = mu * 1.5e-3_jprb * rand()
      glac(i,k) = 1.0e-3_jprb * rand()
      ! Nothing forms, and there is no rain in the updraught, from the cloud base down.
      dmfup(i,k) = 0.0_jprb; lrain(i,k) = 0.0_jprb
      if (k < kbase(i)) dmfup(i,k) = 6.0e-5_jprb * max(0.0_jprb, rand() - 0.2_jprb)
      if (k <= kbase(i)) lrain(i,k) = 1.0e-3_jprb * rand()
      dmfdp(i,k) = -2.0e-5_jprb * strong * rand()
      mfude(i,k) = 0.05_jprb * rand()
      mfdde(i,k) = 0.05_jprb * rand()
      plude(i,k) = 1.0e-5_jprb * rand()
      pludeli(i,k,1) = 1.0e-5_jprb * rand(); pludeli(i,k,2) = 1.0e-5_jprb * rand()
    end do
  end do

  ! Cases that the numbers above do not contain.
  do i = 1, nc
    ! The downdraught takes up everything in the layer where snow melts.
    if (i == 14) dmfdp(i,kbase(i)+1) = -1.0e-2_jprb
    ! Little falls, and it evaporates in dry air within a few layers, before all the snow has melted.
    if (mod(i, 6) == 5) then
      dmfdp(i,:) = 0.02_jprb * dmfdp(i,:); dmfup(i,:) = 0.1_jprb * dmfup(i,:)
      q(i,kbase(i):) = 0.05_jprb * qs(i,kbase(i):)
    end if
    ! Less than 1e-12 falls, or a little more.
    if (i == 4) dmfup(i,:) = 1.0e-9_jprb * dmfup(i,:)
    if (i == 12) dmfup(i,:) = 1.0e-7_jprb * dmfup(i,:)
    if (i == 4 .or. i == 12) lrain(i,:) = 0.0_jprb
  end do
  ! A downdraught with a gap.
  mfd(7,kdown(7)+4) = 0.0_jprb; mfds(7,kdown(7)+4) = 0.0_jprb; mfdq(7,kdown(7)+4) = 0.0_jprb
  ! Evaporation at the cloud base leaves less than the downdraught takes up in the layer below, where snow melts.
  q(26,kbase(26)) = 0.3_jprb * qs(26,kbase(26))
  dmfdp(26,kbase(26)+1) = -5.36e-05_jprb
  ! The routine does not set the first level.
  melt = 0.0_jprb

  open(newunit=u, file=path, action='write', status='replace')
  call put('const', 0, 0, rcpd); call put('const', 1, 0, rlvtt); call put('const', 2, 0, rlstt)
  call put('const', 3, 0, rlmlt); call put('const', 4, 0, rg); call put('const', 5, 0, dt)
  call put('const', 6, 0, rd / rv)
  do i = 1, nc
    call put('column', 0, i, real(merge(ktop(i), 0_jpim, active(i)), jprb))
    call put('column', 1, i, real(kbase(i), jprb))
    call put('column', 2, i, real(merge(kdown(i), 0_jpim, down(i)), jprb))
    call put('column', 3, i, real(ktype(i), jprb))
    call put('column', 4, i, merge(1.0_jprb, 0.0_jprb, land(i)))
    do k = 1, nl + 1
      call put('ph', k - 1, i, ph(i,k)); call put('geoh', k - 1, i, geoh(i,k))
    end do
  end do
  call put2('p', p); call put2('t', t); call put2('q', q); call put2('qs', qs); call put2('th', th)
  call put2('qh', qh)
  call put2('lrain', lrain); call put2('mfude', mfude)
  call all_fluxes('0')
  call cuflxn(phli, cumf, 1, nc, nc, nl, dt, t, q, qs, th, qh, ph, p, geoh, land, active, kbase, ktop, kdown, first, &
    & ktype, down, mfu, mfd, mfus, mfds, mfuq, mfdq, mful, plude, pludeli, lrain, snde, dmfup, dmfdp, melt, glac, &
    & flxr, flxs, prain, mfude, mfdde)
  call all_fluxes('')
  call put2('qs1', qs); call put2('melt', melt); call put2('rain', snde(:,:,1)); call put2('snow', snde(:,:,2))
  do i = 1, nc
    call put('formed', 0, i, prain(i))
    call put('after', 0, i, real(ktype(i), jprb)); call put('after', 1, i, merge(1.0_jprb, 0.0_jprb, down(i)))
    call put('after', 2, i, real(first, jprb))
    do k = 1, nl + 1
      call put('flxr', k - 1, i, flxr(i,k)); call put('flxs', k - 1, i, flxs(i,k))
    end do
  end do
  close(u)

contains

  ! What the routine changes.
  subroutine all_fluxes(suffix)
    character(len=*), intent(in) :: suffix
    call put2('mfu' // suffix, mfu); call put2('mfus' // suffix, mfus); call put2('mfuq' // suffix, mfuq)
    call put2('mful' // suffix, mful); call put2('mfd' // suffix, mfd); call put2('mfds' // suffix, mfds)
    call put2('mfdq' // suffix, mfdq); call put2('mfdde' // suffix, mfdde); call put2('glac' // suffix, glac)
    call put2('dmfup' // suffix, dmfup); call put2('dmfdp' // suffix, dmfdp); call put2('plude' // suffix, plude)
    call put2('liquid' // suffix, pludeli(:,:,1)); call put2('ice' // suffix, pludeli(:,:,2))
  end subroutine all_fluxes
end program fluxes
