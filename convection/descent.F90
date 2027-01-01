! Call CUDDRAFN, which calls CUADJTQ, on made-up columns. Written for this project. Usage: descent OUTPUT_FILE.
! Every column has a downdraught at some level, with the fluxes that belong to it. Double precision only.
program descent
  use parkind1, only : jpim, jprb
  use yomcst, only : rcpd, retv, rg, rtt
  use yoethf, only : r2es, ralvdcp, ralsdcp
  use yoephli, only : tephli
  use yoecumf, only : tecumf
  use columns, only : nc, nl, u, rand, put, put2
  implicit none
  type(tephli) :: phli
  type(tecumf) :: cumf
  integer(kind=jpim) :: i, k, top(nc)
  logical :: down(nc)
  real(kind=jprb), dimension(nc,nl) :: th, qh, qs, geo, td, qd, mfu, mfd, mfds, mfdq, dmfdp, turnover, rate, kin
  real(kind=jprb), dimension(nc,nl+1) :: ph, geoh
  real(kind=jprb) :: rain(nc)
  character(len=512) :: path

  call get_command_argument(1, path)
  cumf%njkt3 = 52
  do i = 1, nc
    top(i) = 12 + mod(7 * i, 23)
    ! Three columns start in the lowest part.
    if (mod(i, 13) == 0) top(i) = 53 + i / 13
    down(i) = mod(i, 10) /= 0
    do k = 1, nl + 1
      ph(i,k) = 100.0_jprb + (9.7e4_jprb + 1.0e2_jprb * i) * (real(k - 1, jprb) / nl)**1.6_jprb
      geoh(i,k) = 7.5e4_jprb * log(1.02e5_jprb / ph(i,k))
    end do
    do k = 1, nl
      geo(i,k) = 7.5e4_jprb * log(2.04e5_jprb / (ph(i,k) + ph(i,k+1)))
      th(i,k) = max(200.0_jprb, 302.0_jprb * (ph(i,k) / 1.0e5_jprb)**0.21_jprb) + 0.3_jprb * rand()
      qs(i,k) = r2es * exp(17.502_jprb * (th(i,k) - rtt) / (th(i,k) - 32.19_jprb)) / ph(i,k)
      ! In every third column the air is nearly saturated, so that the downdraught can end early.
      qh(i,k) = qs(i,k) * merge(0.9_jprb + 0.15_jprb * rand(), 0.3_jprb + 0.6_jprb * rand(), mod(i, 3) == 0)
      mfu(i,k) = 0.0_jprb
      if (k >= top(i) - 4 .and. (mod(i, 5) /= 2 .or. mod(k, 9) /= 0)) &
        & mfu(i,k) = merge(0.02_jprb, 0.15_jprb, mod(i, 4) == 1) * (0.5_jprb + rand())
    end do
    td(i,:) = th(i,:); qd(i,:) = qh(i,:)
    mfd(i,:) = 0.0_jprb; mfds(i,:) = 0.0_jprb; mfdq(i,:) = 0.0_jprb; dmfdp(i,:) = 0.0_jprb
    ! Every seventh column has little precipitation, but a weak updraught, so that the precipitation still weighs much.
    if (mod(i, 7) == 0) mfu(i,:) = 2.0e-4_jprb * mfu(i,:)
    rain(i) = merge(6.0e-6_jprb, 2.0e-3_jprb, mod(i, 7) == 0) * (0.5_jprb + rand())
    k = top(i)
    mfd(i,k) = -0.02_jprb * (0.5_jprb + rand())
    td(i,k) = th(i,k) - 1.0_jprb - rand()
    qd(i,k) = qh(i,k) * (0.9_jprb + 0.1_jprb * rand())
    mfds(i,k) = mfd(i,k) * (rcpd * td(i,k) + geoh(i,k)); mfdq(i,k) = mfd(i,k) * qd(i,k)
  end do
  open(newunit=u, file=trim(path), status='replace', action='write')
  call put('const', 0, 0, r2es); call put('const', 1, 0, retv); call put('const', 2, 0, ralvdcp)
  call put('const', 3, 0, ralsdcp); call put('const', 4, 0, rcpd); call put('const', 5, 0, rg)
  call put('const', 6, 0, real(cumf%njkt3, jprb)); call put('const', 7, 0, cumf%entrdd)
  call put2('th', th); call put2('qh', qh); call put2('geo', geo); call put2('mfu', mfu)
  call put2('td0', td); call put2('qd0', qd); call put2('mfd0', mfd); call put2('mfds0', mfds); call put2('mfdq0', mfdq)
  do i = 1, nc
    call put('start', 0, i, merge(real(top(i), jprb), 0.0_jprb, down(i)))
    call put('rain0', 0, i, rain(i))
    do k = 1, nl + 1
      call put('ph', k - 1, i, ph(i,k)); call put('geoh', k - 1, i, geoh(i,k))
    end do
  end do
  call cuddrafn(phli, cumf, 1, nc, nc, nl, down, th, qh, qs, geo, geoh, ph, rain, td, qd, mfu, mfd, mfds, mfdq, &
    & dmfdp, turnover, rate, kin)
  call put2('td', td); call put2('qd', qd); call put2('mfd', mfd); call put2('mfds', mfds); call put2('mfdq', mfdq)
  call put2('dmfdp', dmfdp); call put2('rate', rate); call put2('kin', kin)
  do i = 1, nc
    call put('rain', 0, i, rain(i))
  end do
  close(u)
end program descent
