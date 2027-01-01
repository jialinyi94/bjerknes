! Call CUDLFSN, which calls CUADJTQ, on made-up columns. Written for this project. Usage: start OUTPUT_FILE.
! Double precision only.
program start
  use parkind1, only : jpim, jprb
  use yomcst, only : rcpd, retv, rlvtt, rlstt, rtt
  use yoethf, only : r2es, ralvdcp, ralsdcp
  use yoephli, only : tephli
  use yoecumf, only : tecumf
  use columns, only : nc, nl, u, rand, put, put2
  implicit none
  type(tephli) :: phli
  type(tecumf) :: cumf
  integer(kind=jpim) :: i, k, base(nc), top(nc), first(nc)
  logical :: active(nc), down(nc)
  real(kind=jprb), dimension(nc,nl) :: th, qh, t, qs, geo, tu, qu, td, qd, mfd, mfds, mfdq, dmfdp
  real(kind=jprb), dimension(nc,nl+1) :: ph, geoh
  real(kind=jprb) :: p, rain(nc), mfub(nc)
  character(len=512) :: path

  call get_command_argument(1, path)
  do i = 1, nc
    top(i) = 8 + mod(7 * i, 23)
    base(i) = min(top(i) + 15 + mod(5 * i, 28), nl - 2)
    ! In some columns the cloud begins or ends near the minimum of the static energy.
    if (mod(i, 5) == 1) then
      top(i) = 42 + mod(i, 4); base(i) = nl - 2
    else if (mod(i, 5) == 2) then
      base(i) = 38 + mod(i, 6)
    end if
    active(i) = mod(i, 10) /= 0
    do k = 1, nl + 1
      ph(i,k) = 100.0_jprb + (9.7e4_jprb + 1.0e2_jprb * i) * (real(k - 1, jprb) / nl)**1.6_jprb
      geoh(i,k) = 7.5e4_jprb * log(1.02e5_jprb / ph(i,k))
    end do
    do k = 1, nl
      p = 0.5_jprb * (ph(i,k) + ph(i,k+1))
      geo(i,k) = 7.5e4_jprb * log(1.02e5_jprb / p)
      ! The exponent sets where the static energy of saturated air has its minimum.
      t(i,k) = max(200.0_jprb, 302.0_jprb * (p / 1.0e5_jprb)**(0.13_jprb + 0.01_jprb * mod(i, 9))) + 0.5_jprb * rand()
      qs(i,k) = r2es * exp(17.502_jprb * (t(i,k) - rtt) / (t(i,k) - 32.19_jprb)) / p
      th(i,k) = max(200.0_jprb, 302.0_jprb * (ph(i,k) / 1.0e5_jprb)**0.19_jprb) + 0.5_jprb * rand()
      qh(i,k) = min(0.5_jprb, r2es * exp(17.502_jprb * (th(i,k) - rtt) / (th(i,k) - 32.19_jprb)) / ph(i,k)) &
        & * (0.5_jprb + 0.6_jprb * rand())
      tu(i,k) = th(i,k) + 4.0_jprb * rand() - 1.0_jprb; qu(i,k) = qh(i,k) * (1.0_jprb + 0.5_jprb * rand())
    end do
    mfub(i) = 0.1_jprb * rand()
    ! Some columns have little precipitation or none.
    rain(i) = 2.0e-3_jprb * rand()
    if (mod(i, 6) == 0) rain(i) = 1.0e-4_jprb * rand()
    if (mod(i, 11) == 0) rain(i) = 0.0_jprb
  end do
  td = -1.0_jprb; qd = -2.0_jprb**(-10); mfd = 0.0_jprb; mfds = 0.0_jprb; mfdq = 0.0_jprb; dmfdp = 0.0_jprb
  open(newunit=u, file=trim(path), status='replace', action='write')
  call put('const', 0, 0, r2es); call put('const', 1, 0, retv); call put('const', 2, 0, ralvdcp)
  call put('const', 3, 0, ralsdcp); call put('const', 4, 0, rcpd); call put('const', 5, 0, rlvtt)
  call put('const', 6, 0, rlstt); call put('const', 7, 0, cumf%rmfdeps)
  call put2('th', th); call put2('qh', qh); call put2('t', t); call put2('qs', qs); call put2('geo', geo)
  call put2('tu', tu); call put2('qu', qu)
  do i = 1, nc
    call put('active', 0, i, merge(1.0_jprb, 0.0_jprb, active(i)))
    call put('top', 0, i, real(top(i), jprb)); call put('base', 0, i, real(base(i), jprb))
    call put('rain0', 0, i, rain(i)); call put('mfub', 0, i, mfub(i))
    do k = 1, nl + 1
      call put('ph', k - 1, i, ph(i,k)); call put('geoh', k - 1, i, geoh(i,k))
    end do
  end do
  call cudlfsn(phli, cumf, 1, nc, nc, nl, base, top, active, th, qh, t, qs, geo, geoh, ph, tu, qu, mfub, rain, &
    & td, qd, mfd, mfds, mfdq, dmfdp, first, down)
  call put2('td', td); call put2('qd', qd); call put2('mfd', mfd); call put2('mfds', mfds); call put2('mfdq', mfdq)
  call put2('dmfdp', dmfdp)
  do i = 1, nc
    call put('first', 0, i, real(first(i), jprb)); call put('down', 0, i, merge(1.0_jprb, 0.0_jprb, down(i)))
    call put('rain', 0, i, rain(i))
  end do
  close(u)
end program start
