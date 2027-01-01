! Call CUADJTQ on made-up points, for each value of KCALL. Written for this project. Usage: adjust OUTPUT_FILE.
! In the output, the column is KCALL + 1 and the row is the point. Double precision only.
program adjust
  use parkind1, only : jpim, jprb
  use yomcst, only : rtt, rd, rv, retv
  use yoethf, only : r2es, ralvdcp, ralsdcp
  use yoephli, only : tephli
  use columns, only : u, rand, put
  implicit none
  interface
    subroutine cuadjtq(ydephli, kidia, kfdia, klon, klev, kk, psp, pt, pq, ldflag, kcall, ldoflag)
      use parkind1, only : jpim, jprb
      use yoephli, only : tephli
      type(tephli), intent(in) :: ydephli
      integer(kind=jpim), intent(in) :: kidia, kfdia, klon, klev, kk, kcall
      real(kind=jprb), intent(in) :: psp(klon)
      real(kind=jprb), intent(inout) :: pt(klon,klev), pq(klon,klev)
      logical, intent(in) :: ldflag(klon)
      logical, optional, intent(in) :: ldoflag(klon)
    end subroutine cuadjtq
  end interface
  integer(kind=jpim), parameter :: n = 400
  type(tephli) :: phli
  integer(kind=jpim) :: i, kcall
  real(kind=jprb) :: p(n), e
  real(kind=jprb), dimension(n,3) :: t, q, t0, q0
  logical :: active(n), liquid(n)
  character(len=512) :: path

  call get_command_argument(1, path)
  open(newunit=u, file=trim(path), status='replace', action='write')
  call put('const', 0, 0, r2es)
  call put('const', 1, 0, retv)
  call put('const', 2, 0, ralvdcp)
  call put('const', 3, 0, ralsdcp)
  do kcall = 0, 6
    do i = 1, n
      ! From 190 K to 320 K and from 50 hPa to 1050 hPa.
      t(i,:) = 190.0_jprb + 130.0_jprb * rand()
      p(i) = 5.0e3_jprb * 21.0_jprb**rand()
      ! Warm air at low pressure reaches the cap on the vapour pressure.
      if (mod(i, 20) == 0) then
        t(i,:) = 300.0_jprb + 20.0_jprb * rand()
        p(i) = 2.0e3_jprb + 4.0e3_jprb * rand()
      end if
      ! Relative humidity over liquid up to 1.6.
      e = 611.21_jprb * exp(17.502_jprb * (t(i,1) - rtt) / (t(i,1) - 32.19_jprb))
      q(i,:) = 1.6_jprb * rand() * rd / rv * min(e / p(i), 0.8_jprb)
      active(i) = mod(i, 7) /= 0
      liquid(i) = rand() < 0.5_jprb
    end do
    ! The level above and the one below have other values, and must stay as they are.
    t(:,1) = t(:,2) + 1.0_jprb; t(:,3) = t(:,2) - 2.0_jprb; q(:,1) = 0.5_jprb * q(:,2); q(:,3) = 2.0_jprb * q(:,2)
    t0 = t; q0 = q
    if (kcall == 6) then
      call cuadjtq(phli, 1, n, n, 3, 2, p, t, q, active, kcall, liquid)
    else
      call cuadjtq(phli, 1, n, n, 3, 2, p, t, q, active, kcall)
    end if
    do i = 1, n
      if (t(i,1) /= t0(i,1) .or. t(i,3) /= t0(i,3) .or. q(i,1) /= q0(i,1) .or. q(i,3) /= q0(i,3)) &
        & error stop 'another level has changed'
      call put('p', i - 1, kcall + 1, p(i))
      call put('t0', i - 1, kcall + 1, t0(i,2)); call put('q0', i - 1, kcall + 1, q0(i,2))
      call put('t', i - 1, kcall + 1, t(i,2)); call put('q', i - 1, kcall + 1, q(i,2))
      call put('active', i - 1, kcall + 1, merge(1.0_jprb, 0.0_jprb, active(i)))
      call put('liquid', i - 1, kcall + 1, merge(1.0_jprb, 0.0_jprb, liquid(i)))
    end do
  end do
  close(u)
end program adjust

subroutine abor1(cdtext)
  character(len=*) :: cdtext
  error stop cdtext
end subroutine abor1
