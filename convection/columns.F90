! Random numbers and output for the drivers. Written for this project.
module columns
  use, intrinsic :: iso_fortran_env, only : int64
  use parkind1, only : jpim, jprb
  implicit none
  integer(kind=jpim), parameter :: nc = 40, nl = 60
  integer(kind=int64) :: seed = 1
  integer(kind=jpim) :: u
contains

  ! Numbers between 0 and 1, the same with every compiler.
  function rand() result(x)
    real(kind=jprb) :: x
    seed = mod(seed * 48271_int64, 2147483647_int64)
    x = real(seed, jprb) / 2147483647.0_jprb
  end function rand

  subroutine put(name, k, c, a)
    character(len=*), intent(in) :: name
    integer(kind=jpim), intent(in) :: k, c
    real(kind=jprb), intent(in) :: a
    write(u, '(a,2(1x,i0),1x,z16.16)') name, k, c, transfer(a, 0_int64)
  end subroutine put

  subroutine put2(name, a)
    character(len=*), intent(in) :: name
    real(kind=jprb), intent(in) :: a(nc,nl)
    integer(kind=jpim) :: i, k
    do i = 1, nc
      do k = 1, nl
        call put(name, k - 1, i, a(i,k))
      end do
    end do
  end subroutine put2

end module columns

! OpenIFS calls this to stop.
subroutine abor1(cdtext)
  character(len=*) :: cdtext
  error stop cdtext
end subroutine abor1
