! Output of the arguments of a routine, for the drivers that call the whole scheme. Written for this project.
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
