! Stand-ins for the modules and routines around CLOUDSC, besides those in cloud/standins.F90. Written for this project.
! They hold only the components that the routines read. Only `recorder` does anything: it writes arrays from inside
! CLOUDSC.

module yommp0
  implicit none
  logical, parameter :: lscmec = .false.
end module yommp0

module yoerad
  use parkind1, only : jprb
  implicit none
  type terad
    real(kind=jprb) :: rcloud_frac_std = 1.0_jprb
  end type terad
end module yoerad

module yoevdf
  use parkind1, only : jprb
  implicit none
  type tvdf
    real(kind=jprb) :: reisthsc = 5.0_jprb
  end type tvdf
end module yoevdf

module yomsta
  use parkind1, only : jprb
  implicit none
  type tsta
    real(kind=jprb), allocatable :: stpre(:)
  end type tsta
end module yomsta

module yomdimv
  use parkind1, only : jpim
  implicit none
  type tdimv
    integer(kind=jpim) :: nflevg
  end type tdimv
end module yomdimv

module yomphy2
  use parkind1, only : jprb
  implicit none
  type tphy2
    real(kind=jprb) :: tsphy
  end type tphy2
end module yomphy2

! No small planet.
module yomdyncore
  use parkind1, only : jprb
  implicit none
  real(kind=jprb) :: rplrg = 1.0_jprb, rpldare = 1.0_jprb
end module yomdyncore

module recorder
  use, intrinsic :: iso_fortran_env, only : int64
  use parkind1, only : jpim, jprb
  implicit none
  integer :: unit
  character(len=1) :: tag
contains
  ! One number: name, row, column and the value in hexadecimal digits.
  subroutine put(name, k, c, x)
    character(len=*), intent(in) :: name
    integer(kind=jpim), intent(in) :: k, c
    real(kind=jprb), intent(in) :: x
    write(unit, '(a,2(1x,i0),1x,z16.16)') name, k, c, transfer(x, 0_int64)
  end subroutine put

  ! The values of x in layer jk for every fifth column. The row counts the layer and, faster, the other indices of x.
  subroutine record(name, jk, x)
    character(len=*), intent(in) :: name
    integer(kind=jpim), intent(in) :: jk
    real(kind=jprb), contiguous, intent(in) :: x(:,:)
    integer(kind=jpim) :: i, j
    do i = 1, size(x, 1), 5
      do j = 1, size(x, 2)
        call put(name//tag, size(x, 2) * (jk - 1) + j - 1, i, x(i,j))
      end do
    end do
  end subroutine record
end module recorder

! The namelist is empty, so the settings are the defaults.
subroutine posnam(unit, name)
  use parkind1, only : jpim
  implicit none
  integer(kind=jpim), intent(in) :: unit
  character(len=*), intent(in) :: name
  rewind(unit)
end subroutine posnam

subroutine abor1(text)
  implicit none
  character(len=*), intent(in) :: text
  error stop text
end subroutine abor1
