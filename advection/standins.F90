! Stand-ins for the modules around the interpolation routines. Written for this project. They hold only the
! components that the routines read. None computes anything.

module yomhook
  use parkind1, only : jpim, jprd
  implicit none
  integer, parameter :: jphook = jprd
  logical, parameter :: lhook = .false.
contains
  subroutine dr_hook(name, switch, handle)
    character(len=*), intent(in) :: name
    integer(kind=jpim), intent(in) :: switch
    real(kind=jphook), intent(inout) :: handle
  end subroutine dr_hook
end module yomhook

module yomlun
  use parkind1, only : jpim
  implicit none
  integer(kind=jpim), parameter :: nulout = 20, nulerr = 0
end module yomlun

module yomlun_ifsaux
  use yomlun, only : nulout
  implicit none
end module yomlun_ifsaux

module yomct0
  implicit none
  logical, parameter :: lallopr = .false.
end module yomct0

module yommp0
  use parkind1, only : jpim
  implicit none
  integer(kind=jpim), parameter :: nprintlev = 0, nproc = 1, myproc = 1
  logical, parameter :: lopt_rs6k = .false.   ! as in sumpini.F90, unless the computer is an RS6000
end module yommp0

module yomvert
  use parkind1, only : jprb
  implicit none
  type tveta
    real(kind=jprb), allocatable :: vetah(:), vetaf(:)
  end type tveta
end module yomvert

module geometry_mod
  use parkind1, only : jpim, jprb
  use yomvert, only : tveta
  implicit none
  type tdim
    integer(kind=jpim) :: ndglg
  end type tdim
  type tdimv
    integer(kind=jpim) :: nflevg
  end type tdimv
  type tvab
    real(kind=jprb), allocatable :: vbh(:)
  end type tvab
  type tcver
    logical :: lregeta = .false.
  end type tcver
  type tsta
    real(kind=jprb), allocatable :: stpreh(:), stpre(:)
  end type tsta
  type tcsgleg
    real(kind=jprb), allocatable :: rlatig(:)
  end type tcsgleg
  type tmp
    integer(kind=jpim) :: nfrstloff = 0
  end type tmp
  type geometry
    type(tdim) :: yrdim
    type(tdimv) :: yrdimv
    type(tvab) :: yrvab
    type(tveta) :: yrveta
    type(tcver) :: yrcver
    type(tsta) :: yrsta
    type(tcsgleg) :: yrcsgleg
    type(tmp) :: yrmp
    integer :: yrvfe, yrlap, yrcsgeom, yrcsgeom_nb, yrgsgeom, yrgsgeom_nb, yspgeom
  end type geometry
end module geometry_mod

subroutine abor1(message)
  character(len=*), intent(in) :: message
  write (0, *) message
  error stop 1
end subroutine abor1
