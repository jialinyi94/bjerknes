! Stand-ins for the modules around the semi-implicit solver. Written for this project. They hold only
! the components that the routines read. None computes anything.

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

! Computed as in yomcst.F90.
module yomcst
  use parkind1, only : jprb
  implicit none
  real(kind=jprb), parameter :: rpi = 2.0_jprb * asin(1.0_jprb), rday = 86400.0_jprb, &
    & rsiyea = 365.25_jprb * rday * 2.0_jprb * rpi / 6.283076_jprb, &
    & rsiday = rday / (1.0_jprb + rday / rsiyea), romega = 2.0_jprb * rpi / rsiday, &
    & ra = 6371229.0_jprb
end module yomcst

module geometry_mod
  use parkind1, only : jpim, jprb
  implicit none
  type tdim
    integer(kind=jpim) :: nsmax, nspec2, nump
  end type tdim
  type tdimv
    integer(kind=jpim) :: nflevl, nflsur
  end type tdimv
  type tgem
    real(kind=jprb) :: rstret = 1.0_jprb
  end type tgem
  type tlap
    integer(kind=jpim), allocatable :: myms(:), nasm0(:)
    real(kind=jprb), allocatable :: rlapdi(:)
  end type tlap
  type tmp
    integer(kind=jpim), allocatable :: mylevs(:)
  end type tmp
  type geometry
    type(tdim) :: yrdim
    type(tdimv) :: yrdimv
    type(tgem) :: yrgem
    type(tlap) :: yrlap
    type(tmp) :: yrmp
  end type geometry
end module geometry_mod

module yomdyn
  use parkind1, only : jprb
  implicit none
  type tdyn
    real(kind=jprb) :: rbt, rbts2
    real(kind=jprb), allocatable :: sivp(:)
  end type tdyn
end module yomdyn

module yomrip
  use parkind1, only : jprb
  implicit none
  type trip
    real(kind=jprb) :: tdt
  end type trip
end module yomrip

subroutine gstats(number, switch)
  integer, intent(in) :: number, switch
end subroutine gstats

! Both move fields between tasks. With one task they copy.
subroutine trstom(ydgeometry, ldnhdyn, ldnhx, pspdivg, pspdiv, ldfullm)
  use parkind1, only : jprb
  use geometry_mod, only : geometry
  type(geometry), intent(in) :: ydgeometry
  logical, intent(in) :: ldnhdyn, ldnhx, ldfullm
  real(kind=jprb), intent(in) :: pspdivg(:,:)
  real(kind=jprb), intent(out) :: pspdiv(:,:)
  pspdiv = pspdivg
end subroutine trstom

subroutine trmtos(ydgeometry, ldnhdyn, ldnhx, pspdiv, pspdivg, ldfullm)
  use parkind1, only : jprb
  use geometry_mod, only : geometry
  type(geometry), intent(in) :: ydgeometry
  logical, intent(in) :: ldnhdyn, ldnhx, ldfullm
  real(kind=jprb), intent(in) :: pspdiv(:,:)
  real(kind=jprb), intent(out) :: pspdivg(:,:)
  pspdivg = pspdiv
end subroutine trmtos
