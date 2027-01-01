! Stand-ins for the infrastructure around the finite-element setup, added to those in
! compare/fortran/standins. Written for this project. None takes part in the computed values.

module yommp0
  use parkind1, only : jpim
  implicit none
  logical, parameter :: loutput = .false.
  integer(kind=jpim), parameter :: nprintlev = 0
end module yommp0

module oml_mod
  implicit none
contains
  logical function oml_in_parallel()
    oml_in_parallel = .false.
  end function oml_in_parallel
end module oml_mod

! Only the components that the vertical setup reads, and placeholders for those it names.
module geometry_mod
  use yomcver, only : tcver
  use yomdimv, only : tdimv
  use yomvert, only : tvab, tveta, tvfe
  implicit none
  type tdim
    integer :: nproma = 16   ! block length for the matrix product
  end type tdim
  type geometry
    logical :: lnonhyd_geom = .false.
    type(tdim) :: yrdim
    type(tdimv) :: yrdimv
    type(tvab) :: yrvab
    type(tveta) :: yrveta
    type(tvfe) :: yrvfe
    type(tcver) :: yrcver
    integer :: yrsta, yrlap, yrcsgleg, yrcsgeom, yrcsgeom_nb, yrgsgeom, yrgsgeom_nb, yspgeom
  end type geometry
end module geometry_mod

! The settings come from an empty namelist, so they are the defaults.
subroutine posnam(unit, name)
  use parkind1, only : jpim
  integer(kind=jpim), intent(in) :: unit
  character(len=*), intent(in) :: name
  rewind (unit)
end subroutine posnam

! The eigenvalues are only printed.
subroutine eigsol(n, m, a, re, im, k, vec, iw, w, ierr)
  use parkind1, only : jpim, jprb
  integer(kind=jpim), intent(in) :: n, m, k
  real(kind=jprb), intent(in) :: a(*)
  real(kind=jprb), intent(out) :: re(*), im(*), vec(*), w(*)
  integer(kind=jpim), intent(out) :: iw(*), ierr
  re(1:n) = 0
  im(1:n) = 0
  ierr = 0
end subroutine eigsol

! Reached only on branches that are not covered here.
#define ABSENT(name) subroutine name(); error stop "name: not covered"; end subroutine name
ABSENT(suvertfe1)
ABSENT(suvertfe3)
ABSENT(suvertfe3d)
ABSENT(sunh_vertfe1d)
ABSENT(sunh_vertfe1dd)
ABSENT(sunh_vertfe3d)
ABSENT(sunh_vertfe3dbc)
ABSENT(sunh_vertfe3dd)
ABSENT(sunh_vertfespline_half)
ABSENT(sunh_vertfespline_inv)
ABSENT(suvfe_testoper)
ABSENT(verder)
ABSENT(ssort)
