! Minimal stand-ins for OpenIFS infrastructure, so that the unmodified
! routines under test compile on their own. Written for this project.
! None of this takes part in the computed values.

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
  integer(kind=jpim), parameter :: nulout = 20, nulnam = 4, nulerr = 0
end module yomlun

module yomct0
  implicit none
  logical :: lr2d = .false., lecmwf = .true.
end module yomct0

! RPI enters the vertical coordinate in suvert; RD and RKAPPA enter sitnu and sigam. gphpre reads RD
! and RCVD only when NDLNPR = 1, which is not covered here. The values are those of yomcst.F90.
module yomcst
  use parkind1, only : jprb
  implicit none
  real(kind=jprb), parameter :: &
    & rd = 1000.0_jprb * (6.0221367e23_jprb * 1.380658e-23_jprb) / 28.9644_jprb, &
    & rcvd = 2.5_jprb * rd, rcpd = 3.5_jprb * rd, rkappa = rd / rcpd, &
    & rpi = 2.0_jprb * asin(1.0_jprb)
end module yomcst

subroutine abor1(message)
  character(len=*), intent(in) :: message
  write (0, *) message
  error stop 1
end subroutine abor1

#ifndef FINITE_ELEMENTS
! Reached only on branches that are not covered here.
subroutine verdisint()
  error stop "verdisint: finite elements are not covered"
end subroutine verdisint

subroutine posnam()
  error stop "posnam: namelists are not covered"
end subroutine posnam
#endif
