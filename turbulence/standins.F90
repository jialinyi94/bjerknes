! Stand-ins for modules of OpenIFS that the turbulence scheme uses, with the default values. Written for this project.
module yomdyncore
  use parkind1, only : jprb
  implicit none
  real(kind=jprb) :: rplrg = 1.0_jprb, rpldare = 1.0_jprb
end module yomdyncore

module parphy
  use parkind1, only : jprb
  implicit none
  real(kind=jprb), parameter :: rkap = 0.4_jprb, repdu2 = (0.1_jprb)**2
end module parphy

! Values from suvdf.F90.
module yoevdf
  use parkind1, only : jprb
  implicit none
  type tvdf
    real(kind=jprb) :: rtofdalpha = 24._jprb
  end type tvdf
end module yoevdf

! Gives the least friction velocity, which VDFDPBL asks for and does not use.
subroutine surf_inq(ydsurf, prepust)
  use parkind1, only : jprb
  implicit none
  integer, intent(in) :: ydsurf
  real(kind=jprb), optional, intent(out) :: prepust
  if (present(prepust)) prepust = 0.0001_jprb
end subroutine surf_inq
