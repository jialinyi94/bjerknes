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

! Values from suvdfs.F90. VDFEXCU uses only the one for unstable air.
module yoevdfs
  use parkind1, only : jprb
  implicit none
  real(kind=jprb), parameter :: rchba = 1, rchbb = 2.0_jprb / 3, rchbc = 5, rchbd = 0.35_jprb, rchb23a = 2.0_jprb / 3, &
    & rchbbcd = rchbb * rchbc / rchbd, rchbcd = rchbc / rchbd, rcheta = 5, rchetb = 4, rcdhalf = 16, &
    & rcdhpi2 = 1.5707963267948966_jprb
end module yoevdfs

! Values from sugwd.F90.
module yoegwd
  use parkind1, only : jpim
  implicit none
  type tegwd
    logical :: lrdiff_strato = .false.
    integer(kind=jpim) :: ndiff_strato = 5
  end type tegwd
end module yoegwd

! Gives the least friction velocity, as suvexc_mod.F90 sets it. VDFDPBL asks for it and does not use it.
subroutine surf_inq(ydsurf, prepust)
  use parkind1, only : jprb
  implicit none
  integer, intent(in) :: ydsurf
  real(kind=jprb), optional, intent(out) :: prepust
  if (present(prepust)) prepust = 0.0001_jprb
end subroutine surf_inq
