! Stand-in for the module with the settings of the cloud scheme. Written for this project.
! The values are those of sucldp.F90.
module yoecldp
  use parkind1, only : jpim, jprb
  use yomcst, only : rtt
  implicit none
  integer(kind=jpim), parameter :: nclv = 5, ncldql = 1, ncldqi = 2, ncldqr = 3, ncldqs = 4, ncldqv = 5
  type tecldp
    integer(kind=jpim) :: ncldtop = 2, nssopt = 1
    logical :: lcldbudc = .false., lcldbudl = .false., lcldbudi = .false., lcldbudt = .false., &
      & lcldbud_vertint = .false., lcldbud_timeint = .true., &
      & laerliqautocp = .false., laerliqautocpb = .false.
    real(kind=jprb) :: ramid = 0.8_jprb, ramin = 1.e-8_jprb, rlmin = 1.e-8_jprb, rthomo = rtt - 38.0_jprb, &
      & rkooptau = 3.0_jprb * 3.6e3_jprb, rssicefactor = 1.0_jprb
  end type tecldp
end module yoecldp
