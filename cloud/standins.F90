! Stand-ins for the modules around some routines of the cloud scheme. Written for this project. They hold only the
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
  integer(kind=jpim), parameter :: nulout = 0
end module yomlun

! Computed as in yomcst.F90.
module yomcst
  use parkind1, only : jprb
  implicit none
  real(kind=jprb), parameter :: rkbol = 1.380658e-23_jprb, rnavo = 6.0221367e+23_jprb, r = rnavo * rkbol, &
    & rmd = 28.9644_jprb, rmv = 18.0153_jprb, rd = 1000._jprb * r / rmd, rv = 1000._jprb * r / rmv, &
    & rcpd = 3.5_jprb * rd, retv = rv / rd - 1.0_jprb, rtt = 273.16_jprb, rlvtt = 2.5008e+6_jprb, &
    & rlstt = 2.8345e+6_jprb, rg = 9.80665_jprb
end module yomcst

! Computed as in suphec.F90 and, for the range of convection, sucumf.F90.
module yoethf
  use parkind1, only : jprb
  use yomcst, only : rd, rv, rcpd, rtt, rlvtt, rlstt
  implicit none
  real(kind=jprb), parameter :: r2es = 611.21_jprb * rd / rv, r3les = 17.502_jprb, r3ies = 22.587_jprb, &
    & r4les = 32.19_jprb, r4ies = -0.7_jprb, r5les = r3les * (rtt - r4les), r5ies = r3ies * (rtt - r4ies), &
    & r5alvcp = r5les * rlvtt / rcpd, r5alscp = r5ies * rlstt / rcpd, ralvdcp = rlvtt / rcpd, &
    & ralsdcp = rlstt / rcpd, rtwat = rtt, rtice = rtt - 23._jprb, rticecu = rtt - 38._jprb, &
    & rtwat_rtice_r = 1.0_jprb / (rtwat - rtice), rtwat_rticecu_r = 1.0_jprb / (rtwat - rticecu), &
    & rkoop1 = 2.583_jprb, rkoop2 = 0.48116e-2_jprb
end module yoethf

! The values are those of sucldp.F90.
module yoecldp
  use parkind1, only : jpim, jprb
  use yomcst, only : rtt
  implicit none
  integer(kind=jpim), parameter :: nclv = 5, ncldql = 1, ncldqi = 2, ncldqr = 3, ncldqs = 4, ncldqv = 5
  type tecldp
    integer(kind=jpim) :: ncldtop = 2, nssopt = 1
    logical :: lcldbudc = .false., lcldbudl = .false., lcldbudi = .false., lcldbudt = .false., &
      & lcldbud_vertint = .false., lcldbud_timeint = .true.
    real(kind=jprb) :: ramid = 0.8_jprb, ramin = 1.e-8_jprb, rlmin = 1.e-8_jprb, rthomo = rtt - 38.0_jprb, &
      & rkooptau = 3.0_jprb * 3.6e3_jprb, rssicefactor = 1.0_jprb
  end type tecldp
end module yoecldp

module yoephli
  implicit none
  type tephli
    logical :: lphylin = .false.
  end type tephli
end module yoephli

module yoecumf
  use parkind1, only : jprb
  implicit none
  type tecumf
    real(kind=jprb) :: rmfadvw = 0.0_jprb, rmfadvwdd = 0.0_jprb
  end type tecumf
end module yoecumf

module yoephy
  implicit none
  type tephy
    logical :: lbud23 = .false.
  end type tephy
end module yoephy

module yoecnd
  use parkind1, only : jprb
  implicit none
  type tecnd
    real(kind=jprb) :: repqmi = 1.e-8_jprb
  end type tecnd
end module yoecnd

module spp_gen_mod
  use parkind1, only : jpim, jprb
  implicit none
  type spp_pert
    integer(kind=jpim) :: mp = 1
    real(kind=jprb) :: mu(2) = 0.0_jprb, xmag(2) = 0.0_jprb
  end type spp_pert
  type spp_model
    integer(kind=jpim) :: nrftotal = 1
    type(spp_pert) :: pn(2)
  end type spp_model
end module spp_gen_mod

! Stochastic perturbations are off.
module spp_mod
  use parkind1, only : jpim
  use spp_gen_mod, only : spp_model
  implicit none
  type spp_pointers
    integer(kind=jpim) :: qsatvervel = 1, ramid = 2
  end type spp_pointers
  type tspp_config
    logical :: lspp = .false., lramidlimit1 = .false.
    type(spp_model) :: sm
    type(spp_pointers) :: pptr
  end type tspp_config
end module spp_mod
