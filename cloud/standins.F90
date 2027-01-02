! Stand-ins for the modules around some routines of the cloud and convection schemes. Written for this project. They hold
! only the components that the routines read. None computes anything.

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
  integer(kind=jpim) :: nulnam = 11
end module yomlun

! Computed as in yomcst.F90.
module yomcst
  use parkind1, only : jprb
  implicit none
  real(kind=jprb), parameter :: rkbol = 1.380658e-23_jprb, rnavo = 6.0221367e+23_jprb, r = rnavo * rkbol, &
    & rmd = 28.9644_jprb, rmv = 18.0153_jprb, rd = 1000._jprb * r / rmd, rv = 1000._jprb * r / rmv, &
    & rcpd = 3.5_jprb * rd, retv = rv / rd - 1.0_jprb, rtt = 273.16_jprb, rlvtt = 2.5008e+6_jprb, &
    & rlstt = 2.8345e+6_jprb, rlmlt = rlstt - rlvtt, rg = 9.80665_jprb, ra = 6371229._jprb, rpi = 3.14159265358979323846_jprb
  ! For functions that CUCALLN defines and does not use.
  real(kind=jprb), parameter :: rcpv = 0, rcw = 0, rcs = 0, ralpw = 0, rbetw = 0, rgamw = 0, ralps = 0, rbets = 0, rgams = 0, &
    & ralpd = 0, rbetd = 0, rgamd = 0
end module yomcst

! Computed as in suphec.F90 and, for the range of convection, sucumf.F90.
module yoethf
  use parkind1, only : jprb
  use yomcst, only : rd, rv, rcpd, rtt, rlvtt, rlstt
  implicit none
  real(kind=jprb), parameter :: r2es = 611.21_jprb * rd / rv, r3les = 17.502_jprb, r3ies = 22.587_jprb, &
    & r4les = 32.19_jprb, r4ies = -0.7_jprb, r5les = r3les * (rtt - r4les), r5ies = r3ies * (rtt - r4ies), &
    & r5alvcp = r5les * rlvtt / rcpd, r5alscp = r5ies * rlstt / rcpd, ralvdcp = rlvtt / rcpd, &
    & ralsdcp = rlstt / rcpd, ralfdcp = (rlstt - rlvtt) / rcpd, rtwat = rtt, rtice = rtt - 23._jprb, rticecu = rtt - 38._jprb, &
    & rtbercu = rtt - 5.0_jprb, &
    & rtwat_rtice_r = 1.0_jprb / (rtwat - rtice), rtwat_rticecu_r = 1.0_jprb / (rtwat - rticecu), &
    & rkoop1 = 2.583_jprb, rkoop2 = 0.48116e-2_jprb, rvtmp2 = 0.0_jprb
end module yoethf

module yoephli
  use parkind1, only : jprb
  implicit none
  type tephli
    logical :: lphylin = .false.
    ! Used only with lphylin.
    real(kind=jprb) :: rlptrc = 0.0_jprb, rlpal1 = 0.0_jprb, rlpal2 = 0.0_jprb
  end type tephli
end module yoephli

module yophnc
  implicit none
  type tphnc
    logical :: lencld2 = .false., lepcld2 = .false.
  end type tphnc
end module yophnc

module yoecumf
  use parkind1, only : jpim, jprb
  use yomcst, only : rg
  implicit none
  ! As in sucumf.F90. rtaumel has the factor 0.66 in the order of that file.
  type tecumf
    logical :: lmfdsnow = .true., lmfenthcons = .false., lmfwetb = .true., lmfglac = .true.
    real(kind=jprb) :: rmfcfl = 3.0_jprb, rcucov = 0.05_jprb, rcpecons = 5.44e-4_jprb / rg, rcvrfactor = 5.09e-3_jprb, &
      & rtaumel = 5._jprb * 3.6e3_jprb * 0.66_jprb, rhebc = 0.92_jprb, entrdd = 3.0e-4_jprb, rmfcmin = 1.0e-8_jprb
    integer(kind=jpim) :: njkt1 = 0, njkt2 = 0, njkt3 = 0, njkt4 = 0, njkt5 = 0, njkt6 = 0, njkt7 = 0
    logical :: lmfdd = .true., lmfmid = .true., lscvliq = .true.
    real(kind=jprb) :: entrorg = 1.75e-3_jprb, entshalp = 2.0_jprb, detrpen = 0.75e-4_jprb, rprcon = 1.4e-3_jprb, &
      & rmflia = 2.0_jprb
    real(kind=jprb) :: rmfdeps = 0.3_jprb, rdepths = 2.0e4_jprb, entstpc1 = 0.8_jprb, &
      & entstpc2 = 2.0e-4_jprb, entstpc3 = 3.0_jprb
    real(kind=jprb) :: rmfsoltq = 1.0_jprb, rmfsoluv = 1.0_jprb, rmfsolrhs = 0.0_jprb, rmfadvw = 0.0_jprb, rmfadvwdd = 0.0_jprb
    logical :: lmfpen = .true., lmfscv = .true., lmfdudv = .true., lmfuvdis = .true., lmfcuca = .false., &
      & lmfsmooth = .false., lmfwstar = .false.
    real(kind=jprb) :: rmfsolct = 1.0_jprb, rtaua = 1.0_jprb, rcapdcycl = 2.0_jprb, rcapqadv = 0.8_jprb, &
      & rmincape = 0.05_jprb, ruvper = 0.3_jprb
  end type tecumf
end module yoecumf

module yoephy
  use, intrinsic :: iso_c_binding, only : c_ptr, c_null_ptr
  implicit none
  type tephy
    logical :: lepcld = .true., lecumf = .true., leradi = .true., lbud23 = .false., lrad_cloud_inhomog = .false.
    ! Tracers and lightning, which the comparisons leave out.
    logical :: lmftrac = .false., lmfscav = .false., lelight = .false.
    ! Stands for the data of the surface scheme.
    type(c_ptr) :: ysurf = c_null_ptr
    ! Lakes, the skin of the ocean, and snow in several layers.
    logical :: leflake = .true., leocwa = .true., leocco = .true., lesnml = .false.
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
    integer(kind=jpim) :: mp = 1, nrf = 1
    real(kind=jprb) :: sdev = 0.0_jprb, mu(2) = 0.0_jprb, xmag(2) = 0.0_jprb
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
    integer(kind=jpim) :: qsatvervel = 1, ramid = 2, rcldiff = 0, rclcrit = 0, rlcritsnow = 0, rainevap = 0, &
      & snowsublim = 0, cloudinhom = 0, cududv = 0, cududvs = 0, &
      & entrorg = 0, entshalp = 0, detrpen = 0, rprcon = 0, entstpc1 = 0, rtau = 0, &
      & vdexc = 0, rkap = 0, rkap1 = 0, rkap2 = 0, rkap3 = 0
  end type spp_pointers
  type tspp_config
    logical :: lspp = .false., lramidlimit1 = .false.
    type(spp_model) :: sm
    type(spp_pointers) :: pptr
  end type tspp_config
end module spp_mod
