! Stand-ins for the modules around the coupling of the physics, besides those in cloud/standins.F90. Written for this
! project. They hold only the components that the routines read. None computes anything.

module yomct3
  use parkind1, only : jpim
  implicit none
  integer(kind=jpim) :: nstep = 0
end module yomct3

module yomphy2
  use parkind1, only : jprb
  implicit none
  type tphy2
    real(kind=jprb) :: tsphy
  end type tphy2
end module yomphy2

! By default vapour, cloudy area and ozone are averaged along the trajectory (lphy), and the other fields are not.
module yom_ygfl
  use parkind1, only : jpim
  implicit none
  type type_gfl_comp
    logical :: lt1 = .true., lphy = .false.
    integer(kind=jpim) :: mp1 = 1, mp9_ph = 1, mpslp = 1
  end type type_gfl_comp
  type type_gfld
    integer(kind=jpim) :: numflds = 7, ndim = 7, ndim1 = 7, ndimslp = 3
    type(type_gfl_comp) :: ycomp(7), yq, ya, yo3, yl, yi, yr, ys
  end type type_gfld
end module yom_ygfl

module geometry_mod
  use parkind1, only : jpim
  implicit none
  type tdim
    integer(kind=jpim) :: nproma
  end type tdim
  type tdimv
    integer(kind=jpim) :: nflevg, nflsa, nflen
  end type tdimv
  type tunused
  end type tunused
  type geometry
    type(tdim) :: yrdim
    type(tdimv) :: yrdimv
    type(tunused) :: yrgem, yrmp
  end type geometry
end module geometry_mod

module yomslphy
  use parkind1, only : jpim, jprb
  implicit none
  type tslphy
    integer(kind=jpim) :: nvtend = 3, mu_savtend = 1, mv_savtend = 2, mt_savtend = 3
    real(kind=jprb), allocatable :: rslwx(:)
  end type tslphy
end module yomslphy

module yomphyder
  use parkind1, only : jpim, jprb
  implicit none
  type dimension_type
    integer(kind=jpim) :: kidia, kfdia, klon, klev
  end type dimension_type
  type mask_gfl_type
    logical :: q = .true., a = .true., o3 = .true., ql = .true., qi = .true., qr = .true., qs = .true., tke = .false.
  end type mask_gfl_type
  type state_type
    real(kind=jprb), allocatable :: u(:,:), v(:,:), t(:,:), q(:,:), a(:,:), o3(:,:), tke(:,:), cld(:,:,:)
    type(mask_gfl_type) :: keymask
  end type state_type
end module yomphyder

module type_model
  use parkind1, only : jpim
  use yom_ygfl, only : type_gfld
  use yoecldp, only : tecldp
  use yoephy, only : tephy
  use yomslphy, only : tslphy
  use yomphy2, only : tphy2
  implicit none
  type trip
    integer(kind=jpim) :: nstart = 0
  end type trip
  type tgconf
    type(type_gfld) :: ygfl
    type(trip) :: yrrip
  end type tgconf
  type tphyec
    type(tecldp) :: yrecldp
    type(tephy) :: yrephy
  end type tphyec
  type tphyg
    type(tslphy) :: yrslphy
  end type tphyg
  type tphymf
    type(tphy2) :: yrphy2
  end type tphymf
  type model
    type(tgconf) :: yrml_gconf
    type(tphyec) :: yrml_phy_ec
    type(tphyg) :: yrml_phy_g
    type(tphymf) :: yrml_phy_mf
  end type model
end module type_model
