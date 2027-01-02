! Stand-ins for modules that CUASCN, CUBASEN, CUMASTRN and CUCALLN use and for routines that they and CUININ name, besides
! those in the cloud directory. Written for this project.

module yom_ygfl
  use parkind1, only : jpim
  implicit none
  type type_gfld
    integer(kind=jpim) :: nactaero = 0
  end type type_gfld
end module yom_ygfl

! CUININ calls the version for the linear model only if LPHYLIN is set.
subroutine cuadjtqs
  implicit none
  error stop 'cuadjtqs: not used in the comparisons'
end subroutine cuadjtqs

module yomdyncore
  use parkind1, only : jprb
  implicit none
  real(kind=jprb) :: rplrg = 1.0_jprb, rpldare = 1.0_jprb
end module yomdyncore

module parphy
  use parkind1, only : jprb
  implicit none
  real(kind=jprb), parameter :: rkap = 0.4_jprb
end module parphy

module yomchem
  implicit none
  type tchem
    logical :: lchem_light = .false.
  end type tchem
end module yomchem

module model_physics_ecmwf_mod
  use yoecldp, only : tecldp
  use yoecumf, only : tecumf
  use yoephy, only : tephy
  use yoecnd, only : tecnd
  implicit none
  type model_physics_ecmwf_type
    type(tecldp) :: yrecldp
    type(tecumf) :: yrecumf
    type(tephy) :: yrephy
    type(tecnd) :: yrecnd
  end type model_physics_ecmwf_type
end module model_physics_ecmwf_mod

module model_physics_simplinear_mod
  use yoephli, only : tephli
  use yophnc, only : tphnc
  implicit none
  type model_physics_simplinear_type
    type(tephli) :: yrephli
    type(tphnc) :: yrphnc
    ! Passed on to CUCTRACER only.
    integer :: yrcumfs = 0, yrecumf2 = 0
  end type model_physics_simplinear_type
end module model_physics_simplinear_mod

! CUMASTRN calls it only if there are tracers.
subroutine cuctracer
  implicit none
  error stop 'cuctracer: not used in the comparisons'
end subroutine cuctracer

! CUCALLN calls it only without the cloud scheme.
subroutine custrat
  implicit none
  error stop 'custrat: not used in the comparisons'
end subroutine custrat

! The number of steps from one computation of the radiation to the next.
module yoerad
  use parkind1, only : jpim
  implicit none
  type terad
    integer(kind=jpim) :: nradfr = 1
  end type terad
end module yoerad

module yomct3
  use parkind1, only : jpim
  implicit none
  integer(kind=jpim) :: nstep = 0
end module yomct3

module yomphyder
  use parkind1, only : jprb
  implicit none
  type state_type
    real(kind=jprb), allocatable, dimension(:,:) :: u, v, t, q
  end type state_type
end module yomphyder
