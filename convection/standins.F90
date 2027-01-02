! Stand-ins for modules that CUASCN and CUBASEN use and for a routine that CUININ names, besides those in the cloud
! directory. Written for this project.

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
