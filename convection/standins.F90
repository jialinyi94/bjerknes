! Stand-ins for a module that CUASCN uses and for a routine that CUININ names, besides those in the cloud directory.
! Written for this project.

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
