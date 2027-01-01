! Stand-in for a module that CUASCN uses, besides those in the cloud directory. Written for this project.

module yom_ygfl
  use parkind1, only : jpim
  implicit none
  type type_gfld
    integer(kind=jpim) :: nactaero = 0
  end type type_gfld
end module yom_ygfl
