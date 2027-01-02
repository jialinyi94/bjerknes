interface
  subroutine surf_inq(ydsurf, prepust)
    use, intrinsic :: iso_c_binding, only : c_ptr
    use parkind1, only : jprb
    type(c_ptr), intent(in) :: ydsurf
    real(kind=jprb), optional, intent(out) :: prepust
  end subroutine surf_inq
end interface
