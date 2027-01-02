interface
  subroutine surf_inq(ydsurf, prepust)
    use parkind1, only : jprb
    integer, intent(in) :: ydsurf
    real(kind=jprb), optional, intent(out) :: prepust
  end subroutine surf_inq
end interface
