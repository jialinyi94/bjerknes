interface
  subroutine trstom(ydgeometry, ldnhdyn, ldnhx, pspdivg, pspdiv, ldfullm)
    use parkind1, only : jprb
    use geometry_mod, only : geometry
    type(geometry), intent(in) :: ydgeometry
    logical, intent(in) :: ldnhdyn, ldnhx, ldfullm
    real(kind=jprb), intent(in) :: pspdivg(:,:)
    real(kind=jprb), intent(out) :: pspdiv(:,:)
  end subroutine trstom
end interface
