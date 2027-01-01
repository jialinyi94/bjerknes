interface
  subroutine trmtos(ydgeometry, ldnhdyn, ldnhx, pspdiv, pspdivg, ldfullm)
    use parkind1, only : jprb
    use geometry_mod, only : geometry
    type(geometry), intent(in) :: ydgeometry
    logical, intent(in) :: ldnhdyn, ldnhx, ldfullm
    real(kind=jprb), intent(in) :: pspdiv(:,:)
    real(kind=jprb), intent(out) :: pspdivg(:,:)
  end subroutine trmtos
end interface
