interface
  subroutine cuadjtq(ydephli, kidia, kfdia, klon, klev, kk, psp, pt, pq, ldflag, kcall, ldoflag)
    use parkind1, only : jpim, jprb
    use yoephli, only : tephli
    type(tephli), intent(in) :: ydephli
    integer(kind=jpim), intent(in) :: kidia, kfdia, klon, klev, kk, kcall
    real(kind=jprb), intent(in) :: psp(klon)
    real(kind=jprb), intent(inout) :: pt(klon,klev), pq(klon,klev)
    logical, intent(in) :: ldflag(klon)
    logical, optional, intent(in) :: ldoflag(klon)
  end subroutine cuadjtq
end interface
