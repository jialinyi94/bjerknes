! Interface of CUBIDIAG, written for this project.
interface
  subroutine cubidiag(kidia, kfdia, klon, klev, kctop, ld_lcumask, pa, pb, pr, pu)
    use parkind1, only : jpim, jprb
    integer(kind=jpim), intent(in) :: kidia, kfdia, klon, klev, kctop(klon)
    logical, intent(in) :: ld_lcumask(klon,klev)
    real(kind=jprb), intent(in) :: pa(klon,klev), pb(klon,klev), pr(klon,klev)
    real(kind=jprb), intent(out) :: pu(klon,klev)
  end subroutine cubidiag
end interface
