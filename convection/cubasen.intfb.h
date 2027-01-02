interface
  subroutine cubasen(ydephli, ydecldp, ydecumf, ydspp_config, kidia, kfdia, klon, klev, kindex, ldmixs, ptenh, pqenh,  &
    & pgeoh, paph, pqhfl, pahfs, pgp2dspp, pkmfl, pten, pqen, pqsen, pgeo, ptu, pqu, plu, pwu2h,  &
    & pwubase, klab, ldcum, ldsc, kcbot, kbotsc, kctop, kdpl, pcape)
    use parkind1, only : jpim, jprb
    use yoephli, only : tephli
    use yoecldp, only : tecldp
    use yoecumf, only : tecumf
    use spp_mod, only : tspp_config
    type(tephli), intent(in) :: ydephli
    type(tecldp), intent(in) :: ydecldp
    type(tecumf), intent(in) :: ydecumf
    type(tspp_config), intent(in) :: ydspp_config
    integer(kind=jpim), intent(in) :: kidia
    integer(kind=jpim), intent(in) :: kfdia
    integer(kind=jpim), intent(in) :: klon
    integer(kind=jpim), intent(in) :: klev
    integer(kind=jpim), intent(in) :: kindex
    logical, intent(in) :: ldmixs
    real(kind=jprb), intent(in) :: ptenh(klon,klev)
    real(kind=jprb), intent(in) :: pqenh(klon,klev)
    real(kind=jprb), intent(in) :: pgeoh(klon,klev+1)
    real(kind=jprb), intent(in) :: paph(klon,klev+1)
    real(kind=jprb), intent(in) :: pqhfl(klon,klev+1)
    real(kind=jprb), intent(in) :: pahfs(klon,klev+1)
    real(kind=jprb), intent(in) :: pgp2dspp(klon,*)
    real(kind=jprb), intent(in) :: pkmfl(klon)
    real(kind=jprb), intent(in) :: pten(klon,klev)
    real(kind=jprb), intent(in) :: pqen(klon,klev)
    real(kind=jprb), intent(in) :: pqsen(klon,klev)
    real(kind=jprb), intent(in) :: pgeo(klon,klev)
    real(kind=jprb), intent(inout) :: ptu(klon,klev)
    real(kind=jprb), intent(inout) :: pqu(klon,klev)
    real(kind=jprb), intent(inout) :: plu(klon,klev)
    real(kind=jprb), intent(inout) :: pwu2h(klon,klev)
    real(kind=jprb), intent(out) :: pwubase(klon)
    integer(kind=jpim), intent(inout) :: klab(klon,klev)
    logical, intent(inout) :: ldcum(klon)
    logical, intent(out) :: ldsc(klon)
    integer(kind=jpim), intent(inout) :: kcbot(klon)
    integer(kind=jpim), intent(out) :: kbotsc(klon)
    integer(kind=jpim), intent(out) :: kctop(klon)
    integer(kind=jpim), intent(out) :: kdpl(klon)
    real(kind=jprb), intent(out) :: pcape(klon)
  end subroutine cubasen
end interface
