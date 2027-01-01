interface
  subroutine cloud_supersatcheck(ydecldp, kidia, kfdia, klon, klev, kftliqice, pt, pq, pa, pp, psurf, pt_adj, pq_adj, &
    & pa_adj, pl_adj, pi_adj)
    use parkind1, only : jpim, jprb
    use yoecldp, only : tecldp
    type(tecldp), intent(in) :: ydecldp
    integer(kind=jpim), intent(in) :: kidia, kfdia, klon, klev, kftliqice
    real(kind=jprb), intent(in) :: pt(klon), pq(klon), pa(klon), pp(klon), psurf(klon)
    real(kind=jprb), intent(out) :: pt_adj(klon), pq_adj(klon), pa_adj(klon), pl_adj(klon), pi_adj(klon)
  end subroutine cloud_supersatcheck
end interface
