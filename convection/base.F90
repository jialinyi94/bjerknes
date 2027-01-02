! Call CUBASEN, which calls CUADJTQ, on made-up columns, after CUININ. Written for this project.
! Usage: base OUTPUT_FILE. Columns 1 to 40 are as in the convection scheme. Columns 41 to 80 are the same air as in the
! boundary layer scheme, which lets only the parcel from the ground rise. Double precision only.
program base
  use parkind1, only : jpim, jprb
  use yomcst, only : rcpd, retv, rd, rg
  use yoethf, only : r2es, ralvdcp, ralsdcp, ralfdcp
  use yoephli, only : tephli
  use yoecldp, only : tecldp
  use yoecumf, only : tecumf
  use spp_mod, only : tspp_config
  use columns, only : nc, nl, u, put, put2
  use moist_air, only : highest, make_air
  implicit none
#include "cubasen.intfb.h"
  type(tephli) :: phli
  type(tecldp) :: cldp
  type(tecumf) :: cumf
  type(tspp_config) :: spp
  integer(kind=jpim) :: i, k, use
  integer(kind=jpim), dimension(nc) :: cbot, botsc, ctop, dpl
  integer(kind=jpim), dimension(nc,nl) :: lab, lab0
  logical :: cum(nc), sc(nc)
  real(kind=jprb), dimension(nc,nl) :: t, q, qs, wu, wv, geo, th, qh, qsh, tu, qu, td, qd, uu, vu, ud, vd, lu, tu0, &
    & qu0, lu0, speed
  real(kind=jprb), dimension(nc,nl+1) :: ph, geoh, heat, moisture
  real(kind=jprb), dimension(nc) :: stress, cape, wbase
  real(kind=jprb) :: perturb(nc,1)
  character(len=512) :: path

  call get_command_argument(1, path)
  cumf%njkt2 = 12
  perturb = 0.0_jprb
  call make_air(ph, geoh, geo, t, q, qs, heat, moisture, stress)
  call cuinin(phli, cumf, 1, nc, nc, nl, t, q, qs, wu, wv, geo, ph, lab, th, qh, qsh, geoh, tu, qu, td, qd, uu, vu, &
    & ud, vd, lu)
  tu0 = tu; qu0 = qu; lu0 = lu; lab0 = lab
  open(newunit=u, file=trim(path), status='replace', action='write')
  call put('const', 0, 0, r2es); call put('const', 1, 0, retv); call put('const', 2, 0, ralvdcp)
  call put('const', 3, 0, ralsdcp); call put('const', 4, 0, rcpd); call put('const', 5, 0, rd)
  call put('const', 6, 0, rg); call put('const', 7, 0, ralfdcp); call put('const', 8, 0, real(cumf%njkt2, jprb))
  call put('const', 9, 0, real(highest, jprb))
  call put2('ten', t); call put2('qen', q); call put2('qs', qs); call put2('geo', geo); call put2('th', th)
  call put2('qh', qh)
  do i = 1, nc
    do k = 1, nl + 1
      call put('ph', k - 1, i, ph(i,k)); call put('geoh', k - 1, i, geoh(i,k))
    end do
    call put('heat', 0, i, heat(i,nl+1)); call put('moisture', 0, i, moisture(i,nl+1))
    call put('stress', 0, i, stress(i))
  end do
  do use = 0, 1
    tu = tu0; qu = qu0; lu = lu0; lab = lab0; speed = -7.0_jprb; cum = .false.; cbot = 7
    call cubasen(phli, cldp, cumf, spp, 1, nc, nc, nl, merge(nl, highest, use == 1), use == 1, th, qh, geoh, ph, &
      & moisture, heat, perturb, stress, t, q, qs, geo, tu, qu, lu, speed, wbase, lab, cum, sc, cbot, botsc, ctop, &
      & dpl, cape)
    do i = 1, nc
      do k = 1, nl
        call put('tu', k - 1, i + nc * use, tu(i,k)); call put('qu', k - 1, i + nc * use, qu(i,k))
        call put('lu', k - 1, i + nc * use, lu(i,k)); call put('speed', k - 1, i + nc * use, speed(i,k))
        call put('lab', k - 1, i + nc * use, real(lab(i,k), jprb))
      end do
      call put('int', 0, i + nc * use, merge(1.0_jprb, 0.0_jprb, cum(i)))
      call put('int', 1, i + nc * use, merge(1.0_jprb, 0.0_jprb, sc(i)))
      call put('int', 2, i + nc * use, real(cbot(i), jprb)); call put('int', 3, i + nc * use, real(botsc(i), jprb))
      call put('int', 4, i + nc * use, real(ctop(i), jprb)); call put('int', 5, i + nc * use, real(dpl(i), jprb))
      call put('cape', 0, i + nc * use, cape(i)); call put('wbase', 0, i + nc * use, wbase(i))
    end do
  end do
  close(u)
end program base
