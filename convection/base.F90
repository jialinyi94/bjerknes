! Call CUBASEN, which calls CUADJTQ, on made-up columns, after CUININ. Written for this project.
! Usage: base OUTPUT_FILE. Columns 1 to 40 are as in the convection scheme. Columns 41 to 80 are the same air as in the
! boundary layer scheme, which lets only the parcel from the ground rise. Double precision only.
program base
  use parkind1, only : jpim, jprb
  use yomcst, only : rcpd, retv, rtt, rlvtt, rlstt, rd, rg
  use yoethf, only : r2es, r3les, r3ies, r4les, r4ies, r5les, r5ies, r5alvcp, r5alscp, ralvdcp, ralsdcp, ralfdcp, &
    & rtwat, rtice, rticecu, rtwat_rtice_r, rtwat_rticecu_r
  use yoephli, only : tephli
  use yoecldp, only : tecldp
  use yoecumf, only : tecumf
  use spp_mod, only : tspp_config
  use columns, only : nc, nl, u, rand, put, put2
  implicit none
#include "cubasen.intfb.h"
  type(tephli) :: phli
  type(tecldp) :: cldp
  type(tecumf) :: cumf
  type(tspp_config) :: spp
  integer(kind=jpim) :: i, k, use, highest
  integer(kind=jpim), dimension(nc) :: cbot, botsc, ctop, dpl
  integer(kind=jpim), dimension(nc,nl) :: lab, lab0
  logical :: cum(nc), sc(nc)
  real(kind=jprb), dimension(nc,nl) :: t, q, qs, wu, wv, geo, th, qh, qsh, tu, qu, td, qd, uu, vu, ud, vd, lu, tu0, &
    & qu0, lu0, speed
  real(kind=jprb), dimension(nc,nl+1) :: ph, geoh, heat, moisture
  real(kind=jprb), dimension(nc) :: stress, cape, wbase
  real(kind=jprb) :: perturb(nc,1), ps, p, x, power, moist, warm, rh
  character(len=512) :: path
#include "fcttre.func.h"

  call get_command_argument(1, path)
  cumf%njkt2 = 12; highest = 27
  perturb = 0.0_jprb; heat = 0.0_jprb; moisture = 0.0_jprb
  do i = 1, nc
    ps = 9.7e4_jprb + 1.0e2_jprb * i
    do k = 1, nl + 1
      x = real(k - 1, jprb) / nl
      ! In most columns the layers near the ground are thin, as in the model.
      if (mod(i, 4) /= 0) x = sin(1.57079632679_jprb * x)
      ph(i,k) = 100.0_jprb + (ps - 100.0_jprb) * x**1.6_jprb
      geoh(i,k) = 7.5e4_jprb * log(ps / ph(i,k))
    end do
    geoh(i,nl+1) = 0.0_jprb
    power = 0.17_jprb + 0.006_jprb * mod(i, 5)
    moist = 0.35_jprb + 0.13_jprb * mod(i, 5)
    warm = 285.0_jprb + 2.5_jprb * mod(i, 8)
    do k = 1, nl
      p = 0.5_jprb * (ph(i,k) + ph(i,k+1))
      geo(i,k) = 7.5e4_jprb * log(ps / p)
      t(i,k) = max(200.0_jprb, warm * (p / 1.0e5_jprb)**power) + 0.3_jprb * rand()
      ! Close to the ground the air is well mixed.
      if (p > 9.0e4_jprb) t(i,k) = warm * 0.9_jprb**power * (p / 9.0e4_jprb)**0.285_jprb + 0.1_jprb * rand()
      rh = min(0.98_jprb, moist + 0.2_jprb * rand() + merge(0.25_jprb, 0.0_jprb, p > 9.0e4_jprb))
      ! In some columns the air near the ground is cold and dry, and the moist air lies above it.
      if (mod(i, 7) == 3) then
        if (p > 9.9e4_jprb - 2.0e3_jprb * (i / 3)) then
          t(i,k) = t(i,k) - 8.0_jprb; rh = 0.3_jprb * rh
        else if (p > 7.0e4_jprb) then
          rh = 0.95_jprb
        end if
      end if
      ! In some a warm layer stops the clouds.
      if (mod(i, 4) == 2 .and. p < 8.2e4_jprb) t(i,k) = t(i,k) + 6.0_jprb
      if (mod(i, 10) == 7 .and. p < 9.3e4_jprb .and. p > 8.0e4_jprb) t(i,k) = t(i,k) + 0.2_jprb * (i - 7)
      ! Two columns are dry and stable below, and only the parcel from the highest level makes a cloud.
      if (mod(i, 20) == 13) then
        rh = merge(0.98_jprb, 0.05_jprb, k < highest .and. k > highest - 6)
        t(i,k) = 295.0_jprb * (max(p, 5.5e4_jprb) / 1.0e5_jprb)**0.1_jprb * (min(p, 5.5e4_jprb) / 5.5e4_jprb)**0.24_jprb
      end if
      qs(i,k) = min(0.5_jprb, foeewmcu(t(i,k)) / p)
      qs(i,k) = qs(i,k) / (1.0_jprb - retv * qs(i,k))
      q(i,k) = qs(i,k) * rh
    end do
    ! Negative is upward. In some columns the ground cools the air, and in some it makes it much warmer.
    heat(i,nl+1) = merge(30.0_jprb, -15.0_jprb - 200.0_jprb * rand(), mod(i, 6) == 0)
    moisture(i,nl+1) = -2.0e-4_jprb * rand()
    if (mod(i, 6) == 0) moisture(i,nl+1) = 1.0e-5_jprb
    stress(i) = 0.3_jprb * rand()
    if (mod(i, 5) == 0) stress(i) = 0.0_jprb
    if (mod(i, 10) == 7) then
      heat(i,nl+1) = -600.0_jprb; moisture(i,nl+1) = -4.0e-4_jprb; stress(i) = 0.0_jprb
    end if
  end do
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
