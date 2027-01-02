! Made-up columns in which the convection scheme finds clouds. Written for this project.
module moist_air
  use parkind1, only : jpim, jprb
  use yomcst, only : retv, rtt, rlvtt, rlstt
  use yoethf, only : r2es, r3les, r3ies, r4les, r4ies, r5les, r5ies, r5alvcp, r5alscp, ralvdcp, ralsdcp, rtwat, rtice, &
    & rticecu, rtwat_rtice_r, rtwat_rticecu_r
  use columns, only : nc, nl, rand
  implicit none
  ! The highest level where a parcel can start.
  integer(kind=jpim), parameter :: highest = 27
contains

  ! The humidity at saturation, with the mix of liquid and ice of the convection scheme.
  elemental function saturated(t, p) result(s)
    real(kind=jprb), intent(in) :: t, p
    real(kind=jprb) :: s
#include "fcttre.func.h"
    s = min(0.5_jprb, foeewmcu(t) / p)
    s = s / (1.0_jprb - retv * s)
  end function saturated

  ! Pressure, geopotential, temperature and humidity, and the fluxes from the ground. Upward fluxes are negative.
  subroutine make_air(ph, geoh, geo, t, q, qs, heat, moisture, stress)
    real(kind=jprb), dimension(nc,nl+1), intent(out) :: ph, geoh, heat, moisture
    real(kind=jprb), dimension(nc,nl), intent(out) :: geo, t, q, qs
    real(kind=jprb), intent(out) :: stress(nc)
    integer(kind=jpim) :: i, k
    real(kind=jprb) :: ps, p, x, power, moist, warm, rh

    heat = 0.0_jprb; moisture = 0.0_jprb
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
        qs(i,k) = saturated(t(i,k), p)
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
  end subroutine make_air

end module moist_air
