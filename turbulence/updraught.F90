! Call VDFHGHTN, the height of the mixed layer and its updraughts, on 160 made-up columns. Written for this project.
! Usage: updraught OUTPUT_FILE. Double precision only.
!
! VDFHGHTN lets a parcel rise with CUBASEN. The driver does the same before, so that the parcel is in the output. Then it
! gives the updraughts and the strength of mixing from VDFEXCU to VDFDIFH, in 10000 more columns, and looks for negative
! water.
program updraught
  use parkind1, only : jpim, jprb
  use yomcst, only : rg, rd, rcpd, retv, rlvtt, rlstt, rtt
  use parphy, only : repdu2, rkap
  use yoephli, only : tephli
  use yoecldp, only : tecldp
  use yoecumf, only : tecumf
  use yoephy, only : tephy
  use yoevdf, only : tvdf
  use yoegwd, only : tegwd
  use yommcc, only : tmcc
  use yomrip, only : trip
  use spp_mod, only : tspp_config
  use moist_air, only : saturated
  use columns
  implicit none
#include "cubasen.intfb.h"
  integer(kind=jpim), parameter :: nt = 9, batches = 250
  integer(kind=jpim) :: run, i, k, first
  character(len=1024) :: path
  type(tephli) :: phli
  type(tecldp) :: cldp
  type(tecumf) :: cumf
  type(tephy) :: ephy
  type(tvdf) :: vdf
  type(tegwd) :: egwd
  type(tmcc) :: mcc
  type(trip) :: rip
  type(tspp_config) :: spp
  logical :: land(nc), cum(nc), sc(nc)
  integer(kind=jpim), dimension(nc) :: kinv, kbase, ktop, kind, cbot, botsc, ctop, dpl
  integer(kind=jpim), dimension(nc,nl) :: lab
  real(kind=jprb) :: dt, rho
  real(kind=jprb), dimension(nc,nl) :: t, q, um, vm, geo, p, cptgz, slgs, ri, qs, th, qh, qsh, tu, qu, lu, td, qd, uu, vu, ud, &
    & vd, speed
  real(kind=jprb), dimension(nc,0:nl) :: ph, geoh, mf, slu, qtu, wu, wv, heat, moisture
  real(kind=jprb), dimension(nc) :: pblh, kmfl, khfl, kqfl, khvfl, zinv, zbase, eis, cape, wbase
  real(kind=jprb), dimension(nc,1) :: pattern
  call get_command_argument(1, path)
  open(newunit=u, file=trim(path), status='replace', action='write')
  pattern = 0.0_jprb; pblh = 0.0_jprb; land = .true.
  do run = 0, 3
    first = nc * run
    dt = merge(900.0_jprb, 3600.0_jprb, mod(run, 2) == 0)
    call make_columns(.false.)
    if (run == 0) then
      call put('const', 0, 0, rg); call put('const', 1, 0, rd); call put('const', 2, 0, rcpd); call put('const', 3, 0, retv)
      call put('const', 4, 0, rkap); call put('const', 5, 0, repdu2); call put('const', 6, 0, rlvtt)
      call put('const', 7, 0, rlstt); call put('const', 8, 0, rtt)
      call put('const', 9, 0, real(cumf%njkt3, jprb)); call put('const', 10, 0, real(cumf%njkt5, jprb))
      call put('const', 11, 0, real(cumf%njkt6, jprb)); call put('const', 12, 0, vdf%reisthsc)
    end if
    ! In the last run only thin clouds are stratocumulus, so that the thickness decides in some columns.
    if (run == 3) cumf%rdepths = 5.0e3_jprb
    call put('step', 0, run, dt); call put('step', 1, run, cumf%rdepths)
    ! The parcel, as VDFHGHTN computes it.
    qs = q
    call satur(1, nc, nc, cumf%njkt2, nl, phli%lphylin, p, t, qs, 1)
    call cuinin(phli, cumf, 1, nc, nc, nl, t, q, qs, um, vm, geo, ph, lab, th, qh, qsh, geoh, tu, qu, td, qd, uu, vu, ud, vd, lu)
    heat = 0.0_jprb; moisture = 0.0_jprb
    do i = 1, nc
      ! In the order of the program, so that the parcel is the same to the last digit.
      rho = ph(i,nl) / (rd * t(i,nl) * (1.0_jprb + retv * q(i,nl)))
      heat(i,nl) = khfl(i) * rcpd * rho; moisture(i,nl) = kqfl(i) * rho
    end do
    call cubasen(phli, cldp, cumf, spp, 1, nc, nc, nl, nl, .true., th, qh, geoh, ph, moisture, heat, pattern, kmfl, t, q, qs, &
      & geo, tu, qu, lu, speed, wbase, lab, cum, sc, cbot, botsc, ctop, dpl, cape)
    call find_updraughts()
    call write2('t', t, 1); call write2('q', q, 1); call write2('um', um, 1); call write2('vm', vm, 1)
    call write2('geo', geo, 1); call write2('p', p, 1); call write2('cptgz', cptgz, 1); call write2('slgs', slgs, 1)
    call write2('ph', ph, 0); call write2('geoh', geoh, 0)
    call write2('tu', tu, 1); call write2('qu', qu, 1); call write2('lu', lu, 1); call write2('speed', speed, 1)
    call write2('uu', uu, 1); call write2('vu', vu, 1)
    call write1('cbot', real(cbot, jprb)); call write1('ctop', real(ctop, jprb))
    call write1('khfl', khfl); call write1('kqfl', kqfl)
    call write2('mf', mf, 0); call write2('slu', slu, 0); call write2('qtu', qtu, 0); call write2('wu', wu, 0)
    call write2('wv', wv, 0); call write2('ri', ri, 1)
    call write1('khvfl', khvfl); call write1('zinv', zinv); call write1('zbase', zbase); call write1('eis', eis)
    call write1('kinv', real(kinv, jprb)); call write1('kbase', real(kbase, jprb)); call write1('ktop', real(ktop, jprb))
    call write1('kind', real(kind, jprb))
  end do
  cumf%rdepths = 2.0e4_jprb
  call look_for_negative_water()
contains

  ! A well mixed layer, in most columns a jump, and stable air above it. `dry` leaves out columns with moist air.
  subroutine make_columns(dry)
    logical, intent(in) :: dry
    integer(kind=jpim) :: i, k
    real(kind=jprb) :: ps, x, theta, water, top, jump, above, slope, wind, z
    do i = 1, nc
      ps = 9.5e4_jprb + 7.0e3_jprb * rand()
      theta = 275.0_jprb + 35.0_jprb * rand(); top = 200.0_jprb + 2800.0_jprb * rand() ** 2
      jump = 8.0_jprb * rand(); above = 0.02_jprb + 0.9_jprb * rand(); slope = 1.0e-3_jprb + 6.0e-3_jprb * rand()
      ! A strong inversion below air that is almost as moist, for stratocumulus.
      if (.not. dry .and. mod(i, 4) == 2) then
        top = 600.0_jprb + 800.0_jprb * rand(); jump = 8.0_jprb + 10.0_jprb * rand(); above = 0.9_jprb
        ! Or a weak jump and very stable air, so that the parcel overshoots.
        if (mod(i, 8) == 2) then
          jump = 0.1_jprb + 0.6_jprb * rand(); slope = 1.0e-2_jprb; above = 0.95_jprb
        end if
      end if
      ! Nothing stops the parcel, so that it rises higher than the program allows.
      if (.not. dry .and. mod(i, 8) == 4) then
        jump = 0.0_jprb; slope = 0.0_jprb; above = 0.95_jprb
      end if
      wind = 15.0_jprb * rand()
      geoh(i,nl) = 0.0_jprb; ph(i,nl) = ps
      do k = nl, 1, -1
        ! The layers near the ground are thin, as in the model.
        x = sin(1.57079632679_jprb * real(k - 1, jprb) / nl) ** 1.6_jprb
        ph(i,k-1) = merge(100.0_jprb + (ps - 100.0_jprb) * x, 0.0_jprb, k > 1)
        p(i,k) = 0.5_jprb * (ph(i,k) + ph(i,k-1))
        z = 7.5e4_jprb / rg * log(ps / p(i,k))
        t(i,k) = theta + 0.05_jprb * rand() + merge(0.0_jprb, jump + slope * (z - top), z < top)
        t(i,k) = max(200.0_jprb, t(i,k) * (p(i,k) / ps) ** (rd / rcpd))
        geo(i,k) = geoh(i,k) + rd * t(i,k) * log(ph(i,k) / p(i,k))
        geoh(i,k-1) = geoh(i,k) + rd * t(i,k) * log(ph(i,k) / max(ph(i,k-1), 50.0_jprb))
        if (k == nl) water = saturated(t(i,k), p(i,k)) * merge(0.05_jprb + 0.3_jprb * rand(), 0.3_jprb + 0.65_jprb * rand(), &
          & dry .or. mod(i, 4) == 1)
        q(i,k) = water * (1.0_jprb - 0.1_jprb * rand() * min(1.0_jprb, z / top))
        if (z > top) q(i,k) = above * water * exp(-(z - top) / 2500.0_jprb)
        q(i,k) = min(q(i,k), 0.98_jprb * saturated(t(i,k), p(i,k)))
        um(i,k) = wind * min(1.5_jprb, log(1.0_jprb + z) / 6.0_jprb) + rand(); vm(i,k) = 3.0_jprb * rand()
        ! Almost no shear, so that the Richardson number stops the parcel before its speed does.
        if (.not. dry .and. mod(i, 8) == 2) then
          um(i,k) = wind; vm(i,k) = 0.0_jprb
        end if
        cptgz(i,k) = rcpd * t(i,k) + geo(i,k)
        slgs(i,k) = cptgz(i,k) + rcpd * t(i,k) * 5.87_jprb * q(i,k)
      end do
      kmfl(i) = (0.05_jprb + 0.6_jprb * rand()) ** 2
      khfl(i) = -0.3_jprb * rand() ** 2; kqfl(i) = -1.5e-4_jprb * merge(rand(), 0.0_jprb, rand() < 0.7_jprb)
      if (.not. dry .and. mod(i, 8) == 0) khfl(i) = 0.05_jprb * rand()
    end do
    cumf%njkt1 = nl; cumf%njkt2 = nl; cumf%njkt3 = nl; cumf%njkt4 = nl; cumf%njkt5 = nl; cumf%njkt6 = nl
    ! As in sucumf.F90, for the pressure at the ground in the standard atmosphere.
    do k = nl, 2, -1
      x = 101325.0_jprb * 0.5_jprb * (sin(1.57079632679_jprb * real(k - 1, jprb) / nl) ** 1.6_jprb &
        & + sin(1.57079632679_jprb * real(k, jprb) / nl) ** 1.6_jprb)
      if (x > 350.0e2_jprb) cumf%njkt1 = k
      if (x > 60.0e2_jprb) cumf%njkt2 = k
      if (x > 950.0e2_jprb) cumf%njkt3 = k
      if (x > 850.0e2_jprb) cumf%njkt4 = k
      if (x > 500.0e2_jprb) cumf%njkt5 = k
      if (x > 700.0e2_jprb) cumf%njkt6 = k
    end do
    cumf%njkt3 = min(nl - 2, cumf%njkt3)
  end subroutine make_columns

  subroutine find_updraughts()
    call vdfhghtn(phli, cldp, cumf, vdf, spp, 1, nc, nc, nl, dt, land, t, q, slgs, um, vm, cptgz, ph, p, geo, geoh, pblh, kmfl, &
      & khfl, kqfl, pattern, khvfl, mf, slu, qtu, wu, wv, zinv, kinv, kbase, ktop, zbase, ri, eis, kind)
  end subroutine find_updraughts

  ! Only columns without cloud have these updraughts. No process before, and the ground gives water or nothing.
  subroutine look_for_negative_water()
    integer(kind=jpim) :: b, i, k, mixing
    integer(kind=jpim), dimension(nc) :: low
    real(kind=jprb) :: n(0:1), limited, negative(0:1), after(0:1), least(0:1), share, lowest(0:1), still(0:1), enough
    logical :: has
    real(kind=jprb), dimension(nc) :: zero, z0, tskrad
    real(kind=jprb), dimension(nc,nl) :: none, cfm, cfh, kh, km, tdif, qdif, tt, qt
    real(kind=jprb), dimension(nc,nt) :: fr, off, one, flux, tsk, out1, out2, out3, out4, out5, out6, out7, out8
    external :: vdfdifh
    zero = 0.0_jprb; none = 0.0_jprb; off = 0.0_jprb; one = 1.0_jprb; low = 1; tskrad = 280.0_jprb; tsk = 280.0_jprb
    fr = 0.0_jprb; fr(:,8) = 1.0_jprb; n = 0.0_jprb; limited = 0.0_jprb; negative = 0.0_jprb; after = 0.0_jprb
    least = 1.0_jprb; lowest = 0.0_jprb; still = 0.0_jprb; enough = 0.0_jprb
    do b = 1, batches
      dt = 450.0_jprb * 2.0_jprb ** mod(b, 4)
      call make_columns(.true.)
      call find_updraughts()
      do i = 1, nc
        ! As in VDFMAIN.
        if (mf(i,nl-2) < 100.0_jprb * epsilon(1.0_jprb)) mf(i,nl-1) = 0.0_jprb
        rho = ph(i,nl) / (rd * t(i,nl) * (1.0_jprb + retv * q(i,nl)))
        flux(i,:) = -kqfl(i) * rho
        z0(i) = 10.0_jprb ** (3.0_jprb * rand() - 3.0_jprb)
      end do
      cfm = 0.0_jprb; cfh = 0.0_jprb
      call vdfexcu(egwd, ephy, spp, 1, nc, nc, nl, kinv, kbase, ktop, 150.0_jprb, z0, none, none, um, vm, t, q, ph, geo, geoh, &
        & zero, cptgz, kmfl, khfl, kqfl, khvfl, pattern, cfm, cfh, zinv, kh, km, ri, zbase, kind)
      do mixing = 1, 0, -1
        if (mixing == 0) cfh = 0.0_jprb
        ! The stand-in for the surface scheme returns the water `-flux`.
        call vdfdifh(mcc, ephy, rip, 1, nc, nc, nl, 1, nt, low, low, 1.5_jprb * dt, zero, zero, .false., fr, off, zero, zero, &
          & zero, zero, zero, zero, cptgz, q, ph, cfh, off, flux, mf, slu, qtu, tdif, qdif, off, one, off, one, off, off, &
          & one, tsk, off, off, tsk, tskrad, tskrad, tskrad, zero, zero, tskrad, tskrad, zero, zero, out1, none, none, tt, &
          & qt, out2, out3, out4, out5, out6, out7, out8)
        do i = 1, nc
          if (kind(i) /= 1 .or. mf(i,nl-1) == 0.0_jprb) cycle
          n(mixing) = n(mixing) + 1.0_jprb
          share = minval(qdif(i,:) / q(i,:)); least(mixing) = min(least(mixing), share)
          if (share < 0.0_jprb) then
            negative(mixing) = negative(mixing) + 1.0_jprb
            if (minloc(qdif(i,:) / q(i,:), 1) == nl) lowest(mixing) = lowest(mixing) + 1.0_jprb
            if (kqfl(i) == 0.0_jprb) still(mixing) = still(mixing) + 1.0_jprb
          end if
          if (minval(q(i,:) + dt * qt(i,:)) < 0.0_jprb) after(mixing) = after(mixing) + 1.0_jprb
          if (mixing == 0) then
            ! The condition of `nonneg_new` in HeatDiffusion.lean.
            has = .true.
            do k = 2, nl
              share = -kqfl(i) * ph(i,nl) / (rd * t(i,nl) * (1.0_jprb + retv * q(i,nl)))
              if (k < nl) share = mf(i,k) * qtu(i,k)
              has = has .and. (mf(i,k-1) * qtu(i,k-1) - share) * 1.5_jprb * dt * rg / (ph(i,k) - ph(i,k-1)) <= q(i,k)
            end do
            if (has) enough = enough + 1.0_jprb
            cycle
          end if
          do k = 2, nl - 1
            if (mf(i,k-1) >= 0.999_jprb * 3.0_jprb * (p(i,k) - p(i,k-1)) / (rg * dt)) then
              limited = limited + 1.0_jprb
              exit
            end if
          end do
        end do
      end do
    end do
    do i = 0, 1
      call put('water', 0, i, n(i)); call put('water', 1, i, negative(i)); call put('water', 2, i, after(i))
      call put('water', 3, i, least(i)); call put('water', 4, i, lowest(i)); call put('water', 5, i, still(i))
    end do
    call put('water', 6, 1, limited); call put('water', 6, 0, enough)
  end subroutine look_for_negative_water

  subroutine write2(name, a, low)
    character(len=*), intent(in) :: name
    integer(kind=jpim), intent(in) :: low
    real(kind=jprb), intent(in) :: a(nc,low:nl)
    integer(kind=jpim) :: i, k
    do i = 1, nc
      do k = low, nl
        call put(name, k - low, first + i, a(i,k))
      end do
    end do
  end subroutine write2

  subroutine write1(name, a)
    character(len=*), intent(in) :: name
    real(kind=jprb), intent(in) :: a(nc)
    integer(kind=jpim) :: i
    do i = 1, nc
      call put(name, 0, first + i, a(i))
    end do
  end subroutine write1

end program updraught
