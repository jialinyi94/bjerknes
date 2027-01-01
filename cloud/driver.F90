! Call some routines of the cloud scheme of OpenIFS on a state of the atmosphere. Written for this project.
! Usage: driver DATA_DIR OUTPUT_DIR [compare]. DATA_DIR holds the files of data.sha256, which belong to
! ecmwf-ifs/dwarf-p-cloudsc: 100 columns with 137 levels in binary64. With "compare" the program writes
! text for Cloud.lean. It always writes the results of CLOUD_SATADJ.
program driver
  use, intrinsic :: iso_fortran_env, only : int64, real64
  use parkind1, only : jpim, jprb
  use yomcst, only : rg, retv, rd, rcpd
  use yoethf, only : r2es, ralvdcp, ralsdcp
  use yoecldp, only : tecldp
  use yoephli, only : tephli
  use yoecumf, only : tecumf
  use yoephy, only : tephy
  use yoecnd, only : tecnd
  use spp_mod, only : tspp_config
  implicit none
#include "cloud_supersatcheck.intfb.h"
  interface
    subroutine qnegat(ydecnd, kidia, kfdia, klon, klev, ptsphy, pqm, pqe, presh, pfcqng, pitend)
      use parkind1, only : jpim, jprb
      use yoecnd, only : tecnd
      type(tecnd), intent(inout) :: ydecnd
      integer(kind=jpim), intent(in) :: klon, klev, kidia, kfdia
      real(kind=jprb), intent(in) :: ptsphy, pqm(klon,klev), presh(klon,0:klev)
      real(kind=jprb), intent(out) :: pqe(klon,klev)
      real(kind=jprb), intent(inout) :: pfcqng(klon,0:klev)
      real(kind=jprb), optional, intent(in) :: pitend(klon,klev)
    end subroutine qnegat
  end interface
  integer(kind=jpim), parameter :: nc = 100, nl = 137
  real(kind=jprb), parameter :: dt = 3600.0_jprb
  type(tecldp) :: cld
  type(tephli) :: phli
  type(tecumf) :: cumf
  type(tephy) :: phy
  type(tecnd) :: cnd
  type(tspp_config) :: spp
  real(kind=real64), dimension(nc,nl) :: l8, i8, dl8, di8
  real(kind=real64) :: clv(nc,nl,5), tclv(nc,nl,5)
  real(kind=jprb), dimension(nc,nl) :: t, q, a, p, tt, qt, at, sw, lw, mu, md, w, tv, qv, qs
  real(kind=jprb), dimension(nc,nl) :: ot, oq, oa, ol, oi, tc, qc, ac, cl, ci
  real(kind=jprb) :: ph(nc,nl+1), flux(nc,0:nl), detrained(nc,nl,4), extra(nc,nl,1), pattern(nc,1)
  integer(kind=jpim) :: ktype(nc), k, c, n, m, u, b
  character(len=512) :: dir, out, arg
  character(len=1) :: tag
  logical :: compare

  call get_command_argument(1, dir)
  call get_command_argument(2, out)
  call get_command_argument(3, arg)
  t = field('PT'); q = field('PQ'); a = field('PA'); p = field('PAP')
  tt = field('TENDENCY_TMP_T'); qt = field('TENDENCY_TMP_Q'); at = field('TENDENCY_TMP_A')
  sw = field('PHRSW'); lw = field('PHRLW'); mu = field('PMFU'); md = field('PMFD'); w = field('PVERVEL')
  dl8 = field('PDYNL'); di8 = field('PDYNI')
  block
    real(kind=real64) :: ph8(nc,nl+1)
    call get('PAPH', ph8, size(ph8))
    ph = real(ph8, jprb)
  end block
  call get('PCLV', clv, size(clv))
  call get('TENDENCY_TMP_CLD', tclv, size(tclv))
  l8 = clv(:,:,1); i8 = clv(:,:,2)
  tv = 0.0_jprb; qv = 0.0_jprb; detrained = 0.0_jprb; extra = 0.0_jprb; pattern = 0.0_jprb; ktype = 0
  cld%rssicefactor = min(dt / cld%rkooptau, 1.0_jprb)
  cld%ncldtop = 2
  do k = nl, 2, -1
    if (p(1,k) > 100.0_jprb) cld%ncldtop = k
  end do

  compare = arg == 'compare'
  if (compare) then
    open(newunit=u, file=trim(out)//'/cloud.out', action='write', status='replace')
    call put('const', 0, 0, retv); call put('const', 1, 0, r2es); call put('const', 2, 0, ralvdcp)
    call put('const', 3, 0, ralsdcp); call put('const', 4, 0, cld%rssicefactor); call put('const', 5, 0, rg)
    call put('const', 6, 0, dt); call put('const', 7, 0, cnd%repqmi)
    call put('const', 8, 0, rd); call put('const', 9, 0, rcpd); call put('const', 10, 0, real(cld%ncldtop, jprb))
    call put2('p', p); call put2('t', t)
    call satur(1, nc, nc, 1, nl, .false., p, t, qs, 2)
    call put2('qs', qs)
    call satur(1, nc, nc, 1, nl, .false., p, t, qs, 1)
    call put2('qscu', qs)
    ! 1: the state after all processes before the cloud scheme. 2: the same much warmer and moister. 3: only moister.
    ! 4: made up, for the limits in the routine.
    do n = 1, 4
      ac = a + dt * at
      tc = t + dt * tt; qc = q + dt * qt
      if (n == 2) then
        tc = tc + 20.0_jprb; qc = 5.0_jprb * qc
      else if (n == 3) then
        qc = 1.5_jprb * qc
      else if (n == 4) then
        call limits
      end if
      write(tag, '(i1)') n
      call put2('tc'//tag, tc); call put2('qc'//tag, qc); call put2('ac'//tag, ac)
      do m = 1, 2
        do k = 1, nl
          call cloud_supersatcheck(cld, 1, nc, nc, nl, m, tc(:,k), qc(:,k), ac(:,k), p(:,k), ph(:,nl+1), ot(:,k), &
            & oq(:,k), oa(:,k), ol(:,k), oi(:,k))
        end do
        write(arg, '(2i1)') n, m
        call put2('dT'//trim(arg), ot); call put2('dQ'//trim(arg), oq); call put2('dA'//trim(arg), oa)
        call put2('dL'//trim(arg), ol); call put2('dI'//trim(arg), oi)
      end do
    end do
    call satur(1, nc, nc, 1, nl, .false., p, t + 20.0_jprb, qs, 2)
    call put2('twarm', t + 20.0_jprb); call put2('qswarm', qs)
    ! 1: humidity becomes negative in every third layer. 2: in three layers of every seven, while the layer below them
    ! stays above the minimum until it gives water to them; in half of the columns in all of the lowest 20 layers.
    call put2('q', q); call put2('dp', ph(:,2:) - ph(:,:nl))
    do n = 1, 2
      do k = 1, nl
        do c = 1, nc
          qt(c,k) = 0.0_jprb
          if (n == 1) then
            if (mod(c + k, 3) == 0) qt(c,k) = -1.5_jprb * q(c,k) / dt
          else if (mod(c + k, 7) < 3 .or. (k > nl - 20 .and. mod(c, 2) == 0)) then
            qt(c,k) = -1.1_jprb * q(c,k) / dt
          else if (mod(c + k, 7) == 3) then
            qt(c,k) = -0.95_jprb * q(c,k) / dt
          end if
        end do
      end do
      flux = 0.0_jprb
      call qnegat(cnd, 1, nc, nc, nl, dt, q, oq, ph, flux, qt)
      write(tag, '(i1)') n
      call put2('e'//tag, qt); call put2('repair'//tag, oq); call put2('flux'//tag, flux(:,1:))
    end do
    qt = field('TENDENCY_TMP_Q')
  end if

  ! 1: the rates of cloud water and ice as they are in the data. 2: only the part from the dynamics, converted from new
  ! values as in GPMKTEND. 3: the same with made-up forcing by turbulence and convection, which the data do not contain,
  ! and five times the vertical velocity. 4: made up, for the limits in the routine.
  open(newunit=b, file=trim(out)//'/satadj.bin', access='stream', form='unformatted', action='write', status='replace')
  do n = 1, 4
    if (n == 1) then
      cl = real(tclv(:,:,1), jprb); ci = real(tclv(:,:,2), jprb)
    else
      cl = (real(max(0.0_real64, l8 + dt * dl8), jprb) - real(l8, jprb)) * (1.0_jprb / dt)
      ci = (real(max(0.0_real64, i8 + dt * di8), jprb) - real(i8, jprb)) * (1.0_jprb / dt)
    end if
    if (n == 3) call forcing
    if (n == 4) call adjustment_limits
    call cloud_satadj(cld, phli, cumf, phy, spp, 1, nc, nc, nl, ktype, dt, p, ph, t, q, a, real(l8, jprb), &
      & real(i8, jprb), tt, qt, at, cl, ci, sw, lw, tv, qv, mu, md, detrained, w, pattern, ot, oq, oa, ol, oi, extra, 1)
    write(b) real(ot, real64), real(oq, real64), real(oa, real64), real(ol, real64), real(oi, real64)
    if (compare) then
      write(tag, '(i1)') n
      call put2('sl'//tag, cl); call put2('si'//tag, ci); call put2('w'//tag, w); call put2('tv'//tag, tv)
      call put2('qv'//tag, qv); call put2('dq'//tag, detrained(:,:,3)); call put2('dt'//tag, detrained(:,:,4))
      call put2('rT'//tag, ot); call put2('rQ'//tag, oq); call put2('rA'//tag, oa); call put2('rL'//tag, ol)
      call put2('rI'//tag, oi); call put2('bt'//tag, t); call put2('bq'//tag, q); call put2('ba'//tag, a)
      call put2('bl'//tag, real(l8, jprb)); call put2('bi'//tag, real(i8, jprb)); call put2('tt'//tag, tt)
      call put2('qt'//tag, qt); call put2('at'//tag, at)
    end if
  end do
  close(b)
  if (compare) then
    call put2('sw', sw); call put2('lw', lw)
    do c = 1, nc
      call put('ps', 0, c, ph(c,nl+1))
    end do
    close(u)
  end if

contains

  ! Turbulence and convection warm or cool and moisten or dry the layers by turns.
  subroutine forcing
    integer(kind=jpim) :: i, j
    w = 5.0_jprb * w
    do j = 1, nl
      do i = 1, nc
        tv(i,j) = merge(1.0_jprb, -1.0_jprb, mod(i + j, 2) == 0) / dt
        qv(i,j) = merge(0.1_jprb, -0.1_jprb, mod(i + j / 2, 3) == 0) * q(i,j) / dt
        detrained(i,j,3) = 0.02_jprb * q(i,j) * (ph(i,j+1) - ph(i,j)) / (rg * dt)
        detrained(i,j,4) = 0.1_jprb * (ph(i,j+1) - ph(i,j)) / (rg * dt)
      end do
    end do
  end subroutine forcing

  ! Four kinds of columns: colder than 160 K; cooled from above to below -38 C; cloudy area that grows beyond 1; cloudy
  ! area that falls below 0. All are near saturation before the step.
  subroutine adjustment_limits
    integer(kind=jpim) :: i, j
    l8 = 1.0e-5_real64; i8 = 2.0e-5_real64; cl = 0.0_jprb; ci = 0.0_jprb; tt = 0.0_jprb; at = 0.0_jprb
    qv = 0.0_jprb; detrained = 0.0_jprb
    do j = 1, nl
      do i = 1, nc
        tv(i,j) = merge(1.0_jprb, -1.0_jprb, mod(i / 4 + j, 2) == 0) / dt
        select case (mod(i, 4))
        case (0)
          t(i,j) = 150.0_jprb; a(i,j) = 0.5_jprb
        case (1)
          t(i,j) = 235.5_jprb; a(i,j) = 0.5_jprb; tt(i,j) = -1.0_jprb / dt
        case (2)
          t(i,j) = 270.0_jprb; a(i,j) = 0.9_jprb; at(i,j) = 0.3_jprb / dt
        case (3)
          t(i,j) = 270.0_jprb; a(i,j) = 0.1_jprb; at(i,j) = -0.3_jprb / dt
        end select
      end do
    end do
    call satur(1, nc, nc, 1, nl, .false., p, t, q, 2)
    q = 0.95_jprb * q; qt = 0.3_jprb * q / dt
  end subroutine adjustment_limits

  ! Six kinds of columns: colder than 160 K; cloudy area below 0; cloudy area above 1; a little colder than -38 C, so that
  ! the condensation warms the air beyond it; pressure so low that the cap of the ratio of the pressures acts; humidity
  ! above saturation by less and by more than ZEPSEC.
  subroutine limits
    integer(kind=jpim) :: i, j
    do j = 1, nl
      do i = 1, nc
        select case (mod(i, 6))
        case (0)
          tc(i,j) = 150.0_jprb; ac(i,j) = 0.3_jprb; qc(i,j) = 1.0e-3_jprb
        case (1)
          tc(i,j) = tc(i,j) + 20.0_jprb; ac(i,j) = -0.1_jprb; qc(i,j) = 5.0_jprb * qc(i,j)
        case (2)
          tc(i,j) = tc(i,j) + 20.0_jprb; ac(i,j) = 1.2_jprb; qc(i,j) = 5.0_jprb * qc(i,j)
        case (3)
          tc(i,j) = 235.0_jprb; ac(i,j) = 0.2_jprb
        case (4)
          tc(i,j) = 265.0_jprb; ac(i,j) = 0.5_jprb
        case (5)
          tc(i,j) = 230.0_jprb; ac(i,j) = 1.0_jprb
        end select
      end do
    end do
    call satur(1, nc, nc, 1, nl, .false., p, tc, qs, 2)
    do j = 1, nl
      do i = 1, nc
        select case (mod(i, 6))
        case (3)
          qc(i,j) = 3.0_jprb * qs(i,j)
        case (4)
          qc(i,j) = 1.2_jprb * qs(i,j)
        case (5)
          qc(i,j) = 0.5_jprb * qs(i,j)
          if (p(i,j) > 5.0e4_jprb) qc(i,j) = qs(i,j) + merge(5.0e-15_jprb, 5.0e-8_jprb, mod(j, 2) == 0)
        end select
      end do
    end do
  end subroutine limits

  subroutine get(name, x, n)
    character(len=*), intent(in) :: name
    integer, intent(in) :: n
    real(kind=real64), intent(out) :: x(n)
    integer :: v
    open(newunit=v, file=trim(dir)//'/input_'//name//'.dat', access='stream', form='unformatted', action='read', &
      & status='old')
    read(v) x
    close(v)
  end subroutine get

  function field(name) result(x)
    character(len=*), intent(in) :: name
    real(kind=real64) :: x(nc,nl)
    call get(name, x, size(x))
  end function field

  subroutine put(name, k, c, x)
    character(len=*), intent(in) :: name
    integer(kind=jpim), intent(in) :: k, c
    real(kind=jprb), intent(in) :: x
    write(u, '(a,2(1x,i0),1x,z16.16)') name, k, c, transfer(real(x, real64), 0_int64)
  end subroutine put

  subroutine put2(name, x)
    character(len=*), intent(in) :: name
    real(kind=jprb), intent(in) :: x(nc,nl)
    integer(kind=jpim) :: k, c
    do c = 1, nc
      do k = 1, nl
        call put(name, k - 1, c, x(c,k))
      end do
    end do
  end subroutine put2
end program driver
