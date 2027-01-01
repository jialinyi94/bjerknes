! Runs the unmodified vertical setup of OpenIFS with its default settings, then gphpre and gpgeo
! on two columns, and the operators of the semi-implicit scheme. Usage: driver LAYERS. With 19 or 31 layers the level coefficients are those in
! sudefo_vv1.F90; otherwise they are synthetic.
! Output: one line per number, "name row column value", the value as 16 hexadecimal digits.
program driver
  use, intrinsic :: iso_fortran_env, only : int64
  use parkind1, only : jpim, jprb, jprd
  use yomlun, only : nulout, nulnam
  use yomcver, only : sucver_geom
  use yomvert, only : tvertical_geom, toppres, vp00
  use geometry_mod, only : geometry
  use intdyn_mod, only : suintdyn, yytxyb
  use yomcst, only : rd, rkappa
  use yomdyn, only : tdyn
  implicit none

  integer(kind=jpim), parameter :: ncol = 2
  integer(kind=jpim) :: n, j, k
  character(len=8) :: arg
  real(kind=jprb) :: x
  type(geometry) :: g
  type(tvertical_geom) :: v
  real(kind=jprb), allocatable :: presh(:,:), presf(:,:), xyb(:,:,:), phi(:,:), phif(:,:)
  real(kind=jprb), allocatable :: t(:,:), r(:,:)

  interface
    subroutine gphpre(kproma, kflev, kstart, kprof, ydvab, ydcver, presh, pxyb, presf)
      use parkind1, only : jpim, jprb
      use yomcver, only : tcver
      use yomvert, only : tvab
      use intdyn_mod, only : yytxyb
      integer(kind=jpim), intent(in) :: kproma, kflev, kstart, kprof
      type(tvab), intent(in) :: ydvab
      type(tcver), intent(in) :: ydcver
      real(kind=jprb), intent(inout) :: presh(kproma, 0:kflev)
      real(kind=jprb), optional, intent(out) :: pxyb(kproma, kflev, yytxyb%ndim)
      real(kind=jprb), optional, intent(out) :: presf(kproma, kflev)
    end subroutine gphpre
  end interface

  call get_command_argument(1, arg)
  read (arg, *) n
  open (nulout, status='scratch')
  open (nulnam, status='scratch')
  write (nulnam, '(A)') '&NAMCVER /'
  call sucver_geom(g%yrcver, .false.)
  g%yrcver%nvfe_internals = n + 2 - g%yrcver%nvfe_order   ! as in suvv1.F90
  g%yrdimv%nflevg = n
  g%yrdimv%niolevg = n

  allocate (g%yrvab%valh(0:n), g%yrvab%vah(0:n), g%yrvab%vbh(0:n), g%yrvab%vc(n))
  allocate (g%yrvab%vaf(n), g%yrvab%vbf(n), g%yrvab%vdela(n), g%yrvab%vdelb(n))
  allocate (g%yrveta%vetah(0:n), g%yrveta%vetaf(0:n+1), g%yrveta%vfe_etah(0:n))
  allocate (g%yrveta%vfe_etaf(0:n+1), g%yrveta%vfe_rdetah(n))
  allocate (g%yrvfe%vfe_knot(g%yrcver%nvfe_internals), g%yrvfe%rintbf11(n+1, n+2))
  allocate (g%yrvfe%rderbf00(n, n+2), g%yrvfe%rderbf01(n, n+2))
  allocate (g%yrvfe%rderbf10(n, n+2), g%yrvfe%rderbf11(n, n+2))

  toppres = 0.1_jprb
  if (n == 19 .or. n == 31) then
    call sudefo_vv1(.true., n, g%yrvab%vah, g%yrvab%vbh, vp00)   ! in Pa
  else
    vp00 = 101325.0_jprb
    do k = 0, n
      x = real(k, jprb) / real(n, jprb)
      g%yrvab%vbh(k) = max(0.0_jprb, (x - 0.2_jprb) / 0.8_jprb) ** 2
      g%yrvab%vah(k) = vp00 * (x ** 1.5_jprb - g%yrvab%vbh(k))
    end do
    g%yrvab%vah(n) = 0.0_jprb
    g%yrvab%vbh(n) = 1.0_jprb
  end if
  g%yrvab%valh = g%yrvab%vah / vp00
  call suvert(g)

  ! Column 1 is isothermal, column 2 is close to the standard atmosphere.
  allocate (presh(ncol, 0:n), presf(ncol, n), phi(ncol, 0:n), phif(ncol, n), t(ncol, n), r(ncol, n))
  presh = 0.0_jprb
  phi = 0.0_jprb
  presh(:, n) = 101325.0_jprb
  call suintdyn()
  allocate (xyb(ncol, n, yytxyb%ndim))
  call gphpre(ncol, n, 1_jpim, ncol, g%yrvab, g%yrcver, presh, xyb, presf)
  r = 287.0_jprb
  do k = 1, n
    t(1, k) = 250.0_jprb
    t(2, k) = max(216.65_jprb, 288.15_jprb * (presf(2, k) / 101325.0_jprb) ** 0.19_jprb)
  end do
  v%yrvab = g%yrvab
  v%yrveta = g%yrveta
  v%yrvfe = g%yrvfe
  v%yrcver = g%yrcver
  call gpgeo(ncol, 1_jpim, ncol, n, phi, phif, t, r, xyb(:, :, yytxyb%m_lnpr), &
    & xyb(:, :, yytxyb%m_alph), v)

  call show('a_half', 0, g%yrvab%vah)
  call show('b_half', 0, g%yrvab%vbh)
  call show('eta_half', 0, g%yrveta%vfe_etah)
  call show('dela', 1, g%yrvab%vdela)
  call show('delb', 1, g%yrvab%vdelb)
  call show('a_full', 1, g%yrvab%vaf)
  call show('b_full', 1, g%yrvab%vbf)
  do j = 1, n + 2
    call show('matrix', 1, real(g%yrvfe%rintbf11(:, j), jprb), j - 1)
  end do
  do j = 1, ncol
    call show('pressure', 1, presf(j, :), j)
    call show('temperature', 1, t(j, :), j)
    call show('delta', 1, xyb(j, :, yytxyb%m_lnpr), j)
    call show('geopotential', 1, phif(j, :), j)
  end do
  call columns()
  call integrals()
  call semi_implicit()

contains

  ! The same two routines again with other surface values: input for Operators.lean.
  subroutine columns()
    integer(kind=jpim) :: c
    call show('rdetah', 1, g%yrveta%vfe_rdetah)
    call show('p00', 1, [vp00])
    call show('gas', 1, [287.0_jprb])
    presh = 0.0_jprb
    presh(:, n) = [63000.0_jprb, 104567.8_jprb]
    phi = 0.0_jprb
    phi(:, n) = [31234.5_jprb, -98.7_jprb]
    do k = 1, n
      t(1, k) = 250.0_jprb + 40.0_jprb * sin(2.3_jprb * k)
      t(2, k) = 200.0_jprb + 100.0_jprb * k / n
    end do
    do c = 1, ncol
      call show('col_ps', 1, presh(c, n:n), c)
      call show('col_phis', 1, phi(c, n:n), c)
      call show('col_t', 1, t(c, :), c)
    end do
    call gphpre(ncol, n, 1_jpim, ncol, g%yrvab, g%yrcver, presh, xyb, presf)
    call gpgeo(ncol, 1_jpim, ncol, n, phi, phif, t, r, xyb(:, :, yytxyb%m_lnpr), &
      & xyb(:, :, yytxyb%m_alph), v)
    do c = 1, ncol
      call show('presh', 0, presh(c, :), c)
      call show('delp', 1, xyb(c, :, yytxyb%m_delp), c)
      call show('lnpr', 1, xyb(c, :, yytxyb%m_lnpr), c)
      call show('rtgr', 1, xyb(c, :, yytxyb%m_rtgr), c)
      call show('alph', 1, xyb(c, :, yytxyb%m_alph), c)
      call show('presf', 1, presf(c, :), c)
      call show('phi', 0, phi(c, :), c)
      call show('phif', 1, phif(c, :), c)
    end do
  end subroutine columns

  ! Both integrals of a smooth function and of one that changes sign. The values at the two ends are
  ! not zero: verdisint must ignore them.
  subroutine integrals()
    real(kind=jprb) :: x(ncol, 0:n+1), y(ncol, n+1)
    integer(kind=jpim) :: c
#include "verdisint.intfb.h"
    do k = 0, n + 1
      x(1, k) = 3.0_jprb + cos(0.1_jprb * k)
      x(2, k) = 1000.0_jprb * sin(2.3_jprb * k + 1.0_jprb)
    end do
    do c = 1, ncol
      call show('int_x', 0, x(c, :), c)
    end do
    call verdisint(g%yrvfe, g%yrcver, 'ITOP', '11', ncol, 1_jpim, ncol, n, x, y)
    do c = 1, ncol
      call show('itop', 1, y(c, :), c)
    end do
    call verdisint(g%yrvfe, g%yrcver, 'IBOT', '11', ncol, 1_jpim, ncol, n, x, y)
    do c = 1, ncol
      call show('ibot', 1, y(c, :), c)
    end do
  end subroutine integrals

  ! Reference column and constants as in susi.F90 and sudyn.F90, then the unmodified operators.
  subroutine semi_implicit()
    type(tdyn) :: d
    real(kind=jprb) :: div(n, ncol), dt(n, ncol), dq(ncol), tin(n, ncol), qin(ncol), gam(n, ncol)
    real(kind=jprb) :: ph(1, 0:n), z(1, n, yytxyb%ndim)
    integer(kind=jpim) :: c
    d%sitr = 350.0_jprb
    d%sipr = 100000.0_jprb
    d%sirprg = rd * d%sitr
    d%sirprn = 1.0_jprb / d%sipr
    ph = 0.0_jprb
    ph(1, n) = d%sipr
    call gphpre(1_jpim, n, 1_jpim, 1_jpim, g%yrvab, g%yrcver, ph, z)
    allocate (d%sialph(n), d%silnpr(n), d%sidelp(n), d%sirdel(n), d%sitlaf(n), d%sib(n, n))
    d%sidelp = z(1, :, yytxyb%m_delp)
    d%sirdel = z(1, :, yytxyb%m_rdelp)
    d%silnpr = z(1, :, yytxyb%m_lnpr)
    d%sialph = z(1, :, yytxyb%m_alph)
    d%sitlaf = z(1, :, yytxyb%m_delp) / z(1, :, yytxyb%m_lnpr)
    do k = 1, n
      div(k, 1) = 1.0e-5_jprb * (1.0_jprb + 0.3_jprb * cos(0.2_jprb * k))
      div(k, 2) = 3.0e-4_jprb * sin(2.3_jprb * k)
      tin(k, 1) = 5.0_jprb - 0.1_jprb * k
      tin(k, 2) = 7.0_jprb * cos(1.9_jprb * k)
    end do
    qin = [0.01_jprb, -0.03_jprb]
    call show('si_const', 1, [rd, rkappa, d%sitr, d%sipr])
    call show('si_delp', 1, d%sidelp)
    call show('si_lnpr', 1, d%silnpr)
    call show('si_laf', 1, d%sitlaf)
    call sitnu(g, d, 1_jpim, n, div, dt, dq, ncol)
    call sigam(g, d, 1_jpim, n, gam, tin, qin, ncol, n)
    do c = 1, ncol
      call show('si_div', 1, div(:, c), c)
      call show('si_dt', 1, dt(:, c), c)
      call show('si_dq', 1, dq(c:c), c)
      call show('si_t', 1, tin(:, c), c)
      call show('si_q', 1, qin(c:c), c)
      call show('si_gam', 1, gam(:, c), c)
    end do
    call submat(g, d)
    do c = 1, n
      call show('si_b', 1, d%sib(:, c), c)
    end do
  end subroutine semi_implicit

  subroutine show(name, first, values, column)
    character(len=*), intent(in) :: name
    integer, intent(in) :: first
    real(kind=jprb), intent(in) :: values(:)
    integer(kind=jpim), intent(in), optional :: column
    integer :: i, c
    c = 0
    if (present(column)) c = column
    do i = 1, size(values)
      write (*, '(A,1X,I0,1X,I0,1X,Z16.16)') name, first + i - 1, c, transfer(values(i), 1_int64)
    end do
  end subroutine show

end program driver
