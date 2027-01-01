! Runs the unmodified vertical setup of OpenIFS with its default settings, then gphpre and gpgeo
! on two columns. Usage: driver LAYERS. With 19 or 31 layers the level coefficients are those in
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

contains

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
