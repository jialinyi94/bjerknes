! Runs gphpre and gpgeo on one case read from standard input.
! Every real number is exchanged as the 16 hexadecimal digits of its
! binary64 representation, so nothing is lost in text conversion.
!
! Input:  layers columns laprxpk(0 or 1)
!         toppres rhydr0 rgas
!         A(0:layers), B(0:layers)
!         for each column: ps, phis, T(1:layers)
! Output: for each column, one line per number: name column level value
program driver
  use, intrinsic :: iso_fortran_env, only : int64, real64
  use, intrinsic :: ieee_arithmetic, only : ieee_is_finite
  use parkind1, only : jpim, jprb
  use yomcver, only : tcver
  use yomvert, only : tvab, tvertical_geom, toppres, vp00, alloc_init_tvab
  use intdyn_mod, only : suintdyn, yytxyb
  implicit none

  integer(kind=jpim) :: nlev, ncol, iapr, jc
  real(kind=jprb) :: rhydr0, rgas
  real(kind=jprb), allocatable :: a(:), b(:), presh(:,:), presf(:,:), xyb(:,:,:)
  real(kind=jprb), allocatable :: phi(:,:), phif(:,:), t(:,:), r(:,:)
  type(tcver) :: cver
  type(tvab) :: vab
  type(tvertical_geom) :: geom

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
    subroutine gpgeo(kproma, kstart, kprof, kflev, phi, phif, pt, pr, plnpr, palph, pvgeom)
      use parkind1, only : jpim, jprb
      use yomvert, only : tvertical_geom
      integer(kind=jpim), intent(in) :: kproma, kstart, kprof, kflev
      real(kind=jprb), intent(inout) :: phi(kproma, 0:kflev)
      real(kind=jprb), intent(out) :: phif(kproma, kflev)
      real(kind=jprb), intent(in) :: pt(kproma, kflev), pr(kproma, kflev)
      real(kind=jprb), intent(in) :: plnpr(kproma, kflev), palph(kproma, kflev)
      type(tvertical_geom), intent(in) :: pvgeom
    end subroutine gpgeo
  end interface

  if (jprb /= real64) error stop "expected double precision"

  read (*, *) nlev, ncol, iapr
  toppres = next()
  rhydr0 = next()
  rgas = next()
  allocate (a(0:nlev), b(0:nlev), presh(ncol, 0:nlev), presf(ncol, nlev))
  allocate (phi(ncol, 0:nlev), phif(ncol, nlev), t(ncol, nlev), r(ncol, nlev))
  call fill(a)
  call fill(b)
  presh = 0.0_jprb
  phi = 0.0_jprb
  do jc = 1, ncol
    presh(jc, nlev) = next()
    phi(jc, nlev) = next()
    call fill(t(jc, :))
  end do
  r = rgas

  ! The finite-difference branch with the logarithmic delta.
  cver%lvertfe = .false.
  cver%ndlnpr = 0
  cver%laprxpk = iapr == 1
  cver%rhydr0 = rhydr0
  geom%yrcver = cver
  vp00 = 101325.0_jprb   ! only scales VALH, which neither routine reads
  call alloc_init_tvab(nlev, a, b, vab)
  call suintdyn()
  allocate (xyb(ncol, nlev, yytxyb%ndim))

  call gphpre(ncol, nlev, 1_jpim, ncol, vab, cver, presh, xyb, presf)
  call gpgeo(ncol, 1_jpim, ncol, nlev, phi, phif, t, r, &
    & xyb(:, :, yytxyb%m_lnpr), xyb(:, :, yytxyb%m_alph), geom)

  do jc = 1, ncol
    call show("presh", 0, presh(jc, :))
    call show("delp", 1, xyb(jc, :, yytxyb%m_delp))
    call show("delta", 1, xyb(jc, :, yytxyb%m_lnpr))
    call show("alpha", 1, xyb(jc, :, yytxyb%m_alph))
    call show("rtgr", 1, xyb(jc, :, yytxyb%m_rtgr))
    call show("presf", 1, presf(jc, :))
    call show("phih", 0, phi(jc, :))
    call show("phif", 1, phif(jc, :))
  end do

contains

  real(kind=jprb) function next()
    integer(int64) :: bits
    read (*, '(Z16)') bits
    next = transfer(bits, 1.0_jprb)
  end function next

  subroutine fill(x)
    real(kind=jprb), intent(out) :: x(:)
    integer :: i
    do i = 1, size(x)
      x(i) = next()
    end do
  end subroutine fill

  subroutine show(name, first, x)
    character(len=*), intent(in) :: name
    integer, intent(in) :: first
    real(kind=jprb), intent(in) :: x(:)
    integer :: i
    if (.not. all(ieee_is_finite(x))) error stop "non-finite output"
    do i = 1, size(x)
      write (*, '(A,1X,I0,1X,I0,1X,Z16.16)') name, jc, first + i - 1, transfer(x(i), 1_int64)
    end do
  end subroutine show

end program driver
