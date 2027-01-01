! Runs the unmodified routines of the semi-implicit solver with implicit Coriolis terms:
! spcimpfinit, spcimpfsolve (which calls simplico) and spcimpfpost.
! Usage: driver TRUNCATION TIME_STEP. Three vertical modes; all zonal wavenumbers.
! Each routine gets its own input, so that they can be tested one by one.
! Output: one line per number, "name row column value", the value as 16 hexadecimal digits. The row
! is the total wavenumber, the column 100 * zonal wavenumber + 10 * mode + part (0 real, 1 imaginary).
program driver
  use, intrinsic :: iso_fortran_env, only : int64
  use parkind1, only : jpim, jprb
  use geometry_mod, only : geometry
  use yomdyn, only : tdyn
  use yomrip, only : trip
  use yomcst, only : ra, romega
  implicit none

  interface
    subroutine spcimpfinit(ydgeometry, yddyn, ydrip, km, ksta, kend, pspvor, pspaux)
      use parkind1, only : jpim, jprb
      use geometry_mod, only : geometry
      use yomdyn, only : tdyn
      use yomrip, only : trip
      type(geometry), intent(in) :: ydgeometry
      type(tdyn), intent(in) :: yddyn
      type(trip), intent(in) :: ydrip
      integer(kind=jpim), intent(in) :: km, ksta, kend
      real(kind=jprb), intent(inout) :: pspvor(:,:), pspaux(:,:)
    end subroutine spcimpfinit
    subroutine spcimpfsolve(ydgeometry, yddyn, ldnhdyn, ldnhx, ydrip, ldonem, psdivp, pspdivp)
      use parkind1, only : jprb
      use geometry_mod, only : geometry
      use yomdyn, only : tdyn
      use yomrip, only : trip
      type(geometry), intent(in) :: ydgeometry
      type(tdyn), intent(in) :: yddyn
      logical, intent(in) :: ldnhdyn, ldnhx, ldonem
      type(trip), intent(in) :: ydrip
      real(kind=jprb), intent(in) :: psdivp(:,:)
      real(kind=jprb), intent(out) :: pspdivp(:,:)
    end subroutine spcimpfsolve
    subroutine spcimpfpost(ydgeometry, yddyn, ydrip, km, ksta, kend, pspdiv, pspvor)
      use parkind1, only : jpim, jprb
      use geometry_mod, only : geometry
      use yomdyn, only : tdyn
      use yomrip, only : trip
      type(geometry), intent(in) :: ydgeometry
      type(tdyn), intent(in) :: yddyn
      type(trip), intent(in) :: ydrip
      integer(kind=jpim), intent(in) :: km, ksta, kend
      real(kind=jprb), intent(in) :: pspdiv(:,:)
      real(kind=jprb), intent(inout) :: pspvor(:,:)
    end subroutine spcimpfpost
  end interface

  integer(kind=jpim), parameter :: modes = 3
  integer(kind=jpim) :: nsmax, m, n, first, last
  character(len=16) :: arg
  type(geometry) :: g
  type(tdyn) :: d
  type(trip) :: r
  real(kind=jprb), allocatable :: x(:,:), y(:,:)

  call get_command_argument(1, arg)
  read (arg, *) nsmax
  call get_command_argument(2, arg)
  read (arg, *) r%tdt

  g%yrdim%nsmax = nsmax
  g%yrdim%nump = nsmax + 1
  g%yrdim%nspec2 = (nsmax + 1) * (nsmax + 2)
  g%yrdimv%nflevl = modes
  g%yrdimv%nflsur = modes
  allocate (g%yrlap%myms(nsmax + 1), g%yrlap%nasm0(0:nsmax), g%yrlap%rlapdi(0:nsmax))
  allocate (g%yrmp%mylevs(modes), d%sivp(modes))
  first = 1
  do m = 0, nsmax
    g%yrlap%myms(m + 1) = m
    g%yrlap%nasm0(m) = first
    first = first + 2 * (nsmax + 1 - m)
    g%yrlap%rlapdi(m) = -real(m * (m + 1), jprb) / (ra * ra)   ! as in sulap.F90
  end do
  g%yrmp%mylevs = [1, 2, 3]
  d%rbt = 1.0_jprb
  d%rbts2 = 0.5_jprb
  d%sivp = [1.1e5_jprb, 2.3e3_jprb, 0.0_jprb]   ! in m2/s2; the largest is close to R * 350 K

  call show('truncation', 0, 0, real(nsmax, jprb))
  call show('tdt', 0, 0, r%tdt)
  call show('rbt', 0, 0, d%rbt)
  call show('romega', 0, 0, romega)
  do n = 0, nsmax
    call show('rlapdi', n, 0, g%yrlap%rlapdi(n))
  end do
  do n = 1, modes
    call show('sivp', n, 0, d%sivp(n))
  end do

  allocate (x(modes, g%yrdim%nspec2), y(modes, g%yrdim%nspec2))

  call fill(x, 0.7_jprb)
  call show_all('init_in', x)
  do m = 0, nsmax
    call range_of(m)
    call spcimpfinit(g, d, r, m, first, last, x, y)
  end do
  call show_all('init_vor', x)
  call show_all('init_aux', y)

  call fill(x, 1.9_jprb)
  call show_all('solve_in', x)
  call spcimpfsolve(g, d, .false., .false., r, .false., x, y)
  call show_all('solve_div', y)

  call fill(x, 2.3_jprb)
  call fill(y, 3.1_jprb)
  call show_all('post_in', x)
  call show_all('post_div', y)
  do m = 0, nsmax
    call range_of(m)
    call spcimpfpost(g, d, r, m, first, last, y, x)
  end do
  call show_all('post_vor', x)

contains

  subroutine range_of(m)
    integer(kind=jpim), intent(in) :: m
    first = g%yrlap%nasm0(m)
    last = first + 2 * (nsmax + 1 - m) - 1
  end subroutine range_of

  ! Values of both signs. As for a real field, the imaginary parts are zero for m = 0, and so is the
  ! global mean.
  subroutine fill(a, phase)
    real(kind=jprb), intent(out) :: a(:,:)
    real(kind=jprb), intent(in) :: phase
    integer(kind=jpim) :: i, k
    do i = 1, size(a, 2)
      do k = 1, size(a, 1)
        a(k, i) = 1.0e-5_jprb * sin(phase + 2.3_jprb * i + 0.9_jprb * k)
      end do
    end do
    a(:, 2:2 * (nsmax + 1):2) = 0.0_jprb
    a(:, 1) = 0.0_jprb
  end subroutine fill

  subroutine show_all(name, a)
    character(len=*), intent(in) :: name
    real(kind=jprb), intent(in) :: a(:,:)
    integer(kind=jpim) :: m, n, k, i
    do m = 0, nsmax
      do n = m, nsmax
        i = g%yrlap%nasm0(m) + 2 * (n - m)
        do k = 1, modes
          call show(name, n, 100 * m + 10 * k, a(k, i))
          call show(name, n, 100 * m + 10 * k + 1, a(k, i + 1))
        end do
      end do
    end do
  end subroutine show_all

  subroutine show(name, row, column, value)
    character(len=*), intent(in) :: name
    integer(kind=jpim), intent(in) :: row, column
    real(kind=jprb), intent(in) :: value
    write (*, '(A,1X,I0,1X,I0,1X,Z16.16)') name, row, column, transfer(value, 1_int64)
  end subroutine show

end program driver
