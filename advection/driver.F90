! Runs the unmodified interpolation routines of the semi-Lagrangian scheme with their default settings, on a small
! reduced grid and random departure points. Usage: driver LEVELS. With 19 or 31 levels the level coefficients are those
! in sudefo_vv1.F90; otherwise they are synthetic.
! Output: one line per number, "name row column value", the value as 16 hexadecimal digits.
program driver
  use, intrinsic :: iso_fortran_env, only : int64
  use parkind1, only : jpim, jprb
  use yomlun, only : nulout
  use geometry_mod, only : geometry
  use yomdyn, only : tdyn
  use yomdyna, only : tdyna
  use yomhslmer, only : thslmer
  use yomvsleta, only : tvsleta
  use yomvsplip, only : tvsplip
  use eint_mod, only : sl_struct
  implicit none

  interface
    subroutine laitri(kslb1, kproma, kst, kprof, kflev, kfldn, kfldx, kqm, pdlat, pcla, pdlo, pclo, kl0, pvintw, &
      & pxsl, pxf, prdetar, ldqm3dcons)
      use parkind1, only : jpim, jprb
      integer(kind=jpim), intent(in) :: kslb1, kproma, kst, kprof, kflev, kfldn, kfldx, kqm, kl0(kproma, kflev, 0:3)
      real(kind=jprb), intent(in) :: pdlat(kproma, kflev), pcla(kproma, kflev, 3), pdlo(kproma, kflev, 0:3)
      real(kind=jprb), intent(in) :: pclo(kproma, kflev, 3, 2), pvintw(kproma, kflev, 3)
      real(kind=jprb), intent(in) :: pxsl(kslb1*(kfldx - kfldn + 1))
      real(kind=jprb), intent(out) :: pxf(kproma, kflev)
      real(kind=jprb), optional, intent(in) :: prdetar(kflev)
      logical, optional, intent(in) :: ldqm3dcons
    end subroutine laitri
    subroutine laitri_weno(yddyn, kslb1, kproma, kst, kprof, kflev, kfldn, kfldx, kqm, pdlat, pcla, pdlo, pclo, kl0, &
      & knoweno, pcw, pvintw, pxsl, pxf, palpha, prdetar, ldqm3dcons)
      use parkind1, only : jpim, jprb
      use yomdyn, only : tdyn
      type(tdyn), intent(in) :: yddyn
      integer(kind=jpim), intent(in) :: kslb1, kproma, kst, kprof, kflev, kfldn, kfldx, kqm, kl0(kproma, kflev, 0:3)
      integer(kind=jpim), intent(in) :: knoweno(kproma, kflev)
      real(kind=jprb), intent(in) :: pdlat(kproma, kflev), pcla(kproma, kflev, 3), pdlo(kproma, kflev, 0:3)
      real(kind=jprb), intent(in) :: pclo(kproma, kflev, 3, 2), pcw(kproma, kflev, 3), pvintw(kproma, kflev, 9)
      real(kind=jprb), intent(in) :: pxsl(kslb1*(kfldx - kfldn + 1))
      real(kind=jprb), intent(out) :: pxf(kproma, kflev)
      real(kind=jprb), optional, intent(in) :: palpha, prdetar(kflev)
      logical, optional, intent(in) :: ldqm3dcons
    end subroutine laitri_weno
    subroutine laminmaxint(kproma, kpromb, kst, kprof, kflev, kfldn, kfldx, kl0, pxsl, pminvfld, pmaxvfld)
      use parkind1, only : jpim, jprb
      integer(kind=jpim), intent(in) :: kproma, kpromb, kst, kprof, kflev, kfldn, kfldx, kl0(kpromb, kflev, 0:3)
      real(kind=jprb), intent(in) :: pxsl(kproma*(kfldx - kfldn + 1))
      real(kind=jprb), intent(out) :: pminvfld(kpromb, kflev)
      real(kind=jprb), optional, intent(out) :: pmaxvfld(kpromb, kflev)
    end subroutine laminmaxint
  end interface

  integer(kind=jpim), parameter :: rows = 8, first = -2, last = rows + 3   ! three more rows beyond each pole
  integer(kind=jpim), parameter :: np = 12                                 ! departure points per level
  integer(kind=jpim) :: n, i, j, k, m, from, half, nb, nlon(first:last), start(first:last)
  character(len=8) :: arg
  real(kind=jprb) :: pi, p00, r4jp, lat(first:last), density(first:last), unused_sld(first:last, 3)
  real(kind=jprb) :: unused_sldw(3, 3, first:last)
  real(kind=jprb), allocatable :: a(:), lon_d(:, :), lat_d(:, :), lev_d(:, :), t(:, :), q(:, :), zero(:, :)
  real(kind=jprb), allocatable :: dlat(:, :), dlamad(:, :), cla(:, :, :, :), clasld(:, :, :, :), claslt(:, :, :)
  real(kind=jprb), allocatable :: clamad(:, :, :, :), dlo(:, :, :), dlomad(:, :, :), clo(:, :, :, :, :)
  real(kind=jprb), allocatable :: closld(:, :, :, :, :), closlt(:, :, :, :), clomad(:, :, :, :, :), cw(:, :, :)
  real(kind=jprb), allocatable :: dver(:, :), dvermad(:, :), vintw(:, :, :), vintwsld(:, :, :), vintwslt(:, :, :)
  real(kind=jprb), allocatable :: vintwslvf(:, :, :), vintwmad(:, :, :), vintws(:, :, :), vderw(:, :, :, :)
  real(kind=jprb), allocatable :: hvw(:, :, :), x(:, :), y(:, :)
  integer(kind=jpim), allocatable :: l0(:, :, :), lh0(:, :, :), lev(:, :), noweno(:, :)
  integer(int64) :: seed = 20270101
  type(geometry) :: g
  type(tdyna) :: dyna
  type(tdyn) :: dyn
  type(thslmer) :: hslmer
  type(tvsleta) :: vsleta
  type(tvsplip) :: vsplip
  type(sl_struct) :: sl

  call get_command_argument(1, arg)
  read (arg, *) n
  open (nulout, status='scratch')
  pi = 2.0_jprb * asin(1.0_jprb)

  ! Defaults of sudyna.F90 and sudyn.F90 with LECMWF = .TRUE.
  dyna%lslhd = .false.; dyna%lslhdquad = .false.; dyna%lslhd_old = .false.
  dyna%slhdkmin = 0.0_jprb; dyna%slhdkmax = 6.0_jprb; dyna%slhdkref = 0.0_jprb
  dyna%slhdepsh = 0.0_jprb; dyna%slhdepsv = 0.0_jprb
  dyna%lcomad = .false.; dyna%lcomadh = .false.; dyna%lcomadv = .false.
  dyna%lhoislt = .false.; dyna%hoisltv = 0.0_jprb; dyna%hoislth = 0.0_jprb
  dyna%lsltvweno = .false.; dyna%lrhsvweno = .true.
  dyna%lslvf = .true.; dyna%slvfeps = 0.005_jprb; dyna%p_slvf_bot = 0.0_jprb
  dyna%slvfmin = 0.1_jprb; dyna%slvftr = 0.0001_jprb; dyna%p_slvf_tr = 300.0_jprb
  dyn%ralpha = 2.0_jprb; dyn%ralpha_top = 2.0_jprb; dyn%neder = 5; dyn%lwenobc = .false.
  dyn%nlev_zalpha = merge(16, 8, n < 60)   ! for fewer than 91 levels

  ! Levels. The standard pressure is replaced by the pressure for a surface pressure of 1013.25 hPa.
  allocate (a(0:n), g%yrvab%vbh(0:n), g%yrveta%vetah(0:n), g%yrveta%vetaf(0:n + 1), g%yrsta%stpreh(0:n), g%yrsta%stpre(n))
  if (n == 19 .or. n == 31) then
    call sudefo_vv1(.true., n, a, g%yrvab%vbh, p00)
  else
    p00 = 101325.0_jprb
    do k = 0, n
      g%yrvab%vbh(k) = max(0.0_jprb, (real(k, jprb) / n - 0.2_jprb) / 0.8_jprb) ** 2
      a(k) = p00 * ((real(k, jprb) / n) ** 1.5_jprb - g%yrvab%vbh(k))
    end do
    a(n) = 0.0_jprb
  end if
  g%yrdimv%nflevg = n
  g%yrveta%vetah = a / p00 + g%yrvab%vbh
  g%yrveta%vetaf(0) = g%yrveta%vetah(0)
  g%yrveta%vetaf(1:n) = 0.5_jprb * (g%yrveta%vetah(0:n - 1) + g%yrveta%vetah(1:n))
  g%yrveta%vetaf(n + 1) = g%yrveta%vetah(n)
  g%yrsta%stpreh = a + g%yrvab%vbh * 101325.0_jprb
  g%yrsta%stpre = 0.5_jprb * (g%yrsta%stpreh(0:n - 1) + g%yrsta%stpreh(1:n))

  ! Rows from north to south with different numbers of points, and rows beyond the poles.
  do j = 1, rows
    nlon(j) = 20 + 4 * (min(j, rows + 1 - j) - 1)
    lat(j) = pi / 2 - (j - 0.25_jprb) * pi / (rows + 0.5_jprb)
  end do
  do j = 1, 3
    nlon(1 - j) = nlon(j)
    lat(1 - j) = pi - lat(j)
    nlon(rows + j) = nlon(rows + 1 - j)
    lat(rows + j) = -pi - lat(rows + 1 - j)
  end do
  density = nlon / (2.0_jprb * pi)
  r4jp = (4.0_jprb * rows + 2) / (4.0_jprb * pi)   ! as in sugem1b.F90
  g%yrdim%ndglg = rows
  allocate (g%yrcsgleg%rlatig(first:last))
  g%yrcsgleg%rlatig = lat

  ! Each row holds its points from -1 to nlon + 2, where 0 is the one at longitude zero.
  nb = 0
  do j = first, last
    start(j) = nb
    nb = nb + nlon(j) + 4
  end do
  sl%ndgsah = first
  sl%ndgenh = last
  sl%naslb1 = nb
  sl%nfrstloff = 0
  allocate (sl%nslext(-3:maxval(nlon) + 3, first:last), sl%mask_sl2(nb))
  do i = -3, maxval(nlon) + 3
    sl%nslext(i, :) = i + 1
  end do

  ! Two fields on the levels 0 to n + 1: temperature, and a mixing ratio with many zeros.
  allocate (t(nb, 0:n + 1), q(nb, 0:n + 1))
  do k = 0, n + 1
    do j = 1, rows
      do i = 0, nlon(j) - 1
        t(start(j) + i + 2, k) = 200.0_jprb + 100.0_jprb * random()
        q(start(j) + i + 2, k) = max(0.0_jprb, 0.04_jprb * random() - 0.02_jprb)
      end do
    end do
    do j = first, last
      from = j
      half = 0
      if (j < 1) from = 1 - j
      if (j > rows) from = 2 * rows + 1 - j
      if (from /= j) half = nlon(j) / 2
      do i = -1, nlon(j) + 2
        m = start(from) + modulo(i + half, nlon(j)) + 2
        if (from == j .and. i >= 0 .and. i < nlon(j)) cycle
        t(start(j) + i + 2, k) = t(m, k)
        q(start(j) + i + 2, k) = q(m, k)
      end do
    end do
  end do

  allocate (lon_d(np, n), lat_d(np, n), lev_d(np, n), zero(np, n))
  zero = 0.0_jprb
  do k = 1, n
    do i = 1, np
      lon_d(i, k) = 2.0_jprb * pi * random()
      lat_d(i, k) = asin(2.0_jprb * random() - 1.0_jprb)
      lev_d(i, k) = g%yrveta%vetah(k - 1) + (g%yrveta%vetah(k) - g%yrveta%vetah(k - 1)) * random()
    end do
  end do

  call suhslmer(g, first, last, .false., dyna%slhdepsh, hslmer)
  call suvsleta(g, dyna, vsleta, .false.)
  unused_sld = 0.0_jprb
  unused_sldw = 0.0_jprb

  allocate (dlat(np, n), dlamad(np, n), cla(np, n, 3, 1), clasld(np, n, 3, 1), claslt(np, n, 3), clamad(np, n, 3, 1))
  allocate (dlo(np, n, 0:3), dlomad(np, n, 0:3), clo(np, n, 3, 2, 1), closld(np, n, 3, 2, 1), closlt(np, n, 3, 2))
  allocate (clomad(np, n, 3, 2, 1), cw(np, n, 3), dver(np, n), dvermad(np, n), vintw(np, n, 9), vintwsld(np, n, 3))
  allocate (vintwslt(np, n, 3), vintwslvf(np, n, 9), vintwmad(np, n, 3), vintws(np, n, 4), vderw(np, n, 0, 0))
  allocate (hvw(np, n, 0), x(np, n), y(np, n), l0(np, n, 0:3), lh0(np, n, 0:3), lev(np, n), noweno(np, n))
  cw = 0.0_jprb
  l0 = 0

  ! Case 106 of larcina.F90, one set of weights, no variation of it. KHOR is 0, so that LH0 points to the arrival level
  ! of a field with many levels. LDSLHDHEAT has no effect without LSLHD.
  call search(106_jpim)

  call show('lat', 0, lat)
  call show('density', 0, density)
  call show('start', 0, real(start, jprb))
  call show('eta', 0, g%yrveta%vetaf)
  call show('half', 0, g%yrveta%vetah)
  call show('table', 0, real(vsleta%nvautf, jprb))
  call show('b_half', 0, g%yrvab%vbh)
  call show('standard', 1, g%yrsta%stpre)
  call show('sizes', 0, real([n, np, dyn%nlev_zalpha, nb, vsleta%nrlevx], jprb))
  do k = 0, n + 1
    call show('t', 1, t(:, k), k)
    call show('q', 1, q(:, k), k)
  end do
  call points('lon', lon_d)
  call points('latitude', lat_d)
  call points('level', lev_d)
  call points('klev', real(lev, jprb))
  call points('noweno', real(noweno, jprb))
  call points('dlat', dlat)
  call points('dver', dver)
  do j = 0, 3
    call points('l0', real(l0(:, :, j), jprb), j)
    call points('lh0', real(lh0(:, :, j), jprb), j)
    call points('dlo', dlo(:, :, j), j)
  end do
  do j = 1, 3
    call points('cla', cla(:, :, j, 1), j - 1)
    call points('clo1', clo(:, :, j, 1, 1), j - 1)
    call points('clo2', clo(:, :, j, 2, 1), j - 1)
    call points('cw', cw(:, :, j), j - 1)
  end do
  do j = 1, 9
    call points('vintw', vintw(:, :, j), j - 1)
    call points('vintwslvf', vintwslvf(:, :, j), j - 1)
  end do

  call laitli(nb, np, 1_jpim, np, n, 0_jpim, n + 1, dlat, dlo(:, :, 1:2), l0(:, :, 1:2), dver, t, x)
  call points('laitli', x)
  do j = 0, 2
    call laitri(nb, np, 1_jpim, np, n, 0_jpim, n + 1, j, dlat, cla, dlo, clo, l0, vintw, pack(t, .true.), x)
    call points('laitri', x, j)
  end do
  do j = 0, 1
    call laiddi(nb, np, 1_jpim, np, n, 0_jpim, n + 1, j, cla, dlo, clo, lh0, t, x)
    call points('laiddi', x, j)
  end do
  call laitriqm3d(g%yrveta, .false., nb, np, 1_jpim, np, n, 0_jpim, n + 1, 2_jpim, dlat, cla, dlo, clo, l0, vintw, &
    & dver, q, x)
  call points('laitriqm3d', x)
  call laminmaxint(nb, np, 1_jpim, np, n, 0_jpim, n + 1, l0, pack(q, .true.), x, y)
  call points('innermin', x)
  call points('innermax', y)
  ! Temperature, then water vapour.
  call laitri_weno(dyn, nb, np, 1_jpim, np, n, 0_jpim, n + 1, 1_jpim, dlat, cla, dlo, clo, l0, noweno, cw, vintwslvf, &
    & pack(t, .true.), x, palpha=0.0_jprb)
  call points('weno_t', x)
  call laitri_weno(dyn, nb, np, 1_jpim, np, n, 0_jpim, n + 1, 2_jpim, dlat, cla, dlo, clo, l0, noweno, cw, vintw, &
    & pack(q, .true.), x, palpha=0.0_jprb)
  call points('weno_q', x)

  ! Case 101, which larcina.F90 uses for the wind of the trajectory, has its own copy of the search.
  lev = -1
  l0 = -1
  dlat = -1.0_jprb
  dlo = -1.0_jprb
  dver = -1.0_jprb
  call search(101_jpim)
  call points('klev_101', real(lev, jprb))
  call points('dlat_101', dlat)
  call points('dver_101', dver)
  do j = 0, 3
    call points('l0_101', real(l0(:, :, j), jprb), j)
    call points('dlo_101', dlo(:, :, j), j)
  end do

contains

  ! LASCAW for all departure points.
  subroutine search(branch)
    integer(kind=jpim), intent(in) :: branch
    call lascaw(vsplip, sl, .false., dyna, np, 1_jpim, 1_jpim, np, n, 0_jpim, start, branch, 0_jpim, 3_jpim, 0_jpim, &
      & .false., .false., .false., .false., .false., .false., .false., .false., 0_jpim, r4jp, pi / 2, density, lat, &
      & hslmer%ripi, unused_sld, unused_sldw, unused_sldw, lon_d, lat_d, lev_d, g%yrveta%vetaf, vsleta%nvautf, &
      & vsleta%vcuico, vsleta%vsld, vsleta%vsldw, vsleta%vslvf, vsleta%gamma_weno, vsleta%nrlevx, vsleta%vrlevx, &
      & zero, zero, zero, zero, zero, zero, zero, dlat, dlamad, cla, clasld, claslt, clamad, dlo, dlomad, clo, closld, &
      & closlt, clomad, l0, lh0, lev, noweno, cw, dver, dvermad, vintw, vintwsld, vintwslt, vintwslvf, vintwmad, vintws, &
      & vderw, hvw)
  end subroutine search

  ! Lehmer's generator with modulus 2^31 - 1: numbers between 0 and 1.
  real(kind=jprb) function random()
    seed = modulo(seed * 48271_int64, 2147483647_int64)
    random = real(seed, jprb) / 2147483647.0_jprb
  end function random

  subroutine points(name, values, column)
    character(len=*), intent(in) :: name
    real(kind=jprb), intent(in) :: values(:, :)
    integer(kind=jpim), intent(in), optional :: column
    call show(name, 0_jpim, pack(values, .true.), column)
  end subroutine points

  subroutine show(name, row, values, column)
    character(len=*), intent(in) :: name
    integer(kind=jpim), intent(in) :: row
    real(kind=jprb), intent(in) :: values(:)
    integer(kind=jpim), intent(in), optional :: column
    integer(kind=jpim) :: c, s
    c = 0
    if (present(column)) c = column
    do s = 1, size(values)
      write (*, '(A,1X,I0,1X,I0,1X,Z16.16)') name, row + s - 1, c, transfer(values(s), 0_int64)
    end do
  end subroutine show
end program driver
