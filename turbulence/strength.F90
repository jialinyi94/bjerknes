! Call VDFEXCU, the strength of turbulent mixing, on 160 made-up columns. Written for this project.
! Usage: strength OUTPUT_FILE. Double precision only.
!
! One of four columns is stable at the ground, one has a dry mixed layer, one stratocumulus and one cumulus. The levels of
! the top and of the cloud, the Richardson numbers and the heating by radiation are random numbers that do not fit together,
! so that a wrong index shows.
program strength
  use parkind1, only : jpim, jprb
  use yomcst, only : rg, rd, rcpd, retv, rlvtt
  use parphy, only : repdu2, rkap
  use yoephy, only : tephy
  use yoegwd, only : tegwd
  use spp_mod, only : tspp_config
  use columns
  implicit none
  integer(kind=jpim) :: run, i, k, first
  character(len=1024) :: path
  type(tephy) :: ephy
  type(tegwd) :: egwd
  type(tspp_config) :: spp
  real(kind=jprb) :: dz, mixed
  real(kind=jprb), dimension(nc,nl) :: um, vm, t, q, geo, lw, sw, cptgz, cfm, cfh, kh, km, ri
  real(kind=jprb), dimension(nc,0:nl) :: ph, geoh
  real(kind=jprb), dimension(nc) :: z0, lat, kmfl, khfl, kqfl, khvfl, zinv, zbase
  real(kind=jprb), dimension(nc,1) :: pattern
  integer(kind=jpim), dimension(nc) :: kinv, kbase, ktop, kind
  call get_command_argument(1, path)
  open(newunit=u, file=trim(path), status='replace', action='write')
  call put('const', 0, 0, rg); call put('const', 1, 0, rd); call put('const', 2, 0, rcpd); call put('const', 3, 0, retv)
  call put('const', 4, 0, rlvtt); call put('const', 5, 0, rkap); call put('const', 6, 0, repdu2)
  call put('const', 7, 0, 150.0_jprb); call put('const', 8, 0, epsilon(1.0_jprb)); call put('const', 9, 0, 0.0001_jprb)
  pattern = 0.0_jprb; zbase = 0.0_jprb; lat = 0.0_jprb
  do run = 0, 3
    first = nc * run
    do i = 1, nc
      kind(i) = mod(i, 4)
      mixed = 2000.0_jprb * rand() ** 2
      ! A stable boundary layer higher than 3000 m, so that the mixing length reaches its limit.
      if (mod(i, 8) == 0) mixed = 2.5_jprb * mixed + 3000.0_jprb
      if (mod(i, 16) == 4) mixed = 1.0e5_jprb
      geoh(i,nl) = 0.0_jprb
      geo(i,nl) = rg * (5.0_jprb + 10.0_jprb * rand())
      t(i,nl) = 260.0_jprb + 40.0_jprb * rand(); q(i,nl) = 0.02_jprb * rand()
      do k = nl, 1, -1
        if (k < nl) then
          dz = 10.0_jprb + 400.0_jprb * rand() * real(nl - k, jprb) / real(nl, jprb)
          geo(i,k) = geo(i,k+1) + rg * dz
          geoh(i,k) = geo(i,k+1) + (0.4_jprb + 0.2_jprb * rand()) * rg * dz
          t(i,k) = t(i,k+1) + merge(-0.95_jprb, -0.6_jprb - 0.5_jprb * rand(), geo(i,k) < rg * mixed) * rg / rcpd * dz
          q(i,k) = q(i,k+1) * (0.9_jprb + 0.15_jprb * rand())
        end if
        um(i,k) = 15.0_jprb * (rand() - 0.5_jprb); vm(i,k) = 15.0_jprb * (rand() - 0.5_jprb)
        ! Strong wind, so that the search for the height of the boundary layer finds nothing.
        if (mod(i, 16) == 4) um(i,k) = um(i,k) + 100.0_jprb
        ! Almost no wind, so that the least value counts in this search.
        if (mod(i, 16) == 12 .and. k > nl - 5) then
          um(i,k) = 0.01_jprb; vm(i,k) = 0.0_jprb
        end if
        ! In some layers the wind is almost the same as below.
        if (k < nl .and. rand() < 0.1_jprb) then
          um(i,k) = um(i,k+1) + 0.01_jprb; vm(i,k) = vm(i,k+1)
        end if
        ri(i,k) = 10.0_jprb ** (4.0_jprb * rand() - 3.0_jprb) * sign(1.0_jprb, rand() - 0.4_jprb)
        if (rand() < 0.05_jprb) ri(i,k) = 0.0_jprb
        ! Far beyond real values, so that the upper limit acts.
        if (mod(i, 10) == 0 .and. ri(i,k) < 0.0_jprb) ri(i,k) = 1000.0_jprb * ri(i,k)
        lw(i,k) = 2.0e-4_jprb * (rand() - 0.8_jprb); sw(i,k) = 2.0e-5_jprb * rand()
        cptgz(i,k) = rcpd * t(i,k) + geo(i,k)
      end do
      geoh(i,0) = geo(i,1) + 500.0_jprb * rg
      do k = 0, nl
        ph(i,k) = 1.0e5_jprb * exp(-geoh(i,k) / (rd * 260.0_jprb))
      end do
      z0(i) = 10.0_jprb ** (4.0_jprb * rand() - 4.0_jprb)
      kmfl(i) = merge(0.0_jprb, 0.5_jprb * rand(), rand() < 0.05_jprb)
      ! Negative fluxes go up.
      kqfl(i) = -1.0e-4_jprb * rand()
      khfl(i) = merge(0.1_jprb, -0.2_jprb, kind(i) == 0) * rand()
      if (kind(i) > 0 .and. mod(i, 3) == 0) khfl(i) = 1.0e-4_jprb * rand()
      ! On both sides of the least flux for the formula with a cloud base.
      if (kind(i) > 1 .and. mod(i, 5) == 0) khfl(i) = -2.5e-4_jprb * rand()
      khvfl(i) = khfl(i) + retv * t(i,nl) * kqfl(i)
      if (kind(i) == 0) khvfl(i) = max(khvfl(i), 0.0_jprb)
      kinv(i) = nl; kbase(i) = 0; ktop(i) = 0
      if (kind(i) > 0) kinv(i) = nl - int(30.0_jprb * rand())
      if (kind(i) > 0) then
        kbase(i) = min(nl - 1, kinv(i) + int(8.0_jprb * rand())); ktop(i) = kbase(i) - int(6.0_jprb * rand())
      end if
      zinv(i) = geoh(i,kinv(i)) / rg
      ! A jump at the top on both sides of the least one, 0.001 K.
      k = kinv(i) - 1
      if (kind(i) > 0 .and. mod(i, 7) == 0) cptgz(i,k-1) = cptgz(i,k) + rcpd * (0.002_jprb * rand() &
        & - 0.5_jprb * retv * (q(i,k-1) - q(i,k)) * (t(i,k) + t(i,k-1)))
    end do
    cfm = 0.0_jprb; cfh = 0.0_jprb
    call write2('um', um, 1); call write2('vm', vm, 1); call write2('t', t, 1); call write2('q', q, 1)
    call write2('geo', geo, 1); call write2('geoh', geoh, 0); call write2('ph', ph, 0); call write2('ri', ri, 1)
    call write2('lw', lw, 1); call write2('sw', sw, 1); call write2('cptgz', cptgz, 1)
    call write1('z0', z0); call write1('kmfl', kmfl); call write1('khfl', khfl); call write1('kqfl', kqfl)
    call write1('khvfl', khvfl); call write1('kinv', real(kinv, jprb)); call write1('kbase', real(kbase, jprb))
    call write1('ktop', real(ktop, jprb)); call write1('kind', real(kind, jprb))
    call vdfexcu(egwd, ephy, spp, 1, nc, nc, nl, kinv, kbase, ktop, 150.0_jprb, z0, lw, sw, um, vm, t, q, ph, geo, geoh, lat, &
      & cptgz, kmfl, khfl, kqfl, khvfl, pattern, cfm, cfh, zinv, kh, km, ri, zbase, kind)
    ! The routine does not set the lowest level.
    kh(:,nl) = 0.0_jprb; km(:,nl) = 0.0_jprb
    call write2('cfm', cfm, 1); call write2('cfh', cfh, 1); call write2('km', km, 1); call write2('kh', kh, 1)
  end do
contains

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

end program strength
