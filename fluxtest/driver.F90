! Call CLOUDSC with its default settings and write everything it returns. Written for this project.
! Usage: driver DATA_DIR OUTPUT_FILE. DATA_DIR holds the input of ecmwf-ifs/dwarf-p-cloudsc: 100 columns, 137 levels.
! With -DNEWER the call is that of the main branch of OpenIFS, without it that of 48r1.1.
program driver
  use, intrinsic :: iso_fortran_env, only : real64
  use parkind1, only : jpim, jprb
  use yomlun, only : nulnam
  use yomcst, only : rtt
  use yoecldp, only : tecldp
  use yoephli, only : tephli
  use yoerad, only : terad
  use yoephy, only : tephy
  use yoecumf, only : tecumf
  use yoevdf, only : tvdf
  use yomsta, only : tsta
  use yomdimv, only : tdimv
  use yomphy2, only : tphy2
  use spp_mod, only : tspp_config
  implicit none
  integer(kind=jpim), parameter :: nc = 100, nl = 137
  real(kind=jprb), parameter :: dt = 3600.0_jprb
  type(tecldp) :: cld
  type(tephli) :: phli
  type(terad) :: rad
  type(tephy) :: phy
  type(tecumf) :: cumf
  type(tvdf) :: vdf
  type(tspp_config) :: spp
  type(tsta) :: sta
  real(kind=jprb), dimension(nc,nl) :: t, q, a, p, tt, tq, ta, ot, oq, oa, lude, cover, fsd, zero, warm
  real(kind=jprb) :: ph(nc,nl+1), clv(nc,nl,5), tclv(nc,nl,5), oclv(nc,nl,5), ludeli(nc,nl,4), snde(nc,nl,2), lsm(nc), &
    & gaw(nc), eis(nc), rainfrac(nc), pattern(nc,1), extra(nc,nl,1), flux(nc,nl+1,14)
  real(kind=real64) :: half8(nc,nl+1), lsm8(nc)
  integer(kind=jpim) :: ktype(nc), kctop(nc), kpbl(nc), n, w, i, k
  integer(kind=1) :: cum(nc)
  character(len=512) :: dir, path

  call get_command_argument(1, dir)
  call get_command_argument(2, path)
  p = field('PAP')
  call from('PAPH'); read(w) half8; close(w); ph = real(half8, jprb)
  call from('PLSM'); read(w) lsm8; close(w); lsm = real(lsm8, jprb)
  call from('KTYPE'); read(w) ktype; close(w)
  call from('LDCUM'); read(w) cum; close(w)

  open(unit=nulnam, status='scratch', action='readwrite')
  write(nulnam, '(a)') '&NAMCLDP /'
  allocate(sta%stpre(nl))
  sta%stpre = p(1,:)
  ! The model sets this in su0phy.F90 first: the lowest pressure at which the scheme is used.
  cld%rcldtopp = 100.0_jprb
  call sucldp(sta, tdimv(nl), tphy2(dt), cld)

  open(newunit=w, file=path, access='stream', form='unformatted', action='write', status='replace')
  close(w)
  ! These are not in the data.
  zero = 0.0_jprb; pattern = 0.0_jprb; kctop = 1; kpbl = 0; gaw = 1.0e-5_jprb
  ! 1: the state and the rates in the data. 2: warmer and moister, with rain, and with more water from convection.
  do n = 1, 2
    extra = 0.0_jprb; eis = 5.0_jprb
    t = field('PT'); q = field('PQ'); a = field('PA')
    tt = field('TENDENCY_CML_T'); tq = field('TENDENCY_CML_Q'); ta = field('TENDENCY_CML_A')
    clv = species('PCLV'); tclv = species('TENDENCY_CML_CLD')
    lude = field('PLUDE')
    snde = 0.0_jprb
    snde(:,:,2) = field('PSNDE')
    if (n == 2) then
      t = t + 10.0_jprb; q = 2.0_jprb * q; clv = 20.0_jprb * clv; lude = 20.0_jprb * lude
      clv(:,:,3) = 0.5_jprb * clv(:,:,4)
      snde(:,:,1) = snde(:,:,2)
      ! Some small and some negative amounts of rain, which the routine removes at the start. Only in the layers where the
      ! scheme works: above them it removes such amounts without returning a tendency of rain.
      do k = cld%ncldtop, nl
        do i = 1, nc
          if (mod(i + k, 5) == 0) clv(i,k,3) = -1.0e-7_jprb
          if (mod(i + k, 5) == 1) clv(i,k,3) = 5.0e-9_jprb
        end do
      end do
    end if
    ! Water from convection is liquid above 0 C and ice below -23 C.
    warm = min(1.0_jprb, max(0.0_jprb, (t - rtt + 23.0_jprb) / 23.0_jprb))
    ludeli = 0.0_jprb
    ludeli(:,:,1) = lude * warm; ludeli(:,:,2) = lude * (1.0_jprb - warm)
    call cloudsc(cld, cumf, phli, rad, phy, vdf, spp, 1, nc, nc, nl, &
#ifdef NEWER
      & .true., &
#endif
      & dt, t, q, tt, tq, ta, tclv, ot, oq, oa, oclv, field('PVFA'), field('PVFL'), field('PVFI'), field('PDYNA'), &
      & field('PDYNL'), field('PDYNI'), zero, zero, field('PHRSW'), field('PHRLW'), field('PVERVEL'), p, ph, &
#ifdef NEWER
      & zero, &
#endif
      & lsm, gaw, cum /= 0, kctop, ktype, kpbl, eis, field('PLU'), lude, ludeli, snde, field('PMFU'), field('PMFD'), &
      & pattern, .true., a, clv, field('PLCRIT_AER'), field('PICRIT_AER'), field('PRE_ICE'), field('PCCN'), &
      & field('PNICE'), cover, fsd, rainfrac, flux(:,:,1), flux(:,:,2), flux(:,:,3), flux(:,:,4), flux(:,:,5), &
      & flux(:,:,6), flux(:,:,7), flux(:,:,8), flux(:,:,9), flux(:,:,10), flux(:,:,11), flux(:,:,12), flux(:,:,13), &
      & flux(:,:,14), extra, 1)
    open(newunit=w, file=path, access='stream', form='unformatted', action='write', status='old', position='append')
    write(w) real(ph, real64), real(clv, real64), real(tclv, real64), real(flux, real64), real(ot, real64), &
      & real(oq, real64), real(oa, real64), real(oclv, real64), real(lude, real64), real(cover, real64), &
      & real(fsd, real64), real(rainfrac, real64), real(extra, real64), real(eis, real64)
    close(w)
  end do

contains

  subroutine from(name)
    character(len=*), intent(in) :: name
    open(newunit=w, file=trim(dir)//'/input_'//name//'.dat', access='stream', form='unformatted', action='read', &
      & status='old')
  end subroutine from

  function field(name) result(x)
    character(len=*), intent(in) :: name
    real(kind=jprb) :: x(nc,nl)
    real(kind=real64) :: x8(nc,nl)
    integer :: v
    open(newunit=v, file=trim(dir)//'/input_'//name//'.dat', access='stream', form='unformatted', action='read', &
      & status='old')
    read(v) x8
    close(v)
    x = real(x8, jprb)
  end function field

  function species(name) result(x)
    character(len=*), intent(in) :: name
    real(kind=jprb) :: x(nc,nl,5)
    real(kind=real64) :: x8(nc,nl,5)
    integer :: v
    open(newunit=v, file=trim(dir)//'/input_'//name//'.dat', access='stream', form='unformatted', action='read', &
      & status='old')
    read(v) x8
    close(v)
    x = real(x8, jprb)
  end function species
end program driver
