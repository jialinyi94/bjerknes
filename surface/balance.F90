! Call SURFSEB_CTL, the energy balance of the surface, on 160 made-up cells with nine tiles. Written for this project.
! Usage: balance OUTPUT_FILE. Double precision only.
!
! Tiles 1 and 9 are open water and lakes, where the conductivity of 1e10 keeps the skin at the temperature below it. In
! half of the cells the lake is frozen. Some tiles cover nothing.
program balance
  use parkind1, only : jpim, jprb
  use yomcst, only : rcpd, rlvtt, rlstt, rtt, rpi, rkbol
  use yos_cst, only : tcst
  use yos_exc, only : texc
  use yos_veg, only : tveg
  use yos_flake, only : tflake
  use yos_soil, only : tsoil
  use yos_urb, only : turb
  use yos_thf, only : rvtmp2
  use surfseb_ctl_mod, only : surfseb_ctl
  use columns, only : rand, put, u, nc
  implicit none
  integer(kind=jpim), parameter :: nt = 9
  integer(kind=jpim) :: run, i, j
  character(len=1024) :: path
  type(tcst) :: cst
  type(texc) :: exc
  type(tveg) :: veg
  type(tflake) :: flake
  type(tsoil) :: soil
  type(turb) :: urb
  integer(kind=jpim), dimension(nc) :: low, high
  real(kind=jprb) :: warm
  real(kind=jprb), dimension(nc,nt) :: ssk, tsk, qsk, dqs, chu, cqu, al, as, ssr, fr, tsrf, lamsk, js, jq, sskn, tskn, ssh, slh, &
    & str, g0
  real(kind=jprb), dimension(nc) :: snm, rsn, hlice, slr, tskrad, emis, asl, bsl, aql, bql, zero, sl, ql
  ! Defaults of suscst_mod.F90, suvexc_mod.F90, susthf_mod.F90, susveg_mod.F90, sussoil_mod.F90 and susflake_mod.F90.
  cst%rcpd = rcpd; cst%rlvtt = rlvtt; cst%rlstt = rlstt; cst%rtt = rtt
  cst%rsigma = 2.0_jprb * rpi ** 5 * rkbol ** 4 / (15.0_jprb * 299792458.0_jprb ** 2 * 6.6260755e-34_jprb ** 3)
  exc%lelwdd = .true.; exc%lelwtl = .true.; rvtmp2 = 0.0_jprb
  flake%rh_ice_min_flk = 1.0e-9_jprb
  soil%rqsncr = 1.0_jprb / 15.0_jprb; soil%rhoice = 920.0_jprb; soil%rhoci = 2.05e6_jprb
  allocate(veg%rvlamsk(0:20), veg%rvlamsks(0:20), veg%rvtrsr(0:20))
  ! The routine computes conductivities from these and then takes those of its argument. Only for open water and lakes
  ! both are the same.
  veg%rvlamsk = 10.0_jprb; veg%rvlamsks = 40.0_jprb
  veg%rvtrsr = 0.9_jprb; veg%rvtrsr(1) = 0.05_jprb; veg%rvtrsr(3) = 0.03_jprb
  call get_command_argument(1, path)
  open(newunit=u, file=trim(path), status='replace', action='write')
  call put('const', 0, 0, rcpd); call put('const', 1, 0, rlvtt); call put('const', 2, 0, rlstt)
  call put('const', 3, 0, cst%rsigma); call put('const', 4, 0, veg%rvtrsr(1)); call put('const', 5, 0, veg%rvtrsr(3))
  low = 1; high = 3; zero = 0.0_jprb
  do run = 0, 3
    do i = 1, nc
      warm = 250.0_jprb + 50.0_jprb * rand()
      do j = 1, nt
        fr(i,j) = merge(0.0_jprb, rand(), rand() < 0.3_jprb)
        tsk(i,j) = warm + 10.0_jprb * (rand() - 0.5_jprb); tsrf(i,j) = warm + 10.0_jprb * (rand() - 0.5_jprb)
        ssk(i,j) = rcpd * tsk(i,j)
        ! About the saturation of water vapour near the ground.
        qsk(i,j) = 0.004_jprb * exp(0.065_jprb * (tsk(i,j) - rtt)); dqs(i,j) = 0.065_jprb * qsk(i,j)
        chu(i,j) = 0.1_jprb * rand() ** 2; cqu(i,j) = 0.1_jprb * rand() ** 2
        al(i,j) = rand(); as(i,j) = rand()
        ssr(i,j) = 800.0_jprb * rand() ** 2
        lamsk(i,j) = 7.0_jprb + 50.0_jprb * rand()
        if (j == 1 .or. j == 9) lamsk(i,j) = 1.0e10_jprb
      end do
      fr(i,4) = fr(i,4) + 0.1_jprb
      fr(i,:) = fr(i,:) / sum(fr(i,:))
      snm(i) = 100.0_jprb * rand(); rsn(i) = 100.0_jprb + 300.0_jprb * rand()
      hlice(i) = merge(0.5_jprb, 0.0_jprb, mod(i, 2) == 0)
      slr(i) = -150.0_jprb * rand(); tskrad(i) = warm + 5.0_jprb * (rand() - 0.5_jprb); emis(i) = 0.9_jprb + 0.1_jprb * rand()
      asl(i) = -300.0_jprb * rand() ** 3; aql(i) = -300.0_jprb * rand() ** 3
      bsl(i) = rcpd * (warm + 10.0_jprb * (rand() - 0.5_jprb)); bql(i) = 0.02_jprb * rand()
    end do
    call surfseb_ctl(1, nc, nc, nt, low, high, 3600.0_jprb, ssk, tsk, qsk, dqs, chu, cqu, al, as, ssr, fr, tsrf, lamsk, snm, &
      & rsn, hlice, slr, tskrad, emis, asl, bsl, aql, bql, zero, zero, cst, exc, veg, flake, soil, urb, js, jq, sskn, tskn, &
      & ssh, slh, str, g0, sl, ql, .false.)
    call tiles('ssk', ssk); call tiles('tsk', tsk); call tiles('qsk', qsk); call tiles('dqs', dqs); call tiles('chu', chu)
    call tiles('cqu', cqu); call tiles('al', al); call tiles('as', as); call tiles('ssr', ssr); call tiles('fr', fr)
    call tiles('tsrf', tsrf); call tiles('lamsk', lamsk); call tiles('js', js); call tiles('jq', jq)
    call tiles('sskn', sskn); call tiles('tskn', tskn); call tiles('ssh', ssh); call tiles('slh', slh)
    call tiles('str', str); call tiles('g0', g0)
    call cells('hlice', hlice); call cells('slr', slr); call cells('tskrad', tskrad); call cells('emis', emis)
    call cells('asl', asl); call cells('bsl', bsl); call cells('aql', aql); call cells('bql', bql)
    call cells('sl', sl); call cells('ql', ql)
  end do
contains

  subroutine tiles(name, a)
    character(len=*), intent(in) :: name
    real(kind=jprb), intent(in) :: a(nc,nt)
    integer(kind=jpim) :: i, j
    do i = 1, nc
      do j = 1, nt
        call put(name, j - 1, nc * run + i, a(i,j))
      end do
    end do
  end subroutine tiles

  subroutine cells(name, a)
    character(len=*), intent(in) :: name
    real(kind=jprb), intent(in) :: a(nc)
    integer(kind=jpim) :: i
    do i = 1, nc
      call put(name, 0, nc * run + i, a(i))
    end do
  end subroutine cells

end program balance
