! Call VDFDIFH, which mixes heat and water, on 160 made-up columns. Written for this project.
! Usage: heat OUTPUT_FILE. Double precision only.
!
! In about half of the columns updraughts carry mass up from the lowest layer, in some to the highest one, and at most as
! much as the limit in VDFHGHTN allows. The stand-in for the surface scheme gives the fluxes at the ground. The mass flux
! above the highest and below the lowest layer, which the routine does not use, is not zero.
program heat
  use parkind1, only : jpim, jprb
  use yomcst, only : rg, rcpd, rlstt
  use yoephy, only : tephy
  use yommcc, only : tmcc
  use yomrip, only : trip
  use columns
  implicit none
  integer(kind=jpim), parameter :: nt = 9
  integer(kind=jpim) :: run, i, k, j, first
  character(len=1024) :: path
  type(tephy) :: ephy
  type(tmcc) :: mcc
  type(trip) :: rip
  integer(kind=jpim), dimension(nc) :: low, high
  real(kind=jprb) :: dt, s, top, most
  real(kind=jprb), dimension(nc,0:nl) :: ph, mf, slu, qtu
  real(kind=jprb), dimension(nc,nl) :: sl, qt, cfh, slge, qte, tdif, qdif, slgevdf, qtevdf
  real(kind=jprb), dimension(nc,nt) :: fr, ssr, cfhti, cfqti, cptsti, qsti, cairti, csatti, cptstiu, cairtiu, csattiu, tsrf, &
    & lamsk, dqsti, tskti, tsktih, tsktite, jq, ssh, slh, str, g0, jqu
  real(kind=jprb), dimension(nc) :: zero, slr, emis, evap, tskrad
  external :: vdfdifh
  call get_command_argument(1, path)
  open(newunit=u, file=trim(path), status='replace', action='write')
  call put('const', 0, 0, rg); call put('const', 1, 0, rcpd); call put('const', 2, 0, rlstt)
  low = 1; high = 1; zero = 0.0_jprb
  do run = 0, 3
    dt = merge(900.0_jprb, 3600.0_jprb, mod(run, 2) == 0); s = 1.5_jprb * dt
    first = nc * run
    call put('step', 0, run, dt)
    do i = 1, nc
      ph(i,0) = 0.0_jprb
      do k = 1, nl
        ph(i,k) = ph(i,k-1) + 20.0_jprb + 3300.0_jprb * rand() * real(k, jprb) / real(nl, jprb)
      end do
      top = real(nl, jprb) - 30.0_jprb * rand()
      if (mod(i, 8) == 0) top = 0.0_jprb
      do k = nl, 1, -1
        sl(i,k) = 3.0e5_jprb + 5.0e2_jprb * real(nl - k, jprb) * rand()
        qt(i,k) = 0.02_jprb * rand() * exp(-0.1_jprb * real(nl - k, jprb))
        cfh(i,k) = 10.0_jprb ** (5.0_jprb * rand() - 4.0_jprb)
        slge(i,k) = 0.1_jprb * (rand() - 0.5_jprb); qte(i,k) = 1.0e-5_jprb * (rand() - 0.5_jprb) * qt(i,k)
      end do
      do k = 0, nl
        mf(i,k) = rand(); slu(i,k) = 3.0e5_jprb * rand(); qtu(i,k) = 0.02_jprb * rand()
        if (k > 0 .and. k < nl) then
          ! The mass between the middle of this layer and of the one below.
          most = 1.5_jprb * (ph(i,k+1) - ph(i,k-1)) / (rg * dt)
          mf(i,k) = merge(most * rand() * rand(), 0.0_jprb, mod(i, 2) == 0 .and. real(k, jprb) > top)
          slu(i,k) = sl(i,k+1) + 2.0e3_jprb * rand(); qtu(i,k) = qt(i,k+1) * (1.0_jprb + 0.2_jprb * rand())
        end if
      end do
      do j = 1, nt
        fr(i,j) = rand()
        tskti(i,j) = 270.0_jprb + 30.0_jprb * rand(); tsrf(i,j) = 270.0_jprb + 30.0_jprb * rand()
        cfhti(i,j) = 0.05_jprb * rand(); cfqti(i,j) = 0.05_jprb * rand()
        cptsti(i,j) = rcpd * tskti(i,j); cptstiu(i,j) = cptsti(i,j) + 500.0_jprb * rand()
        qsti(i,j) = 0.02_jprb * rand(); dqsti(i,j) = 1.0e-3_jprb * rand()
        cairti(i,j) = rand(); csatti(i,j) = rand(); cairtiu(i,j) = rand(); csattiu(i,j) = rand()
        ssr(i,j) = 500.0_jprb * rand(); lamsk(i,j) = 10.0_jprb * rand()
      end do
      fr(i,:) = fr(i,:) / sum(fr(i,:))
      slr(i) = -100.0_jprb * rand(); emis(i) = 0.97_jprb; tskrad(i) = 280.0_jprb
      ! Evaporation of snow goes up, so it is negative.
      evap(i) = -1.0e-4_jprb * rand()
    end do
    call vdfdifh(mcc, ephy, rip, 1, nc, nc, nl, 1, nt, low, high, s, zero, zero, .false., fr, ssr, slr, emis, evap, zero, &
      & zero, zero, sl, qt, ph, cfh, cfhti, cfqti, mf, slu, qtu, tdif, qdif, cptsti, qsti, cairti, csatti, cptstiu, cairtiu, &
      & csattiu, tsrf, lamsk, dqsti, tskti, tskrad, tskrad, tskrad, zero + 10.0_jprb, zero + 100.0_jprb, tskrad, tskrad, &
      & zero, zero, tsktih, slge, qte, slgevdf, qtevdf, tsktite, jq, ssh, slh, str, g0, jqu)
    call write2('ph', ph, 0, nl); call write2('mf', mf, 0, nl); call write2('slu', slu, 0, nl); call write2('qtu', qtu, 0, nl)
    call write2('sl', sl, 1, nl); call write2('qt', qt, 1, nl); call write2('cfh', cfh, 1, nl)
    call write2('slge', slge, 1, nl); call write2('qte', qte, 1, nl); call write2('tdif', tdif, 1, nl)
    call write2('qdif', qdif, 1, nl); call write2('slgevdf', slgevdf, 1, nl); call write2('qtevdf', qtevdf, 1, nl)
    call write2('fr', fr, 1, nt); call write2('cfhti', cfhti, 1, nt); call write2('cfqti', cfqti, 1, nt)
    call write2('cptsti', cptsti, 1, nt); call write2('qsti', qsti, 1, nt); call write2('cairti', cairti, 1, nt)
    call write2('csatti', csatti, 1, nt); call write2('cairtiu', cairtiu, 1, nt); call write2('csattiu', csattiu, 1, nt)
    call write2('tskti', tskti, 1, nt); call write2('tsktite', tsktite, 1, nt); call write2('jq', jq, 1, nt)
    call write2('jqu', jqu, 1, nt); call write2('ssh', ssh, 1, nt); call write2('slh', slh, 1, nt)
    do i = 1, nc
      call put('evap', 0, first + i, evap(i))
    end do
  end do
contains

  subroutine write2(name, a, low, high)
    character(len=*), intent(in) :: name
    integer(kind=jpim), intent(in) :: low, high
    real(kind=jprb), intent(in) :: a(nc,low:high)
    integer(kind=jpim) :: i, k
    do i = 1, nc
      do k = low, high
        call put(name, k - low, first + i, a(i,k))
      end do
    end do
  end subroutine write2

end program heat
