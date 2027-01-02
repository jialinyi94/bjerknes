! Call VDFDIFM and VDFINCR, which mix the wind and turn the lost energy into heat, on made-up columns. Written for this
! project. Usage: driver OUTPUT_FILE. Double precision only.
!
! There are four runs of 40 columns. VDFDIFM gets a step that is 1.5 times as long as that of VDFINCR, as in VDFMAIN. In
! the last run mixing is weak, and the other processes take away most of the wind: it would change its sign in the longer
! step, but not in the step itself. Then mixing can make the wind stronger. VDFDIFM also gets a mass flux, which it does not
! use.
program driver
  use parkind1, only : jpim, jprb
  use yomcst, only : rg
  use columns
  implicit none
  integer(kind=jpim) :: run, i, k, first
  character(len=1024) :: path
  real(kind=jprb) :: dt, fast, strong
  real(kind=jprb), dimension(nc,0:nl) :: ph, mf, uuh, vuh, stru, strv, sou, sov, tofdu, tofdv
  real(kind=jprb), dimension(nc,nl) :: um, vm, cf, tofd, soteu, sotev, soc, vom, vol, udif, vdif, dutofd, dvtofd, duso, dvso, &
    & duvdf, dvvdf, zero, slge, qte, slgevdf, qtevdf, slgewodis, disgw
  real(kind=jprb), dimension(nc) :: ucurr, vcurr, vdis, vdisg, tofu, tofv
  call get_command_argument(1, path)
  open(newunit=u, file=trim(path), status='replace', action='write')
  call put('const', 0, 0, rg)
  zero = 0.0_jprb
  do run = 0, 3
    dt = merge(900.0_jprb, 3600.0_jprb, mod(run, 2) == 0)
    fast = 1.0e-3_jprb; strong = merge(1.0e-2_jprb, 1.0_jprb, run == 3)
    first = nc * run
    call put('step', 0, run, dt)
    do i = 1, nc
      ph(i,0) = 0.0_jprb
      do k = 1, nl
        ph(i,k) = ph(i,k-1) + 20.0_jprb + 3300.0_jprb * rand() * real(k, jprb) / real(nl, jprb)
      end do
      ! Off the coast there is a current and there are no hills.
      ucurr(i) = merge(2.0_jprb * (rand() - 0.5_jprb), 0.0_jprb, mod(i, 2) == 0)
      vcurr(i) = merge(2.0_jprb * (rand() - 0.5_jprb), 0.0_jprb, mod(i, 2) == 0)
      do k = 1, nl
        um(i,k) = 80.0_jprb * (rand() - 0.5_jprb); vm(i,k) = 40.0_jprb * (rand() - 0.5_jprb)
        cf(i,k) = strong * 10.0_jprb ** (5.0_jprb * rand() - 4.0_jprb)
        vom(i,k) = fast * (rand() - 0.5_jprb); vol(i,k) = fast * (rand() - 0.5_jprb)
        if (run == 3) then
          vom(i,k) = -(0.7_jprb + 0.25_jprb * rand()) * um(i,k) / dt
          vol(i,k) = -(0.7_jprb + 0.25_jprb * rand()) * vm(i,k) / dt
        end if
        tofd(i,k) = 0.0_jprb; soc(i,k) = 0.0_jprb; soteu(i,k) = 0.0_jprb; sotev(i,k) = 0.0_jprb
        if (mod(i, 2) == 1) then
          if (k > 45) tofd(i,k) = strong * 1.0e-4_jprb * rand()
          ! Near the ground the drag of the mountains is implicit, higher up explicit.
          if (k > 50) then
            soc(i,k) = strong * 1.0e-4_jprb * rand()
          else
            soteu(i,k) = fast * (rand() - 0.5_jprb); sotev(i,k) = fast * (rand() - 0.5_jprb)
          end if
        end if
        slge(i,k) = rand() - 0.5_jprb; slgevdf(i,k) = rand() - 0.5_jprb
        qte(i,k) = 1.0e-7_jprb * (rand() - 0.5_jprb); qtevdf(i,k) = 1.0e-7_jprb * (rand() - 0.5_jprb)
      end do
      do k = 0, nl
        mf(i,k) = rand(); uuh(i,k) = um(i,max(k, 1)); vuh(i,k) = vm(i,max(k, 1))
      end do
    end do
    call write2('ph', ph, 0); call write2('um', um, 1); call write2('vm', vm, 1); call write2('cf', cf, 1)
    call write2('tofd', tofd, 1); call write2('soc', soc, 1); call write2('soteu', soteu, 1); call write2('sotev', sotev, 1)
    call write2('vom', vom, 1); call write2('vol', vol, 1); call write2('slge', slge, 1); call write2('qte', qte, 1)
    call write2('slgevdf', slgevdf, 1); call write2('qtevdf', qtevdf, 1)
    call write1('ucurr', ucurr); call write1('vcurr', vcurr)
    call vdfdifm(1, nc, nc, nl, 1, 1.5_jprb * dt, um, vm, ph, cf, tofd, soteu, sotev, soc, vom, vol, ucurr, vcurr, mf, uuh, vuh, &
      & udif, vdif, dutofd, dvtofd, duso, dvso, duvdf, dvvdf)
    call vdfincr(1, nc, nc, nl, 1, dt, um, vm, zero, zero, zero, ph, dutofd, dvtofd, duso, dvso, duvdf, dvvdf, vom, vol, slge, &
      & qte, slgevdf, qtevdf, slgewodis, vdis, vdisg, stru, strv, sou, sov, tofdu, tofdv, tofu, tofv, disgw)
    call write2('udif', udif, 1); call write2('vdif', vdif, 1); call write2('dutofd', dutofd, 1); call write2('dvtofd', dvtofd, 1)
    call write2('duso', duso, 1); call write2('dvso', dvso, 1); call write2('duvdf', duvdf, 1); call write2('dvvdf', dvvdf, 1)
    call write2('vom1', vom, 1); call write2('vol1', vol, 1); call write2('slge1', slge, 1); call write2('qte1', qte, 1)
    call write2('slgewodis', slgewodis, 1); call write2('disgw', disgw, 1)
    call write2('stru', stru, 0); call write2('strv', strv, 0); call write2('sou', sou, 0); call write2('sov', sov, 0)
    call write2('tofdu', tofdu, 0); call write2('tofdv', tofdv, 0)
    call write1('vdis', vdis); call write1('vdisg', vdisg); call write1('tofu', tofu); call write1('tofv', tofv)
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

end program driver
