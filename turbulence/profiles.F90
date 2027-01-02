! Call VDFTOFDC, the drag of small hills, and VDFDPBL, the height of the boundary layer, on 160 made-up columns. Written
! for this project. Usage: profiles OUTPUT_FILE. Double precision only.
!
! In one of four columns the air is so well mixed that VDFDPBL finds no top. In some layers near the ground there is almost
! no wind. In one of ten columns the air is very stable and almost calm from the ground up, so that the top lies between the
! two lowest layers.
program profiles
  use parkind1, only : jpim, jprb
  use yomcst, only : rg, rcpd, retv
  use parphy, only : repdu2
  use yoevdf, only : tvdf
  use yoephy, only : tephy
  use columns
  implicit none
  integer(kind=jpim) :: run, i, k
  character(len=1024) :: path
  type(tvdf) :: vdf
  type(tephy) :: ephy
  real(kind=jprb) :: dz, dt, speed, mixed
  real(kind=jprb), dimension(nc,nl) :: um, vm, t, q, geo, drag
  real(kind=jprb), dimension(nc) :: sigma, kmfl, khfl, kqfl, pbl
  call get_command_argument(1, path)
  open(newunit=u, file=trim(path), status='replace', action='write')
  call put('const', 0, 0, rg); call put('const', 1, 0, rcpd); call put('const', 2, 0, retv); call put('const', 3, 0, repdu2)
  call put('const', 4, 0, vdf%rtofdalpha)
  kmfl = 0.0_jprb; khfl = 0.0_jprb; kqfl = 0.0_jprb
  do run = 0, 3
    do i = 1, nc
      sigma(i) = merge(0.0_jprb, 100.0_jprb * rand(), i == 1)
      mixed = merge(3000.0_jprb, 2000.0_jprb * rand() ** 2, mod(i, 4) == 0)
      geo(i,nl) = rg * (5.0_jprb + 10.0_jprb * rand())
      t(i,nl) = 260.0_jprb + 40.0_jprb * rand(); q(i,nl) = 0.02_jprb * rand()
      do k = nl, 1, -1
        if (k < nl) then
          dz = 10.0_jprb + 400.0_jprb * rand() * real(nl - k, jprb) / real(nl, jprb)
          geo(i,k) = geo(i,k+1) + rg * dz
          ! Unstable below the height `mixed`, stable above.
          dt = merge(-1.1_jprb, -0.6_jprb - 0.3_jprb * rand(), geo(i,k) < rg * mixed .or. mod(i, 4) == 0)
          t(i,k) = t(i,k+1) + dt * rg / rcpd * dz; q(i,k) = q(i,k+1) * (0.9_jprb + 0.1_jprb * rand())
        end if
        if (mod(i, 10) == 5 .and. k < nl .and. k > 50) t(i,k) = t(i,k+1) + 1.0_jprb + rand()
        speed = merge(0.1_jprb, 15.0_jprb, (rand() < 0.1_jprb .or. mod(i, 10) == 5) .and. k > 50)
        um(i,k) = speed * (rand() - 0.5_jprb); vm(i,k) = speed * (rand() - 0.5_jprb)
      end do
    end do
    call write2('um', um); call write2('vm', vm); call write2('t', t); call write2('q', q); call write2('geo', geo)
    call vdftofdc(vdf, 1, nc, nc, nl, um, vm, geo, sigma, drag)
    call vdfdpbl(ephy, 1, nc, nc, nl, um, vm, t, q, geo, kmfl, khfl, kqfl, pbl)
    call write2('drag', drag)
    do i = 1, nc
      call put('sigma', 0, nc * run + i, sigma(i)); call put('pbl', 0, nc * run + i, pbl(i))
    end do
  end do
contains

  subroutine write2(name, a)
    character(len=*), intent(in) :: name
    real(kind=jprb), intent(in) :: a(nc,nl)
    integer(kind=jpim) :: i, k
    do i = 1, nc
      do k = 1, nl
        call put(name, k - 1, nc * run + i, a(i,k))
      end do
    end do
  end subroutine write2

end program profiles
