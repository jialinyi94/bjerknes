! Call CUDTDQN, which calls CUBIDIAG, on made-up columns. Written for this project. Usage: driver OUTPUT_FILE.
!
! The fluxes of the draughts are random numbers of realistic size. They do not come from a computation of draughts, and
! they do not fit together. So a term that is missing or has the wrong sign shows. Double precision only.
program driver
  use, intrinsic :: iso_fortran_env, only : int64
  use parkind1, only : jpim, jprb
  use yomcst, only : rcpd, rlvtt, rlstt, rlmlt, rg
  use yoephli, only : tephli
  use yophnc, only : tphnc
  use yoecumf, only : tecumf
  use yoephy, only : tephy
  implicit none
  integer(kind=jpim), parameter :: nc = 40, nl = 60
  type(tephli) :: phli
  type(tphnc) :: phnc
  type(tecumf) :: cumf
  type(tephy) :: phy
  integer(kind=jpim) :: i, k, u, ktype(nc), ktop(nc), kbase(nc), kdown(nc)
  integer(kind=int64) :: seed = 1
  logical :: active(nc), down(nc), shallow(nc)
  real(kind=jprb) :: dt, s, mu, md, tu, td
  real(kind=jprb), dimension(nc,nl) :: p, geo, t, q, th, qh, qs, glac, plude, mfu, mfd, mfus, mfds, mfuq, mfdq, mful, &
    & dmfup, melt, tent, tenq, tent0, tenq0, enth
  real(kind=jprb), dimension(nc,nl,2) :: pludeli, snde
  real(kind=jprb), dimension(nc,nl+1) :: ph, geoh, flxr, flxs
  character(len=512) :: path

  call get_command_argument(1, path)
  dt = 1800.0_jprb
  flxr = 0.0_jprb; flxs = 0.0_jprb
  do i = 1, nc
    ktype(i) = 1 + mod(i, 3)
    ktop(i) = 8 + mod(7 * i, 30)
    kbase(i) = 45 + mod(i, 8)
    kdown(i) = ktop(i) + 5
    ! Two columns without convection must stay as they are.
    active(i) = mod(i, 20) /= 0
    down(i) = mod(i, 4) /= 0
    do k = 1, nl + 1
      ph(i,k) = 100.0_jprb + (9.7e4_jprb + 1.0e2_jprb * i) * (real(k - 1, jprb) / nl)**1.6_jprb
      geoh(i,k) = 7.5e4_jprb * log(1.02e5_jprb / ph(i,k))
    end do
    do k = 1, nl
      p(i,k) = 0.5_jprb * (ph(i,k) + ph(i,k+1))
      geo(i,k) = 7.5e4_jprb * log(1.02e5_jprb / p(i,k))
      t(i,k) = max(200.0_jprb, 302.0_jprb * (p(i,k) / 1.0e5_jprb)**0.19_jprb) + 2.0_jprb * rand()
      q(i,k) = 1.0e-6_jprb + 0.016_jprb * (p(i,k) / 1.0e5_jprb)**3 * (0.5_jprb + 0.5_jprb * rand())
      qs(i,k) = q(i,k) * (1.0_jprb + rand())
    end do
    do k = 1, nl
      th(i,k) = t(i,max(k-1,1)) + 2.0_jprb * rand()
      qh(i,k) = q(i,max(k-1,1)) * (0.9_jprb + 0.3_jprb * rand())
      mu = 0.0_jprb; md = 0.0_jprb
      if (k >= ktop(i)) mu = 0.15_jprb * rand() * (ph(i,nl+1) - ph(i,k)) / ph(i,nl+1)
      ! In every eighth column the net mass flux is downward in places.
      if (down(i) .and. k >= kdown(i)) md = -mu * merge(1.2_jprb, 0.8_jprb, mod(i, 8) == 1) * rand()
      tu = th(i,k) + 3.0_jprb * rand(); td = th(i,k) - 3.0_jprb * rand()
      mfu(i,k) = mu; mfd(i,k) = md
      mfus(i,k) = mu * (rcpd * tu + geoh(i,k)); mfds(i,k) = md * (rcpd * td + geoh(i,k))
      mfuq(i,k) = mu * qh(i,k) * (1.0_jprb + 0.5_jprb * rand()); mfdq(i,k) = md * qh(i,k) * (0.6_jprb + 0.4_jprb * rand())
      mful(i,k) = mu * 1.5e-3_jprb * rand()
      ! Also above the convection, where the routine must ignore them.
      s = 1.0e-5_jprb
      dmfup(i,k) = s * (2.0_jprb * rand() - 1.0_jprb)
      glac(i,k) = s * rand(); melt(i,k) = s * rand()
      ! The draughts hand over nothing in the lowest layer.
      if (k == nl) s = 0.0_jprb
      plude(i,k) = s * rand()
      pludeli(i,k,1) = s * rand(); pludeli(i,k,2) = s * rand()
      snde(i,k,1) = s * rand(); snde(i,k,2) = s * rand()
      tent(i,k) = 1.0e-5_jprb * (rand() - 0.5_jprb); tenq(i,k) = 1.0e-8_jprb * (rand() - 0.5_jprb)
    end do
  end do
  shallow = ktype == 2
  tent0 = tent; tenq0 = tenq

  open(newunit=u, file=path, action='write', status='replace')
  call put('const', 0, 0, rcpd); call put('const', 1, 0, rlvtt); call put('const', 2, 0, rlstt)
  call put('const', 3, 0, rlmlt); call put('const', 4, 0, rg); call put('const', 5, 0, dt)
  do i = 1, nc
    call put('top', 0, i, real(merge(ktop(i), 0_jpim, active(i)), jprb))
    do k = 1, nl + 1
      call put('ph', k - 1, i, ph(i,k)); call put('geoh', k - 1, i, geoh(i,k))
    end do
  end do
  call put2('t', t); call put2('q', q); call put2('th', th); call put2('qh', qh)
  call put2('mfu', mfu); call put2('mfd', mfd); call put2('mfus', mfus); call put2('mfds', mfds)
  call put2('mfuq', mfuq); call put2('mfdq', mfdq); call put2('mful', mful); call put2('dmfup', dmfup)
  call put2('plude', plude); call put2('liquid', pludeli(:,:,1)); call put2('ice', pludeli(:,:,2))
  call put2('rain', snde(:,:,1)); call put2('snow', snde(:,:,2)); call put2('glac', glac); call put2('melt', melt)
  call cudtdqn(phli, phnc, cumf, phy, 1, nc, nc, nl, 2, ktype, ktop, kbase, kdown, active, down, shallow, dt, &
    & ph, p, geoh, geo, t, th, q, qh, qs, glac, plude, pludeli, snde, mfu, mfd, mfus, mfds, mfuq, mfdq, mful, dmfup, &
    & melt, flxr, flxs, tent, tenq, enth)
  call put2('tent0', tent0); call put2('tenq0', tenq0)
  call put2('tent', tent); call put2('tenq', tenq); call put2('enth', enth)
  close(u)

contains

  ! Numbers between 0 and 1, the same with every compiler.
  function rand() result(x)
    real(kind=jprb) :: x
    seed = mod(seed * 48271_int64, 2147483647_int64)
    x = real(seed, jprb) / 2147483647.0_jprb
  end function rand

  subroutine put(name, k, c, a)
    character(len=*), intent(in) :: name
    integer(kind=jpim), intent(in) :: k, c
    real(kind=jprb), intent(in) :: a
    write(u, '(a,2(1x,i0),1x,z16.16)') name, k, c, transfer(a, 0_int64)
  end subroutine put

  subroutine put2(name, a)
    character(len=*), intent(in) :: name
    real(kind=jprb), intent(in) :: a(nc,nl)
    integer(kind=jpim) :: i, k
    do i = 1, nc
      do k = 1, nl
        call put(name, k - 1, i, a(i,k))
      end do
    end do
  end subroutine put2
end program driver
