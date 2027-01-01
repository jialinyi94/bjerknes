! Call CUININ, which calls CUADJTQ, on made-up columns. Written for this project. Usage: halves OUTPUT_FILE.
! Double precision only.
program halves
  use parkind1, only : jpim, jprb
  use yomcst, only : rcpd, retv, rtt, rlvtt, rlstt
  use yoethf, only : r2es, r3les, r3ies, r4les, r4ies, r5les, r5ies, r5alvcp, r5alscp, ralvdcp, ralsdcp, ralfdcp, &
    & rtwat, rtice, rticecu, rtwat_rtice_r, rtwat_rticecu_r
  use yoephli, only : tephli
  use yoecumf, only : tecumf
  use columns, only : nc, nl, u, rand, put, put2
  implicit none
  type(tephli) :: phli
  type(tecumf) :: cumf
  integer(kind=jpim) :: i, k, lab(nc,nl)
  real(kind=jprb), dimension(nc,nl) :: t, q, qs, wu, wv, geo, th, qh, qsh, tu, qu, td, qd, uu, vu, ud, vd, lu
  real(kind=jprb), dimension(nc,nl+1) :: ph, geoh
  real(kind=jprb) :: p
  character(len=512) :: path
#include "fcttre.func.h"

  call get_command_argument(1, path)
  cumf%njkt2 = 12
  do i = 1, nc
    do k = 1, nl + 1
      ph(i,k) = 100.0_jprb + (9.7e4_jprb + 1.0e2_jprb * i) * (real(k - 1, jprb) / nl)**1.6_jprb
      geoh(i,k) = 7.5e4_jprb * log(1.02e5_jprb / ph(i,k))
    end do
    do k = 1, nl
      p = 0.5_jprb * (ph(i,k) + ph(i,k+1))
      geo(i,k) = 7.5e4_jprb * log(1.02e5_jprb / p)
      ! With enough noise the dry static energy decreases with height in some layers.
      t(i,k) = max(200.0_jprb, 302.0_jprb * (p / 1.0e5_jprb)**(0.14_jprb + 0.02_jprb * mod(i, 6))) + 4.0_jprb * rand()
      ! As in the model, or over liquid also below 0 C. Then much of it freezes out at the boundary.
      qs(i,k) = min(0.5_jprb, foeewmcu(t(i,k)) / p)
      if (mod(i, 2) == 0) qs(i,k) = min(0.5_jprb, r2es * exp(r3les * (t(i,k) - rtt) / (t(i,k) - r4les)) / p)
      qs(i,k) = qs(i,k) / (1.0_jprb - retv * qs(i,k))
      ! From very dry to 20 % above this value.
      q(i,k) = qs(i,k) * 1.2_jprb * rand()
      if (mod(i, 4) == 0) q(i,k) = 0.02_jprb * q(i,k)
      wu(i,k) = 20.0_jprb * rand() - 10.0_jprb; wv(i,k) = 20.0_jprb * rand() - 10.0_jprb
    end do
  end do
  lab = 7; lu = 7.0_jprb
  open(newunit=u, file=trim(path), status='replace', action='write')
  call put('const', 0, 0, r2es); call put('const', 1, 0, retv); call put('const', 2, 0, ralvdcp)
  call put('const', 3, 0, ralsdcp); call put('const', 4, 0, rcpd); call put('const', 5, 0, real(cumf%njkt2, jprb))
  call put2('ten', t); call put2('qen', q); call put2('qs', qs); call put2('geo', geo); call put2('uen', wu)
  call put2('ven', wv)
  do i = 1, nc
    do k = 1, nl + 1
      call put('ph', k - 1, i, ph(i,k)); call put('geoh', k - 1, i, geoh(i,k))
    end do
  end do
  call cuinin(phli, cumf, 1, nc, nc, nl, t, q, qs, wu, wv, geo, ph, lab, th, qh, qsh, geoh, tu, qu, td, qd, uu, vu, &
    & ud, vd, lu)
  call put2('th', th); call put2('qh', qh)
  ! The routine leaves the first value as it was.
  qsh(:,1) = 0.0_jprb
  call put2('qsh', qsh); call put2('tu', tu); call put2('qu', qu); call put2('td', td); call put2('qd', qd)
  call put2('uu', uu); call put2('vu', vu); call put2('ud', ud); call put2('vd', vd); call put2('lu', lu)
  call put2('lab', real(lab, jprb))
  close(u)
end program halves
