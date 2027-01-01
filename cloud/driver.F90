! Call some routines of the cloud scheme of OpenIFS on a state of a real model. Written for this project.
! Usage: driver DATA_DIR OUTPUT_DIR [STRIDE]. DATA_DIR holds the files of data.sha256, which belong to
! ecmwf-ifs/dwarf-p-cloudsc: 100 columns with 137 levels in binary64. With STRIDE the program writes columns
! 1, 1 + STRIDE, ... as text for Cloud.lean. It always writes the results of CLOUD_SATADJ for all columns.
program driver
  use, intrinsic :: iso_fortran_env, only : int64, real64
  use parkind1, only : jpim, jprb
  use yomcst, only : rg, retv
  use yoethf, only : r2es, ralvdcp, ralsdcp
  use yoecldp, only : tecldp
  use yoephli, only : tephli
  use yoecumf, only : tecumf
  use yoephy, only : tephy
  use yoecnd, only : tecnd
  use spp_mod, only : tspp_config
  implicit none
#include "cloud_supersatcheck.intfb.h"
  interface
    subroutine qnegat(ydecnd, kidia, kfdia, klon, klev, ptsphy, pqm, pqe, presh, pfcqng, pitend)
      use parkind1, only : jpim, jprb
      use yoecnd, only : tecnd
      type(tecnd), intent(inout) :: ydecnd
      integer(kind=jpim), intent(in) :: klon, klev, kidia, kfdia
      real(kind=jprb), intent(in) :: ptsphy, pqm(klon,klev), presh(klon,0:klev)
      real(kind=jprb), intent(out) :: pqe(klon,klev)
      real(kind=jprb), intent(inout) :: pfcqng(klon,0:klev)
      real(kind=jprb), optional, intent(in) :: pitend(klon,klev)
    end subroutine qnegat
  end interface
  integer(kind=jpim), parameter :: nc = 100, nl = 137
  real(kind=jprb), parameter :: dt = 3600.0_jprb
  type(tecldp) :: cld
  type(tephli) :: phli
  type(tecumf) :: cumf
  type(tephy) :: phy
  type(tecnd) :: cnd
  type(tspp_config) :: spp
  real(kind=real64), dimension(nc,nl) :: l8, i8, dl8, di8
  real(kind=real64) :: clv(nc,nl,5), tclv(nc,nl,5)
  real(kind=jprb), dimension(nc,nl) :: t, q, a, p, tt, qt, at, sw, lw, mu, md, w, zero, qs
  real(kind=jprb), dimension(nc,nl) :: ot, oq, oa, ol, oi, tc, qc, ac, cl, ci
  real(kind=jprb) :: ph(nc,nl+1), flux(nc,0:nl), none4(nc,nl,4), extra(nc,nl,1), pattern(nc,1)
  integer(kind=jpim) :: ktype(nc), stride, k, c, n, m, u
  character(len=512) :: dir, out, arg
  character(len=1) :: tag

  call get_command_argument(1, dir)
  call get_command_argument(2, out)
  call get_command_argument(3, arg)
  stride = 0
  if (len_trim(arg) > 0) read(arg, *) stride
  t = field('PT'); q = field('PQ'); a = field('PA'); p = field('PAP')
  tt = field('TENDENCY_TMP_T'); qt = field('TENDENCY_TMP_Q'); at = field('TENDENCY_TMP_A')
  sw = field('PHRSW'); lw = field('PHRLW'); mu = field('PMFU'); md = field('PMFD'); w = field('PVERVEL')
  dl8 = field('PDYNL'); di8 = field('PDYNI')
  block
    real(kind=real64) :: ph8(nc,nl+1)
    call get('PAPH', ph8, size(ph8))
    ph = real(ph8, jprb)
  end block
  call get('PCLV', clv, size(clv))
  call get('TENDENCY_TMP_CLD', tclv, size(tclv))
  l8 = clv(:,:,1); i8 = clv(:,:,2)
  zero = 0.0_jprb; none4 = 0.0_jprb; extra = 0.0_jprb; pattern = 0.0_jprb; ktype = 0
  cld%rssicefactor = min(dt / cld%rkooptau, 1.0_jprb)
  cld%ncldtop = 2
  do k = nl, 2, -1
    if (p(1,k) > 100.0_jprb) cld%ncldtop = k
  end do

  if (stride > 0) then
    open(newunit=u, file=trim(out)//'/cloud.out', action='write', status='replace')
    call put('const', 0, 0, retv); call put('const', 1, 0, r2es); call put('const', 2, 0, ralvdcp)
    call put('const', 3, 0, ralsdcp); call put('const', 4, 0, cld%rssicefactor); call put('const', 5, 0, rg)
    call put('const', 6, 0, dt); call put('const', 7, 0, cnd%repqmi)
    call put2('p', p); call put2('t', t)
    call satur(1, nc, nc, 1, nl, .false., p, t, qs, 2)
    call put2('qs', qs)
    call satur(1, nc, nc, 1, nl, .false., p, t, qs, 1)
    call put2('qscu', qs)
    ! 1: the state after all processes before the cloud scheme. 2: the same much warmer and moister. 3: only moister.
    ac = a + dt * at
    do n = 1, 3
      tc = t + dt * tt; qc = q + dt * qt
      if (n == 2) then
        tc = tc + 20.0_jprb; qc = 5.0_jprb * qc
      else if (n == 3) then
        qc = 1.5_jprb * qc
      end if
      write(tag, '(i1)') n
      call put2('tc'//tag, tc); call put2('qc'//tag, qc); call put2('ac'//tag, ac)
      do m = 1, 2
        do k = 1, nl
          call cloud_supersatcheck(cld, 1, nc, nc, nl, m, tc(:,k), qc(:,k), ac(:,k), p(:,k), ph(:,nl+1), ot(:,k), &
            & oq(:,k), oa(:,k), ol(:,k), oi(:,k))
        end do
        write(arg, '(2i1)') n, m
        call put2('dT'//trim(arg), ot); call put2('dQ'//trim(arg), oq); call put2('dA'//trim(arg), oa)
        call put2('dL'//trim(arg), ol); call put2('dI'//trim(arg), oi)
      end do
    end do
    ! Humidity is made negative in every third layer.
    do k = 1, nl
      do c = 1, nc
        qt(c,k) = merge(-1.5_jprb * q(c,k) / dt, 0.0_jprb, mod(c / max(stride, 1) + k, 3) == 0)
      end do
    end do
    flux = 0.0_jprb
    call qnegat(cnd, 1, nc, nc, nl, dt, q, oq, ph, flux, qt)
    call put2('q', q); call put2('e', qt); call put2('dp', ph(:,2:) - ph(:,:nl)); call put2('repair', oq)
    call put2('flux', flux(:,1:))
    close(u)
    qt = field('TENDENCY_TMP_Q')
  end if

  ! Case 1: the rates of cloud water and ice as they are in the data. Case 2: only the part from the dynamics, converted
  ! from new values as in GPMKTEND.
  open(newunit=u, file=trim(out)//'/satadj.bin', access='stream', form='unformatted', action='write', status='replace')
  do n = 1, 2
    if (n == 1) then
      cl = real(tclv(:,:,1), jprb); ci = real(tclv(:,:,2), jprb)
    else
      cl = (real(max(0.0_real64, l8 + dt * dl8), jprb) - real(l8, jprb)) * (1.0_jprb / dt)
      ci = (real(max(0.0_real64, i8 + dt * di8), jprb) - real(i8, jprb)) * (1.0_jprb / dt)
    end if
    call cloud_satadj(cld, phli, cumf, phy, spp, 1, nc, nc, nl, ktype, dt, p, ph, t, q, a, real(l8, jprb), &
      & real(i8, jprb), tt, qt, at, cl, ci, sw, lw, zero, zero, mu, md, none4, w, pattern, ot, oq, oa, ol, oi, extra, 1)
    write(u) real(ot, real64), real(oq, real64), real(oa, real64), real(ol, real64), real(oi, real64)
  end do
  close(u)

contains

  subroutine get(name, x, n)
    character(len=*), intent(in) :: name
    integer, intent(in) :: n
    real(kind=real64), intent(out) :: x(n)
    integer :: v
    open(newunit=v, file=trim(dir)//'/input_'//name//'.dat', access='stream', form='unformatted', action='read', &
      & status='old')
    read(v) x
    close(v)
  end subroutine get

  function field(name) result(x)
    character(len=*), intent(in) :: name
    real(kind=real64) :: x(nc,nl)
    call get(name, x, size(x))
  end function field

  subroutine put(name, k, c, x)
    character(len=*), intent(in) :: name
    integer(kind=jpim), intent(in) :: k, c
    real(kind=jprb), intent(in) :: x
    write(u, '(a,2(1x,i0),1x,z16.16)') name, k, c, transfer(real(x, real64), 0_int64)
  end subroutine put

  subroutine put2(name, x)
    character(len=*), intent(in) :: name
    real(kind=jprb), intent(in) :: x(nc,nl)
    integer(kind=jpim) :: k, c
    do c = 1, nc, stride
      do k = 1, nl
        call put(name, k - 1, c, x(c,k))
      end do
    end do
  end subroutine put2
end program driver
