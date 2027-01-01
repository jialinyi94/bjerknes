! Runs the spectral transform library of OpenIFS through its public interface.
! Usage: driver TRUNCATION ROWS. A full grid with 2 * ROWS points on every row, one task.
! The inverse and the direct transform get their own input, so that they are tested one by one.
! Output: one line per number, "name row column value", the value as 16 hexadecimal digits.
! Spectral fields: row n, column 100 * m + part (0 real, 1 imaginary). Grid: row of latitude, column of longitude.
program driver
  use, intrinsic :: iso_fortran_env, only : int64
  use parkind1, only : jpim, jprb, jprd
  implicit none

#include "setup_trans0.h"
#include "setup_trans.h"
#include "trans_inq.h"
#include "inv_trans.h"
#include "dir_trans.h"

  character(len=16) :: arg
  integer(kind=jpim) :: nsmax, ndgl, ndlon, nspec2, ngptot, nspolegl, m, n, j
  integer(kind=int64) :: seed = 20270101_int64
  integer(kind=jpim), allocatable :: nloen(:), nmen(:), nasm0(:), npms(:)
  real(kind=jprd), allocatable :: mu(:)
  real(kind=jprb), allocatable :: gw(:), rpnm(:,:)
  real(kind=jprb), allocatable :: vor(:,:), div(:,:), sca(:,:), grid(:,:,:)

  call get_command_argument(1, arg)
  read (arg, *) nsmax
  call get_command_argument(2, arg)
  read (arg, *) ndgl
  ndlon = 2 * ndgl
  allocate (nloen(ndgl), nmen(ndgl), mu(ndgl), gw(ndgl), nasm0(0:nsmax), npms(0:nsmax))
  nloen = ndlon

  ! The same choices as sutrans.F90 makes for this truncation.
  call setup_trans0(kout=0, kerr=0, kprintlev=0, kmax_resol=1, kprgpns=1, kprgpew=1, kprtrw=1, ldmpoff=.true.)
  call setup_trans(ksmax=nsmax, kdgl=ndgl, kloen=nloen, ldsplit=.false., lduseflt=.false., lduserpnm=.true., &
    & ldkeeprpnm=.true., ldusefftw=.false.)
  call trans_inq(kspec2=nspec2, kgptot=ngptot, kasm0=nasm0, knmeng=nmen, kspolegl=nspolegl, kpms=npms, pmu=mu, pgw=gw)
  if (nspec2 /= (nsmax + 1) * (nsmax + 2) .or. ngptot /= ndgl * ndlon) error stop 'unexpected size'
  if (any(nmen /= nsmax)) error stop 'a row leaves out some wavenumbers'
  allocate (rpnm(ndgl / 2, nspolegl))
  rpnm = 0.0_jprb
  call trans_inq(prpnm=rpnm)

  call show('truncation', 0, 0, real(nsmax, jprb))
  call show('rows', 0, 0, real(ndgl, jprb))
  do j = 1, ndgl
    call show('mu', j - 1, 0, real(mu(j), jprb))
    call show('gw', j - 1, 0, gw(j))
  end do
  do m = 0, nsmax
    do n = m, nsmax + 1
      do j = 1, ndgl / 2
        call show('rpnm', j - 1, 100 * m + n, rpnm(j, npms(m) + nsmax + 2 - n))
      end do
    end do
  end do

  ! From spectral space to the grid, with derivatives of the scalar.
  allocate (vor(1, nspec2), div(1, nspec2), sca(1, nspec2), grid(ngptot, 5, 1))
  call fill(vor, 1.0e-5_jprb)
  call fill(div, 1.0e-5_jprb)
  call fill(sca, 1.0_jprb)
  call show_spectral('in_vor', vor)
  call show_spectral('in_div', div)
  call show_spectral('in_sca', sca)
  call inv_trans(pspvor=vor, pspdiv=div, pspscalar=sca, ldscders=.true., kproma=ngptot, pgp=grid)
  call show_grid('out_u', grid(:, 1, 1))
  call show_grid('out_v', grid(:, 2, 1))
  call show_grid('out_s', grid(:, 3, 1))
  call show_grid('out_ns', grid(:, 4, 1))
  call show_grid('out_ew', grid(:, 5, 1))

  ! From the grid to spectral space. The fields are noise, so they are not within the truncation.
  do n = 1, 3
    do j = 1, ngptot
      grid(j, n, 1) = noise()
    end do
  end do
  call show_grid('in_u', grid(:, 1, 1))
  call show_grid('in_v', grid(:, 2, 1))
  call show_grid('in_s', grid(:, 3, 1))
  call dir_trans(pspvor=vor, pspdiv=div, pspscalar=sca, kproma=ngptot, pgp=grid(:, 1:3, :))
  call show_spectral('out_vor', vor)
  call show_spectral('out_div', div)
  call show_spectral('out_sca', sca)

contains

  ! Between -1 and 1. The generator of Park and Miller, so that every compiler gives the same numbers.
  real(kind=jprb) function noise()
    seed = mod(16807_int64 * seed, 2147483647_int64)
    noise = 2.0_jprb * real(seed, jprb) / 2147483647.0_jprb - 1.0_jprb
  end function noise

  ! The imaginary parts for m = 0 are zero, as for a real field.
  subroutine fill(a, scale)
    real(kind=jprb), intent(out) :: a(:,:)
    real(kind=jprb), intent(in) :: scale
    integer(kind=jpim) :: i
    do i = 1, size(a, 2)
      a(1, i) = scale * noise()
    end do
    a(1, nasm0(0) + 1:nasm0(0) + 2 * nsmax + 1:2) = 0.0_jprb
  end subroutine fill

  subroutine show_spectral(name, a)
    character(len=*), intent(in) :: name
    real(kind=jprb), intent(in) :: a(:,:)
    integer(kind=jpim) :: m, n, i
    do m = 0, nsmax
      do n = m, nsmax
        i = nasm0(m) + 2 * (n - m)
        call show(name, n, 100 * m, a(1, i))
        call show(name, n, 100 * m + 1, a(1, i + 1))
      end do
    end do
  end subroutine show_spectral

  subroutine show_grid(name, a)
    character(len=*), intent(in) :: name
    real(kind=jprb), intent(in) :: a(:)
    integer(kind=jpim) :: i
    do i = 1, size(a)
      call show(name, (i - 1) / ndlon, mod(i - 1, ndlon), a(i))
    end do
  end subroutine show_grid

  subroutine show(name, row, column, value)
    character(len=*), intent(in) :: name
    integer(kind=jpim), intent(in) :: row, column
    real(kind=jprb), intent(in) :: value
    write (*, '(A,1X,I0,1X,I0,1X,Z16.16)') name, row, column, transfer(value, 1_int64)
  end subroutine show

end program driver
