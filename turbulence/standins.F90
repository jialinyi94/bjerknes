! Stand-ins for modules of OpenIFS that the turbulence scheme uses, with the default values. Written for this project.
module yomdyncore
  use parkind1, only : jprb
  implicit none
  real(kind=jprb) :: rplrg = 1.0_jprb, rpldare = 1.0_jprb
end module yomdyncore

module parphy
  use parkind1, only : jprb
  implicit none
  real(kind=jprb), parameter :: rkap = 0.4_jprb, repdu2 = (0.1_jprb)**2
end module parphy

! Values from suvdf.F90.
module yoevdf
  use parkind1, only : jprb
  implicit none
  type tvdf
    real(kind=jprb) :: rtofdalpha = 24._jprb, reisthsc = 5.0_jprb
  end type tvdf
end module yoevdf

! Values from suvdfs.F90. VDFEXCU uses only the one for unstable air.
module yoevdfs
  use parkind1, only : jprb
  implicit none
  real(kind=jprb), parameter :: rchba = 1, rchbb = 2.0_jprb / 3, rchbc = 5, rchbd = 0.35_jprb, rchb23a = 2.0_jprb / 3, &
    & rchbbcd = rchbb * rchbc / rchbd, rchbcd = rchbc / rchbd, rcheta = 5, rchetb = 4, rcdhalf = 16, &
    & rcdhpi2 = 1.5707963267948966_jprb
end module yoevdfs

! Values from sugwd.F90.
module yoegwd
  use parkind1, only : jpim
  implicit none
  type tegwd
    logical :: lrdiff_strato = .false.
    integer(kind=jpim) :: ndiff_strato = 5
  end type tegwd
end module yoegwd

module yommcc
  implicit none
  type tmcc
    logical :: lnemolimthk = .false.
  end type tmcc
end module yommcc

module yomrip
  use parkind1, only : jprb
  implicit none
  type trip
    real(kind=jprb) :: tstep = 3600.0_jprb
  end type trip
end module yomrip

! CUININ calls this one only if LPHYLIN is set, and VDFHGHTN the other one only if LLEIS is.
subroutine cuadjtqs
  implicit none
  error stop 'cuadjtqs: not used in the comparisons'
end subroutine cuadjtqs

subroutine vdfeis
  implicit none
  error stop 'vdfeis: not used in the comparisons'
end subroutine vdfeis

! Stands for the energy balance of the surface. It takes the fluxes from the values of the lowest layer that VDFDIFH
! would find without them, and then the values of that layer from the fluxes. The real routine does both at once.
subroutine surfseb(ydsurf, kidia, kfdia, klon, ktiles, ktvl, ktvh, ptmst, psskm1m, ptskm1m, pqskm1m, pdqsdt, prhochu, prhocqu, &
    & palphal, palphas, pssrfl, pfrti, ptsrf, plamsk, psnm, prsn, phlice, pslrfl, ptskrad, pemis, pasl, pbsl, paql, pbql, &
    & pthkice, psntice, pjs, pjq, pssk, ptsk, pssh, pslh, pstr, pg0, psl, pql, lnemolimthk)
  use, intrinsic :: iso_c_binding, only : c_ptr
  use parkind1, only : jpim, jprb
  implicit none
  type(c_ptr), intent(in) :: ydsurf
  integer(kind=jpim), intent(in) :: kidia, kfdia, klon, ktiles, ktvl(klon), ktvh(klon)
  real(kind=jprb), intent(in) :: ptmst
  real(kind=jprb), dimension(:,:), intent(in) :: psskm1m, ptskm1m, pqskm1m, pdqsdt, prhochu, prhocqu, palphal, palphas, &
    & pssrfl, pfrti, ptsrf, plamsk
  real(kind=jprb), dimension(:), intent(in) :: pslrfl, ptskrad, pemis, pasl, pbsl, paql, pbql, phlice, pthkice, psntice, &
    & psnm, prsn
  real(kind=jprb), dimension(:,:), intent(out) :: pjs, pjq, pssk, ptsk, pssh, pslh, pstr, pg0
  real(kind=jprb), dimension(:), intent(out) :: psl, pql
  logical, intent(in) :: lnemolimthk
  integer(kind=jpim) :: i
  do i = kidia, kfdia
    pjs(i,:) = prhochu(i,:) * (pbsl(i) - psskm1m(i,:))
    pjq(i,:) = prhocqu(i,:) * (palphal(i,:) * pbql(i) - palphas(i,:) * pqskm1m(i,:))
    pssk(i,:) = psskm1m(i,:)
    ptsk(i,:) = ptskm1m(i,:) + 0.01_jprb * pjs(i,:)
    pssh(i,:) = pjs(i,:)
    pslh(i,:) = 2.5e6_jprb * pjq(i,:)
    pstr(i,:) = pslrfl(i)
    pg0(i,:) = plamsk(i,:) * (ptsk(i,:) - ptsrf(i,:))
    psl(i) = pasl(i) * sum(pfrti(i,:) * pjs(i,:)) + pbsl(i)
    pql(i) = paql(i) * sum(pfrti(i,:) * pjq(i,:)) + pbql(i)
  end do
end subroutine surfseb

! Gives the least friction velocity, as suvexc_mod.F90 sets it. VDFDPBL asks for it and does not use it.
subroutine surf_inq(ydsurf, prepust)
  use, intrinsic :: iso_c_binding, only : c_ptr
  use parkind1, only : jprb
  implicit none
  type(c_ptr), intent(in) :: ydsurf
  real(kind=jprb), optional, intent(out) :: prepust
  if (present(prepust)) prepust = 0.0001_jprb
end subroutine surf_inq
