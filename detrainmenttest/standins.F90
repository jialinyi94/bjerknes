! Stand-ins for the modules of OpenIFS that CUMASTRN and the routines below it use, with only what they read. The values are
! those of SUCST, SUPHEC, SUCUMF, SUPHLI and SUCLDP for the Earth with the default settings; stochastic physics,
! chemistry and tracers are off. The types TCST and TTHF are for the main branch.
module yomhook
  use parkind1, only : jprd
  integer, parameter :: jphook = jprd
  logical, parameter :: lhook = .false.
contains
  subroutine dr_hook(n, s, h)
    character(len=*) :: n
    integer :: s
    real(jphook) :: h
  end subroutine
end module
module yomcst
  use parkind1, only : jprb
  real(jprb), parameter :: rkbol=1.380658e-23_jprb, rnavo=6.0221367e+23_jprb, r=rnavo*rkbol, rmd=28.9644_jprb, rmv=18.0153_jprb, &
   & rd=1000._jprb*r/rmd, rv=1000._jprb*r/rmv, rcpd=3.5_jprb*rd, retv=rv/rd-1._jprb, rtt=273.16_jprb, rlvtt=2.5008e6_jprb, &
   & rlstt=2.8345e6_jprb, rlmlt=rlstt-rlvtt, rg=9.80665_jprb, ra=6371229._jprb, rpi=3.14159265358979323846_jprb
  type tcst
    real(jprb) :: rkbol=rkbol
    real(jprb) :: rnavo=rnavo
    real(jprb) :: r=r
    real(jprb) :: rmd=rmd
    real(jprb) :: rmv=rmv
    real(jprb) :: rd=rd
    real(jprb) :: rv=rv
    real(jprb) :: rcpd=rcpd
    real(jprb) :: retv=retv
    real(jprb) :: rtt=rtt
    real(jprb) :: rlvtt=rlvtt
    real(jprb) :: rlstt=rlstt
    real(jprb) :: rlmlt=rlmlt
    real(jprb) :: rg=rg
    real(jprb) :: ra=ra
    real(jprb) :: rpi=rpi
  end type
end module
module yoethf
  use parkind1, only : jprb
  use yomcst
  real(jprb), parameter :: r2es=611.21_jprb*rd/rv, r3les=17.502_jprb, r3ies=22.587_jprb, r4les=32.19_jprb, r4ies=-0.7_jprb, &
   & r5les=r3les*(rtt-r4les), r5ies=r3ies*(rtt-r4ies), r5alvcp=r5les*rlvtt/rcpd, r5alscp=r5ies*rlstt/rcpd, ralvdcp=rlvtt/rcpd, &
   & ralsdcp=rlstt/rcpd, ralfdcp=rlmlt/rcpd, rtwat=rtt, rtice=rtt-23._jprb, rticecu=rtt-38._jprb, rtbercu=rtt-5._jprb, &
   & rtwat_rtice_r=1._jprb/(rtwat-rtice), rtwat_rticecu_r=1._jprb/(rtwat-rticecu), rkoop1=2.583_jprb, rkoop2=0.48116e-2_jprb
  type tthf
    real(jprb) :: r2es=r2es
    real(jprb) :: r3les=r3les
    real(jprb) :: r3ies=r3ies
    real(jprb) :: r4les=r4les
    real(jprb) :: r4ies=r4ies
    real(jprb) :: r5les=r5les
    real(jprb) :: r5ies=r5ies
    real(jprb) :: r5alvcp=r5alvcp
    real(jprb) :: r5alscp=r5alscp
    real(jprb) :: ralvdcp=ralvdcp
    real(jprb) :: ralsdcp=ralsdcp
    real(jprb) :: ralfdcp=ralfdcp
    real(jprb) :: rtwat=rtwat
    real(jprb) :: rtice=rtice
    real(jprb) :: rticecu=rticecu
    real(jprb) :: rtbercu=rtbercu
    real(jprb) :: rtwat_rtice_r=rtwat_rtice_r
    real(jprb) :: rtwat_rticecu_r=rtwat_rticecu_r
    real(jprb) :: rkoop1=rkoop1
    real(jprb) :: rkoop2=rkoop2
  end type
end module
module parphy
  use parkind1, only : jprb
  real(jprb), parameter :: rkap=0.4_jprb
end module
module yomdyncore
  use parkind1, only : jprb
  real(jprb), parameter :: rplrg=1._jprb, rpldare=1._jprb
end module
module yom_ygfl
  type type_gfld
    integer :: nactaero=0
  end type
end module
module yomchem
  type tchem
    logical :: lchem_light=.false.
  end type
end module
module yoephli
  use parkind1, only : jprb
  use yoethf, only : rtice, rtwat
  type tephli
    logical :: lphylin=.false.
    real(jprb) :: rlptrc=rtice+(rtwat-rtice)/1.4142135623730951_jprb, rlpal1=0.15_jprb, rlpal2=20._jprb
  end type
end module
module yophnc
  type tphnc
    logical :: lencld2=.false., lepcld2=.false.
  end type
end module
module yomcumfs
  type tcumfs
    logical :: lecumfs=.false.
  end type
end module
module yoecumf2
  use parkind1, only : jprb
  type tecumf2
    real(jprb) :: rmfcmin2=1.e-8_jprb, rmfsolct2=1._jprb
  end type
end module
module yoephy
  type tephy
    logical :: lepcld=.true., lmftrac=.false., lmfscav=.false., lelight=.false.
  end type
end module
module yoecldp
  use parkind1, only : jprb
  type tecldp
    real(jprb) :: rlmin=1.e-8_jprb
    logical :: laerliqautocp=.false., laerliqautocpb=.false.
  end type
end module
module yoecumf
  use parkind1, only : jprb
  use yomcst, only : rg
  type tecumf
    real(jprb) :: entrorg=1.75e-3_jprb, entshalp=2._jprb, entstpc1=.8_jprb, entstpc2=2.e-4_jprb, entstpc3=3._jprb, entrdd=3.e-4_jprb, &
     & detrpen=.75e-4_jprb, rmfcfl=3._jprb, rmflia=2._jprb, rmfsoluv=1._jprb, rmfsoltq=1._jprb, rmfsolct=1._jprb, rmfsolrhs=0._jprb, &
     & rmfadvw=0._jprb, rmfadvwdd=0._jprb, rmfcmin=1.e-8_jprb, rmfdeps=.3_jprb, rdepths=2.e4_jprb, rprcon=1.4e-3_jprb, rtaua=1._jprb, &
     & rcapdcycl=2._jprb, rcapqadv=.8_jprb, rmincape=.05_jprb, rcpecons=5.44e-4_jprb/rg, rcvrfactor=5.09e-3_jprb, rcucov=.05_jprb, &
     & rtaumel=5._jprb*3.6e3_jprb*.66_jprb, rhebc=.92_jprb, ruvper=.3_jprb, rbase0=25.e3_jprb, rmincin=-1000._jprb, entr_rh=1._jprb, rxmin=4._jprb, rtaulim=1.2_jprb, rtaufac=30._jprb
    logical :: lmfpen=.true., lmfscv=.true., lmfmid=.true., lmfdd=.true., lmfdudv=.true., lmfdsnow=.true., lmfwetb=.true., &
     & lmfglac=.true., lscvliq=.true., lmfenthcons=.false., lmfuvdis=.true., lmfsmooth=.false., lmfwstar=.false., lmfcuca=.false., lmfprofp=.false., &
     & lnewtau=.false.
    integer :: njkt1=2, njkt2=2, njkt3=2, njkt4=2, njkt5=2, njkt6=2, njkt7=2, njkt8=2
  end type
end module
module spp_gen_mod
  use parkind1, only : jprb
  integer, parameter :: jpmxscales=2
  type spp_pert
    integer :: mp=1, nrf=1
    logical :: lp=.false.
    real(jprb) :: mu(4)=0, xmag(4)=0, xmax(4)=0
#ifdef NEWER
    real(jprb) :: sdev(jpmxscales)=0
#else
    real(jprb) :: sdev=0
#endif
  end type
  type spp_model
    integer :: nrftotal=1
    type(spp_pert) :: pn(2)
  end type
end module
module spp_mod
  use spp_gen_mod
  type spp_pointers
    integer :: cududv=0, cududvs=0, detrpen=0, entrorg=0, entshalp=0, entstpc1=0, rprcon=0, rtau=0
  end type
  type tspp_config
    logical :: lspp=.false.
    type(spp_model) :: sm
    type(spp_pointers) :: pptr
  end type
end module
module yompertpar
  use parkind1, only : jprb
  logical, parameter :: lpertpar=.false., lpert_cuduv=.false.
  real(jprb), parameter :: cudu_mod=0._jprb, cudv_mod=0._jprb
end module
module model_physics_ecmwf_mod
  use yoecumf
  use yoephy
  use yoecldp
  type model_physics_ecmwf_type
    type(tecumf) :: yrecumf
    type(tephy) :: yrephy
    type(tecldp) :: yrecldp
  end type
end module
module model_physics_simplinear_mod
  use yoephli
  use yophnc
  use yomcumfs
  use yoecumf2
  type model_physics_simplinear_type
    type(tephli) :: yrephli
    type(tphnc) :: yrphnc
    type(tcumfs) :: yrcumfs
    type(tecumf2) :: yrecumf2
  end type
end module
subroutine abor1(c)
  character(len=*) :: c
  print *, c
  stop 9
end subroutine
