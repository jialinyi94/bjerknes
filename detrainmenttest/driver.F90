! Run the convection scheme (CUMASTRN and the routines below it) on made-up tropical columns.
! Usage: driver HALF_LEVEL_PRESSURES SETS TIME_STEP OUTPUT RECORD
! A set has 100 columns with 137 levels. The levels are those of dwarf-p-cloudsc, scaled to a random surface pressure. The
! random numbers are the same in every run. A copy of CUMASTRN with one more line writes to RECORD, where it changes the
! detrainment: column, level, detrainment before, size of the change.
program driver
  use parkind1, only : jpim, jprb
  use yomcst, gas_constant => r
  use yoethf, only : tthf
  use model_physics_ecmwf_mod
  use model_physics_simplinear_mod
  use yom_ygfl
  use yomchem
  use spp_mod
  implicit none
#include "cumastrn.intfb.h"
#include "satur.intfb.h"
  integer, parameter :: dp = kind(1.0d0)
  integer(jpim), parameter :: nc = 100, nl = 137
  type(model_physics_ecmwf_type) :: ec
  type(model_physics_simplinear_type) :: sl
  type(type_gfld) :: gf
  type(tchem) :: ch
  type(tspp_config) :: sp
  type(tcst) :: cst
  type(tthf) :: thf
  real(dp) :: levels(nc,nl+1)
  real(jprb) :: ph0(nc,nl+1), dt, dx(nc) = 9.e3_jprb
  real(jprb), dimension(nc,nl) :: p, geo, t, q, u, v, lit, om, qs, lcrit, tent, tenq, tenu, tenv, tenta, tenqa, ptu, pqu, plu, &
    & plude, enth, lrain, mfu, mfd, mfude, mfdde, t0, q0, tq0, tt0, dis
  real(jprb), dimension(nc,nl+1) :: ph, gh, hq, hs, fr, fs
  real(jprb) :: pludeli(nc,nl,4), snde(nc,nl,2), cen(nc,nl,1), tenc(nc,nl,1), scav(1) = 0, gaw(nc), ca(nc), gp(nc,1), &
    & rain(nc), rsud(nc,nl,2), cape(nc), wm(nc), vd(nc)
  logical :: land(nc), cum(nc), cuml(nc), sc(nc), shcv(nc)
  integer(jpim) :: kt(nc), kb(nc), kto(nc), kbl(nc), ktl(nc), kbs(nc)
  integer :: nsets, is, i, k, un
  character(300) :: a
  call get_command_argument(1, a)
  open(10, file=a, access='stream', form='unformatted', status='old'); read(10) levels; close(10); ph0 = levels
  call get_command_argument(2, a); read(a,*) nsets
  call get_command_argument(3, a); read(a,*) dt
  call get_command_argument(4, a); open(newunit=un, file=a, access='stream', form='unformatted', status='replace')
  call get_command_argument(5, a); open(79, file=a, access='stream', form='unformatted', status='replace')
  call seedit
  do is = 1, nsets
    call columns
    t0 = t; q0 = q; tq0 = tenq; tt0 = tent
    qs = q
    write(79) real([real(jprb) :: -1, is, 0, 0], dp)
#ifdef NEWER
    call satur(thf,cst,1,nc,nc,2,nl,.false.,p,t,qs,1)
    call cumastrn(1._jprb,1._jprb,thf,cst,sl,ec,gf,ch,sp,1,nc,nc,nl,dx,.false.,.false.,land,dt,t,q,u,v,lit,om,qs,hq,hs, &
#else
    call satur(1,nc,nc,2,nl,.false.,p,t,qs,1)
    call cumastrn(sl,ec,gf,ch,sp,1,nc,nc,nl,land,dt,t,q,u,v,lit,om,qs,hq,hs, &
#endif
      & p,ph,geo,gh,gaw,ca,gp,tent,tenq,tenu,tenv,tenta,tenqa,cum,kt,kb,kto,cuml,kbl,ktl,kbs,sc,shcv,lcrit,ptu,pqu,plu, &
      & plude,pludeli,snde,enth,fr,fs,rain,lrain,rsud,mfu,mfd,mfude,mfdde,cape,wm,vd,dis,1,cen,tenc,scav)
    where (.not. cum) kt = 0
    write(un) real(kt,dp), real(cape,dp), real(ph,dp), real(q0,dp), real(tenq-tq0,dp), real(tent-tt0,dp), real(plude,dp), &
      & real(pludeli(:,:,1:2),dp), real(snde,dp), real(fr,dp), real(fs,dp), real(mfu,dp)
  end do
contains
  subroutine seedit
    integer :: n; integer,allocatable :: s(:)
    call random_seed(size=n); allocate(s(n)); s=[(7919*i+13,i=1,n)]; call random_seed(put=s)
  end subroutine
  real(jprb) function r()
    call random_number(r)
  end function
  real(jprb) function es(x)
    real(jprb),intent(in) :: x
    es=611.21_jprb*exp(17.502_jprb*(x-rtt)/(x-32.19_jprb))
  end function
  ! Below PBL the air is well mixed; above it the temperature is that of a lifted parcel, less a random difference, plus an
  ! inversion in some columns. Relative humidity is random on eight pressure levels. Vertical motion, surface fluxes and the
  ! tendencies that they cause are random too.
  subroutine columns
    real(jprb) :: ps, sst, rhs, pbl, d0, tm, g, w, z(0:8), pn(0:8), f, tp, ta, x, qb, wmax, rh, e, lh, sh, inv, pinv
    integer :: j
    pn=[0._jprb,70.e2_jprb,150.e2_jprb,250.e2_jprb,400.e2_jprb,550.e2_jprb,700.e2_jprb,850.e2_jprb,1100.e2_jprb]
    do i=1,nc
      ps=1.0e5_jprb+1.5e3_jprb*r(); ph(i,:)=ph0(i,:)*ps/ph0(i,nl+1); ph(i,1)=0; ph(i,nl+1)=ps
      sst=291+13*r(); ta=sst-.5_jprb-r(); rhs=.65_jprb+.25_jprb*r(); pbl=ps-3.e3_jprb-9.e3_jprb*r()
      d0=-1._jprb+5*r(); inv=0; if(r()<.25_jprb) inv=4*r()
      pinv=-1; if(r()<.45_jprb) then; pinv=pbl-2.e3_jprb-1.6e4_jprb*r(); inv=2+7*r(); end if
      tp=192+18*r(); x=r()
      do j=0,8; z(j)=.05_jprb+.95_jprb*r(); end do; if(r()<.4_jprb) z(2:7)=.6_jprb+.4_jprb*z(2:7)
      p(i,:)=.5_jprb*(ph(i,1:nl)+ph(i,2:nl+1))
      qb=rhs*rd/rv*es(ta)/ps
      tm=ta
      do k=nl,1,-1
        ! parcel: dry below condensation, then moist adiabat
        if(k<nl) then
          f=log(p(i,k)/p(i,k+1)); e=es(tm)
          if(p(i,k)>pbl .or. qb<rd/rv*e/(p(i,k)-e)) then
            g=rd*tm/rcpd
          else
            x=rd/rv*e/max(p(i,k)-e,1._jprb)
            g=(rd*tm+rlvtt*x)/(rcpd+rlvtt**2*x*rd/rv/(rd*tm**2)); g=min(g,rd*tm/rcpd)
          end if
          tm=max(tm+g*f,150._jprb)
        end if
        w=max(0._jprb,min(1._jprb,(pbl-p(i,k))/2.e4_jprb)); t(i,k)=tm-d0*w
        if(pinv<0.and.p(i,k)<pbl) t(i,k)=t(i,k)+inv*exp(-(pbl-p(i,k))/1.5e4_jprb)
        if(pinv>0.and.p(i,k)<pinv) t(i,k)=t(i,k)+inv*min(1._jprb,(pinv-p(i,k))/2.e3_jprb)*exp(-(pinv-p(i,k))/2.e4_jprb)
        if(t(i,k)<tp .or. p(i,k)<9.e3_jprb) t(i,k)=tp+25*max(0._jprb,log(9.e3_jprb/max(p(i,k),100._jprb)))/2
        if(k<nl) then; if(t(i,k+1)==tp) t(i,k)=max(t(i,k),tp); end if
        do j=0,7
          if(p(i,k)>=pn(j).and.p(i,k)<pn(j+1)) rh=z(j)+(z(j+1)-z(j))*(p(i,k)-pn(j))/(pn(j+1)-pn(j))
        end do
        if(pinv>0.and.p(i,k)>=pinv) rh=.75_jprb+.2_jprb*z(8)
        x=rd/rv*es(t(i,k)); if(t(i,k)<250) x=x*exp(.0095_jprb*(t(i,k)-rtt))
        q(i,k)=rh*x/max(p(i,k),x*3)
        if(p(i,k)>=pbl) q(i,k)=min(qb,.98_jprb*x/p(i,k))
        if(p(i,k)<9.e3_jprb) q(i,k)=min(q(i,k),4.e-6_jprb)
        q(i,k)=max(q(i,k),1.e-8_jprb)
      end do
      gh(i,nl+1)=0
      do k=nl,1,-1
        x=rd*t(i,k)*(1+retv*q(i,k)); gh(i,k)=gh(i,k+1)+x*log(ph(i,k+1)/max(ph(i,k),1._jprb)); geo(i,k)=gh(i,k+1)+x*log(ph(i,k+1)/p(i,k))
      end do
      wmax=.15_jprb-.9_jprb*r(); lh=40+180*r(); sh=3+30*r(); land(i)=r()<.3_jprb
      do k=1,nl
        x=p(i,k)/ps; om(i,k)=0; if(p(i,k)>1.e4_jprb) om(i,k)=wmax*sin(rpi*(p(i,k)-1.e4_jprb)/(ps-1.e4_jprb))
        u(i,k)=-5+15*(1-x)*z(0); v(i,k)=3*z(1)*(x-.5_jprb)
      end do
      do k=1,nl
        j=max(k-1,1)
        tenta(i,k)=om(i,k)*(rd*t(i,k)/(rcpd*p(i,k))-(t(i,min(k+1,nl))-t(i,j))/(p(i,min(k+1,nl))-p(i,j)))
        tenqa(i,k)=-om(i,k)*(q(i,min(k+1,nl))-q(i,j))/(p(i,min(k+1,nl))-p(i,j))
      end do
      do k=1,nl+1
        x=max(0._jprb,min(1._jprb,(ph(i,k)-pbl)/(ps-pbl))); hq(i,k)=-lh/rlvtt*x; hs(i,k)=-sh*x
      end do
      do k=1,nl
        tent(i,k)=tenta(i,k)-rg/rcpd*(hs(i,k+1)-hs(i,k))/(ph(i,k+1)-ph(i,k)); &
        & tenq(i,k)=tenqa(i,k)-rg*(hq(i,k+1)-hq(i,k))/(ph(i,k+1)-ph(i,k))
      end do
    end do
    lit=0; tenu=0; tenv=0; lcrit=4.e-4_jprb; gaw=1.e-5_jprb; ca=0; gp=0; cen=0; tenc=0; shcv=.true.
    ec%yrecumf%njkt3=nl-2
    do k=nl,2,-1
      associate(c=>ec%yrecumf)
      if(p(1,k)>350.e2_jprb)c%njkt1=k; if(p(1,k)>60.e2_jprb)c%njkt2=k; if(p(1,k)>950.e2_jprb)c%njkt3=k; if(p(1,k)>850.e2_jprb)c%njkt4=k
      if(p(1,k)>500.e2_jprb)c%njkt5=k; if(p(1,k)>700.e2_jprb)c%njkt6=k; if(p(1,k)>100.e2_jprb)c%njkt7=k; if(p(1,k)>1.e2_jprb)c%njkt8=k
      end associate
    end do
  end subroutine
end program
