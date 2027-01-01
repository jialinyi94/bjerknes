! Call the routines that couple the physics of OpenIFS to its dynamics, in the order of a time step. Written for this
! project. Usage: driver DATA_DIR OUTPUT_FILE. DATA_DIR holds the files of data.sha256, which belong to
! ecmwf-ifs/dwarf-p-cloudsc: 100 columns with 137 levels in binary64.
!
! The state is that of the data. The rates of the dynamics and of the processes are made up from the data. Variables:
! 1 u, 2 v, 3 T, 4 vapour, 5 cloudy area, 6 ozone, 7 liquid, 8 ice, 9 rain, 10 snow. The data have no wind, no
! ozone and no rain; other fields take their place. Double precision only.
program driver
  use, intrinsic :: iso_fortran_env, only : int64
  use parkind1, only : jpim, jprb
  use yomcst, only : retv
  use yoethf, only : r2es, ralvdcp, ralsdcp
  use yoecldp, only : ncldql, ncldqs
  use yomct3, only : nstep
  use yomphyder, only : state_type, dimension_type
  use geometry_mod, only : geometry
  use type_model, only : model
  implicit none
  interface
    subroutine state_increment(kdim, postate, pa_u, pa_v, pa_t, pa_o3, pa_q, pa_a, pa_ql, pa_qi, pa_qr, pa_qs, pa_tke)
      use parkind1, only : jprb
      use yomphyder, only : state_type, dimension_type
      type(dimension_type), intent(in) :: kdim
      type(state_type), intent(inout) :: postate
      real(kind=jprb), optional, target, intent(in), dimension(kdim%klon,kdim%klev) :: pa_u, pa_v, pa_t, pa_o3, pa_q, &
        & pa_a, pa_ql, pa_qi, pa_qr, pa_qs, pa_tke
    end subroutine state_increment
  end interface
  integer(kind=jpim), parameter :: nc = 100, nl = 137, nv = 10, stride = 5
  real(kind=jprb), parameter :: dt = 3600.0_jprb
  type(model) :: m
  type(geometry) :: g
  type(dimension_type) :: dims
  type(state_type) :: old, total, now
  real(kind=jprb), dimension(nc,nl,nv) :: x, y, dyn, vdf, rad, sat, conv, saved, departure, change
  real(kind=jprb) :: p(nc,nl), ph(nc,nl+1), psave(nc,nl,3), gsave(nc,nl,3), gdyn(nc,nl,7), extra(nc,nl,1), &
    & pdep(nc,nl,3), gdep(nc,nl,3)
  integer(kind=jpim) :: i, k, n, u
  character(len=512) :: dir, path
  character(len=1) :: tag

  call get_command_argument(1, dir)
  call get_command_argument(2, path)
  call get('PAPH', ph)
  p = field('PAP')
  dims = dimension_type(1, nc, nc, nl)
  g%yrdim%nproma = nc
  g%yrdimv%nflevg = nl; g%yrdimv%nflsa = 1; g%yrdimv%nflen = nl
  associate (y => m%yrml_gconf%ygfl)
    ! Fields 1 to 7 are variables 4 to 10.
    do i = 1, 7
      y%ycomp(i)%mp1 = i; y%ycomp(i)%mp9_ph = i
      y%ycomp(i)%lphy = i <= 3; y%ycomp(i)%mpslp = min(i, 3)
    end do
    y%yq = y%ycomp(1); y%ya = y%ycomp(2); y%yo3 = y%ycomp(3)
    y%yl = y%ycomp(4); y%yi = y%ycomp(5); y%yr = y%ycomp(6); y%ys = y%ycomp(7)
  end associate
  m%yrml_phy_mf%yrphy2%tsphy = dt
  allocate(m%yrml_phy_g%yrslphy%rslwx(nl))
  m%yrml_phy_ec%yrecldp%rssicefactor = min(dt / m%yrml_phy_ec%yrecldp%rkooptau, 1.0_jprb)
  do k = nl, 2, -1
    if (p(1,k) > 100.0_jprb) m%yrml_phy_ec%yrecldp%ncldtop = k
  end do

  open(newunit=u, file=path, action='write', status='replace')
  call put('const', 0, 0, retv); call put('const', 1, 0, r2es); call put('const', 2, 0, ralvdcp)
  call put('const', 3, 0, ralsdcp); call put('const', 4, 0, m%yrml_phy_ec%yrecldp%rssicefactor)
  call put('const', 5, 0, dt); call put('const', 6, 0, real(m%yrml_phy_ec%yrecldp%ncldtop, jprb))
  do i = 1, nc, stride
    do k = 1, nl
      call put('p', k - 1, i, p(i,k))
    end do
  end do

  ! Time steps: 1 is the first of a forecast; 2 and 3 use the slow rates saved in the step before. Step 1 must not use
  ! what is saved, so this is not zero. In 3 the weight is not the default, 1/2, which would hide that the two weights
  ! are exchanged. The air is moister, and the highest layers are cold enough for supersaturation: SLTEND must leave it
  ! in the layers above NCLDTOP.
  saved = 1.0e-5_jprb
  do n = 1, 3
    write(tag, '(i1)') n
    nstep = n - 1
    m%yrml_phy_g%yrslphy%rslwx = merge(0.75_jprb, 0.5_jprb, n == 3)
    call put('weight', n, 0, m%yrml_phy_g%yrslphy%rslwx(1))
    call state_of_data(x)
    if (n == 3) then
      x(:,:,4) = 1.5_jprb * x(:,:,4)
      x(:,:m%yrml_phy_ec%yrecldp%ncldtop+3,3) = 165.0_jprb
    end if
    call rates_of_data
    ! The buffers that the dynamics interpolates are zero before the physics is added. Here the departure point is the
    ! arrival point of the step before.
    pdep = 0.0_jprb; gdep = 0.0_jprb
    call put2('slow'//tag, saved)
    call gpaddslphy(g, m%yrml_phy_g%yrslphy, m%yrml_gconf%ygfl, n == 1, 1, nc, dt, saved(:,:,1:3), saved(:,:,4:6), &
      & pdep(:,:,1), pdep(:,:,2), pdep(:,:,3), gdep)
    departure = 0.0_jprb
    departure(:,:,1:3) = pdep; departure(:,:,4:6) = gdep
    call put2('dep'//tag, departure)
    ! What the dynamics gives for the end of the step.
    y = x + dt * dyn
    call put2('old'//tag, x); call put2('new'//tag, y)
    call gpmktend(g, m%yrml_gconf%ygfl, 1, nc, dt, y(:,:,1), y(:,:,2), y(:,:,3), y(:,:,4:), x(:,:,1), &
      & x(:,:,2), x(:,:,3), x(:,:,4:), gdyn)
    dyn = y
    call put2('dyn'//tag, dyn)
    call to_state(x, old); call to_state(dyn, total); call to_state(x, now)
    call process(rad, 'rad'); call process(vdf, 'vdf'); call process(conv, 'con'); call process(sat, 'sat')
    call from_state(total, y)
    call put2('all'//tag, y)
    call state_update(m%yrml_phy_mf%yrphy2, dims, old, total, now)
    call from_state(now, change)
    call put2('now'//tag, change)
    extra = 0.0_jprb
    call sltend_arrays
    call process(change, 'ten')
    call from_state(total, y)
    call put2('sum'//tag, y)
    saved = 0.0_jprb
    saved(:,:,1:3) = psave; saved(:,:,4:6) = gsave
    call put2('sav'//tag, saved)
  end do
  close(u)

contains

  subroutine process(rate, name)
    real(kind=jprb), intent(in) :: rate(nc,nl,nv)
    character(len=*), intent(in) :: name
    call put2(name//tag, rate)
    call state_increment(dims, total, pa_u=rate(:,:,1), pa_v=rate(:,:,2), pa_t=rate(:,:,3), pa_q=rate(:,:,4), &
      & pa_a=rate(:,:,5), pa_o3=rate(:,:,6), pa_ql=rate(:,:,7), pa_qi=rate(:,:,8), pa_qr=rate(:,:,9), &
      & pa_qs=rate(:,:,10))
  end subroutine process

  ! The state before the time step is x, the rates of the dynamics are dyn, and so on. Arrays with five species have
  ! liquid, ice, rain and snow first.
  subroutine sltend_arrays
    real(kind=jprb), dimension(nc,nl,5) :: xc, dync, totc, satc, outc
    xc = 0.0_jprb; dync = 0.0_jprb; totc = 0.0_jprb; satc = 0.0_jprb; outc = 0.0_jprb
    xc(:,:,1:4) = x(:,:,7:10); dync(:,:,1:4) = dyn(:,:,7:10); totc(:,:,1:4) = y(:,:,7:10); satc(:,:,1:4) = sat(:,:,7:10)
    call sltend(m, 1, nc, nc, nl, 3, x(:,:,3), x(:,:,4), x(:,:,5), xc, p, ph, dyn(:,:,1), dyn(:,:,2), dyn(:,:,3), &
      & dyn(:,:,4), dyn(:,:,6), dyn(:,:,5), dync, y(:,:,1), y(:,:,2), y(:,:,3), y(:,:,4), y(:,:,6), y(:,:,5), totc, &
      & change(:,:,1), change(:,:,2), change(:,:,3), change(:,:,4), change(:,:,6), change(:,:,5), outc, &
      & departure(:,:,1), departure(:,:,2), departure(:,:,3), departure(:,:,4:6), vdf(:,:,1), &
      & vdf(:,:,2), vdf(:,:,3), vdf(:,:,4), vdf(:,:,5), sat(:,:,3), sat(:,:,4), sat(:,:,5), satc, psave, gsave, &
      & extra, 1)
    change(:,:,7:10) = outc(:,:,1:4)
  end subroutine sltend_arrays

  subroutine state_of_data(s)
    real(kind=jprb), intent(out) :: s(nc,nl,nv)
    real(kind=jprb) :: clv(nc,nl,5)
    call get('PCLV', clv)
    s(:,:,1) = 10.0_jprb * field('PVERVEL'); s(:,:,2) = field('PAP') / 1.0e4_jprb
    s(:,:,3) = field('PT'); s(:,:,4) = field('PQ'); s(:,:,5) = field('PA'); s(:,:,6) = 1.0e-3_jprb * field('PQ')
    s(:,:,7:10) = clv(:,:,1:4)
    s(:,:,9) = 0.5_jprb * s(:,:,10)
  end subroutine state_of_data

  ! All rates of the data together are shared out among the dynamics and four processes. Of the saturation adjustment
  ! there are no rates of wind, ozone, rain and snow, and SLTEND does not see the turbulence of ozone,
  ! liquid and the like.
  subroutine rates_of_data
    real(kind=jprb) :: cld(nc,nl,5)
    real(kind=jprb) :: r(nc,nl,nv), heating(nc,nl)
    integer(kind=jpim) :: i, k
    call get('TENDENCY_TMP_CLD', cld)
    r(:,:,1) = field('PVERVEL') / 1.0e3_jprb; r(:,:,2) = field('PHRLW'); r(:,:,3) = field('TENDENCY_TMP_T')
    r(:,:,4) = field('TENDENCY_TMP_Q'); r(:,:,5) = field('TENDENCY_TMP_A')
    r(:,:,6) = 1.0e-3_jprb * field('TENDENCY_TMP_Q')
    r(:,:,7:10) = cld(:,:,1:4)
    r(:,:,9) = 0.3_jprb * r(:,:,7)
    heating = field('PHRSW') + field('PHRLW')
    do k = 1, nl
      do i = 1, nc
        dyn(i,k,:) = r(i,k,:) * (0.5_jprb + 0.1_jprb * mod(i + k, 3))
        vdf(i,k,:) = r(i,k,:) * (0.3_jprb - 0.1_jprb * mod(i + 2 * k, 5))
        rad(i,k,:) = 0.0_jprb
        rad(i,k,3) = heating(i,k) * n
        conv(i,k,:) = r(i,k,:) * (0.1_jprb * n + 0.07_jprb * mod(i + k, 4))
        sat(i,k,:) = r(i,k,:) * (0.2_jprb - 0.03_jprb * mod(k, 7))
      end do
    end do
    vdf(:,:,6:) = 0.0_jprb
    sat(:,:,1:2) = 0.0_jprb; sat(:,:,6) = 0.0_jprb; sat(:,:,9:10) = 0.0_jprb
  end subroutine rates_of_data

  subroutine to_state(s, z)
    real(kind=jprb), intent(in) :: s(nc,nl,nv)
    type(state_type), intent(inout) :: z
    z%u = s(:,:,1); z%v = s(:,:,2); z%t = s(:,:,3); z%q = s(:,:,4); z%a = s(:,:,5); z%o3 = s(:,:,6)
    if (.not. allocated(z%cld)) allocate(z%cld(nc,nl,5))
    z%cld = 0.0_jprb
    z%cld(:,:,ncldql:ncldqs) = s(:,:,7:10)
  end subroutine to_state

  subroutine from_state(z, s)
    type(state_type), intent(in) :: z
    real(kind=jprb), intent(out) :: s(nc,nl,nv)
    s(:,:,1) = z%u; s(:,:,2) = z%v; s(:,:,3) = z%t; s(:,:,4) = z%q; s(:,:,5) = z%a; s(:,:,6) = z%o3
    s(:,:,7:10) = z%cld(:,:,ncldql:ncldqs)
  end subroutine from_state

  subroutine get(name, a)
    character(len=*), intent(in) :: name
    real(kind=jprb), intent(out) :: a(..)
    integer :: w
    open(newunit=w, file=trim(dir)//'/input_'//name//'.dat', access='stream', form='unformatted', action='read', &
      & status='old')
    select rank (a)
    rank (2)
      read(w) a
    rank (3)
      read(w) a
    end select
    close(w)
  end subroutine get

  function field(name) result(a)
    character(len=*), intent(in) :: name
    real(kind=jprb) :: a(nc,nl)
    call get(name, a)
  end function field

  subroutine put(name, k, c, a)
    character(len=*), intent(in) :: name
    integer(kind=jpim), intent(in) :: k, c
    real(kind=jprb), intent(in) :: a
    write(u, '(a,2(1x,i0),1x,z16.16)') name, k, c, transfer(a, 0_int64)
  end subroutine put

  ! Every fifth column. The name ends with the variable, from a to j.
  subroutine put2(name, a)
    character(len=*), intent(in) :: name
    real(kind=jprb), intent(in) :: a(nc,nl,nv)
    integer(kind=jpim) :: i, k, v
    do v = 1, nv
      do i = 1, nc, stride
        do k = 1, nl
          call put(name//achar(96 + v), k - 1, i, a(i,k,v))
        end do
      end do
    end do
  end subroutine put2
end program driver
