module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Strength of turbulent mixing

`VDFEXCU` (`arpifs/phys_ec/vdfexcu.F90`, CY48R1.1) computes how strongly turbulence mixes two neighbouring layers:
`mix` in `WindDiffusion.lean` for the wind, and the same for heat and water. These are empirical formulas. Nothing
here says that they are right.

Each level between two layers gets one of three values.
* `localStrength`: from the change of the wind between the two layers and their Richardson number `R`, which is
  positive in stable air.
* Below the top of a mixed layer, `surfaceStrength`, and in stratocumulus the sum with `cloudStrength`, which comes
  from the cooling of the cloud top.
* At the top of a mixed layer, `topStrength`.

The last two replace the local value, also where they are smaller. The program uses them only if the top is at least
two levels above the ground.

What is proved:
* `localStrength_nonneg`, `surfaceStrength_nonneg`, `cloudStrength_nonneg`, `topStrength_nonneg`,
  `mixingCoefficient_nonneg`: **no formula gives a negative value.** The theorems of `WindDiffusion.lean` assume this,
  there also for the lowest level, which comes from the scheme for the ground. In a mixed layer it needs a flux of
  buoyancy from the ground that goes up. `VDFHGHTN` and `VDFMAIN` set a mixed layer only then.
* `stableH_le_stableM`, `unstableM_le_unstableH`, `surfaceStrength_le`: stable air mixes heat at most as much as the
  wind, unstable air and a mixed layer at least as much.
* `localStrength_tendsto`: **the local formula jumps at `R = 0`.** The factors on both sides agree there, but the
  mixing lengths do not. The theorem gives the size of the jump, and `mixingLength_lt_iff` its direction. The longest
  length is 150 m in unstable air. In stable air it is 30 m above the boundary layer, so the mixing falls there. In a
  stable boundary layer higher than 1500 m it is more than 150 m, and the mixing rises.

The height of the boundary layer in stable air is that of `BoundaryLayerHeight.lean`, but it is zero if the search
finds nothing, and the program looks for it only if the flux of buoyancy from the ground goes down. By default the
program does not perturb the constants at random (`LSPP`), does not reduce the mixing in the stratosphere
(`LRDIFF_STRATO`), and the planet has the size of the Earth (`RPLRG` and `RPLDARE` are 1). These options are left out.
The arithmetic is exact.
-/

@[expose] public section

namespace Bjerknes.Physics

open Filter Real Topology

/-! ### Where the mixing depends on the two layers alone -/

/-- `ZDUDZ`: the change of the wind with height, for the differences `du` and `dv` of the wind and `dφ` of the
geopotential between two layers. `least` is `REPDU2`. -/
noncomputable def shearRate (g least du dv dφ : ℝ) : ℝ := √(max least (du ^ 2 + dv ^ 2)) / dφ * g

/-- `ZKLEN2`: the mixing length at the height `z`, which is `κ * z` near the ground and `l` high up. -/
noncomputable def mixingLength (κ z l : ℝ) : ℝ := κ * z * l / (κ * z + l)

/-- `ZKLENT` in stable air at the height `z`, where `h` is the height of the boundary layer. -/
noncomputable def stableLength (h z : ℝ) : ℝ := if z ≤ h then min 300 (max 30 (0.1 * h)) else 30

/-- `ZIFLTGM`: the factor for the wind in stable air with the Richardson number `R`. -/
noncomputable def stableM (R : ℝ) : ℝ := 1 / (1 + 10 * R / √(1 + R))

/-- `ZIFLTGH`: the factor for heat and water. -/
noncomputable def stableH (R : ℝ) : ℝ := 1 / (1 + 10 * R * √(1 + R))

/-- `PHIMU` and `PHIHU`. -/
noncomputable def phiM (R : ℝ) : ℝ := 1 / √(√(1 - 16 * R))

noncomputable def phiH (R : ℝ) : ℝ := 1 / √(1 - 16 * R)

/-- `ZIFMOM` and `ZIFMOH`: the same factors in unstable air. -/
noncomputable def unstableM (R : ℝ) : ℝ := 1 / phiM R ^ 2

noncomputable def unstableH (R : ℝ) : ℝ := 1 / (phiM R * phiH R)

/-- The diffusivity between two layers from their shear `S` and their Richardson number `R`. `z` is the height between
them plus the roughness length of the ground, `z'` the height of the upper layer and `h` that of the boundary layer.
`F` and `F'` are the factors in stable and unstable air, and `Λ` is `RLAM`. -/
noncomputable def localStrength (F F' : ℝ → ℝ) (κ Λ h S R z z' : ℝ) : ℝ :=
  if 0 < R then S * mixingLength κ z (stableLength h z') ^ 2 * F R else S * mixingLength κ z Λ ^ 2 * F' R

theorem stableM_pos {R : ℝ} (hR : 0 ≤ R) : 0 < stableM R := by unfold stableM; positivity

theorem stableH_pos {R : ℝ} (hR : 0 ≤ R) : 0 < stableH R := by unfold stableH; positivity

/-- **In stable air heat is mixed less than the wind**, and both less than without stability. -/
theorem stableH_le_stableM {R : ℝ} (hR : 0 ≤ R) : stableH R ≤ stableM R := by
  have h₁ : 1 ≤ √(1 + R) := one_le_sqrt.2 (by linarith)
  have h₂ : 10 * R / √(1 + R) ≤ 10 * R * √(1 + R) :=
    (div_le_self (by positivity) h₁).trans (le_mul_of_one_le_right (by positivity) h₁)
  unfold stableH stableM
  gcongr

theorem stableM_le_one {R : ℝ} (hR : 0 ≤ R) : stableM R ≤ 1 := by
  unfold stableM
  exact div_le_one_of_le₀ (le_add_of_nonneg_right (by positivity)) (by positivity)

theorem unstableM_eq {R : ℝ} (hR : R ≤ 0) : unstableM R = √(1 - 16 * R) := by
  have : 0 < √(1 - 16 * R) := sqrt_pos.2 (by linarith)
  rw [unstableM, phiM, div_pow, sq_sqrt this.le]
  simp

theorem unstableH_eq {R : ℝ} (hR : R ≤ 0) : unstableH R = √(1 - 16 * R) * √(√(1 - 16 * R)) := by
  have : 0 < √(1 - 16 * R) := sqrt_pos.2 (by linarith)
  have h' : 0 < √(√(1 - 16 * R)) := sqrt_pos.2 this
  rw [unstableH, phiM, phiH]
  field_simp

/-- **In unstable air it is the other way round.** -/
theorem one_le_unstableM {R : ℝ} (hR : R ≤ 0) : 1 ≤ unstableM R := by
  rw [unstableM_eq hR]
  exact one_le_sqrt.2 (by linarith)

theorem unstableM_le_unstableH {R : ℝ} (hR : R ≤ 0) : unstableM R ≤ unstableH R := by
  have h := one_le_unstableM hR
  rw [unstableM_eq hR] at h
  rw [unstableM_eq hR, unstableH_eq hR]
  exact le_mul_of_one_le_right (by positivity) (one_le_sqrt.2 h)

theorem mixingLength_pos {κ z l : ℝ} (hκ : 0 < κ) (hz : 0 < z) (hl : 0 < l) : 0 < mixingLength κ z l := by
  unfold mixingLength; positivity

/-- The mixing length is less than both `κ * z` and `l`. -/
theorem mixingLength_lt {κ z l : ℝ} (hκ : 0 < κ) (hz : 0 < z) (hl : 0 < l) :
    mixingLength κ z l < min (κ * z) l := by
  have : 0 < κ * z := by positivity
  rw [mixingLength, lt_min_iff, div_lt_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  constructor <;> nlinarith [mul_pos this hl, mul_pos this this, mul_pos hl hl]

theorem stableLength_mem (h z : ℝ) : 30 ≤ stableLength h z ∧ stableLength h z ≤ 300 := by
  unfold stableLength
  split_ifs
  · exact ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩
  · norm_num

theorem localStrength_nonneg {F F' : ℝ → ℝ} {κ Λ h S R z z' : ℝ} (hS : 0 ≤ S) (hF : ∀ R, 0 ≤ R → 0 ≤ F R)
    (hF' : ∀ R ≤ 0, 0 ≤ F' R) : 0 ≤ localStrength F F' κ Λ h S R z z' := by
  unfold localStrength
  split_ifs with hR
  · have := hF R hR.le; positivity
  · have := hF' R (not_lt.1 hR); positivity

/-- A longer limit gives a longer mixing length, and only a longer one does. -/
theorem mixingLength_lt_iff {κ z l l' : ℝ} (hκ : 0 < κ) (hz : 0 < z) (hl : 0 < l) (hl' : 0 < l') :
    mixingLength κ z l < mixingLength κ z l' ↔ l < l' := by
  have : 0 < κ * z := by positivity
  rw [mixingLength, mixingLength, div_lt_div_iff₀ (by positivity) (by positivity),
    show κ * z * l * (κ * z + l') = κ * z * (κ * z) * l + κ * z * l * l' by ring,
    show κ * z * l' * (κ * z + l) = κ * z * (κ * z) * l' + κ * z * l * l' by ring, add_lt_add_iff_right,
    mul_lt_mul_iff_right₀ (by positivity)]

theorem stableM_tendsto : Tendsto stableM (𝓝[>] 0) (𝓝 1) := by
  have : ContinuousAt stableM 0 := by
    unfold stableM
    fun_prop (disch := norm_num)
  simpa [stableM] using this.tendsto.mono_left nhdsWithin_le_nhds

theorem stableH_tendsto : Tendsto stableH (𝓝[>] 0) (𝓝 1) := by
  have : ContinuousAt stableH 0 := by
    unfold stableH
    fun_prop (disch := norm_num)
  simpa [stableH] using this.tendsto.mono_left nhdsWithin_le_nhds

/-- **The diffusivity jumps where the air becomes stable.** When `R` falls to zero in stable air, the diffusivity tends
to this multiple of its value for `R = 0`. -/
theorem localStrength_tendsto {F F' : ℝ → ℝ} {κ Λ h S z z' : ℝ} (hκ : 0 < κ) (hz : 0 < z) (hΛ : 0 < Λ)
    (hF : Tendsto F (𝓝[>] 0) (𝓝 1)) (hF' : F' 0 = 1) :
    Tendsto (fun R ↦ localStrength F F' κ Λ h S R z z') (𝓝[>] 0)
      (𝓝 ((mixingLength κ z (stableLength h z') / mixingLength κ z Λ) ^ 2 * localStrength F F' κ Λ h S 0 z z')) := by
  have h₀ := (mixingLength_pos hκ hz hΛ).ne'
  have h₁ : (mixingLength κ z (stableLength h z') / mixingLength κ z Λ) ^ 2 * localStrength F F' κ Λ h S 0 z z' =
      S * mixingLength κ z (stableLength h z') ^ 2 * 1 := by
    rw [localStrength, ite_eq_right (lt_irrefl 0), hF', div_pow]
    field_simp
  rw [h₁]
  refine (hF.const_mul _).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with R hR
  exact (ite_eq_left hR).symm

/-! ### In a layer that is mixed from the ground or from a cloud -/

/-- `ZL`, the length of Obukhov, for a flux of buoyancy `w` from the ground, negative upward; the program takes 1 if
it does not go up. `us` is the friction velocity, `T` the temperature of the lowest layer and `tiny` is `ZEPSILON`. -/
noncomputable def obukhov (κ g tiny us T w : ℝ) : ℝ :=
  if w < 0 then -max tiny |us ^ 3 * T / (κ * g * (w - 1e-10))| else 1

/-- `ZZNORM`: how the diffusivity depends on the height `z` below the top `h` of the mixed layer. -/
noncomputable def mixedShape (z h : ℝ) : ℝ := z * (1 - z / h) ^ 2

/-- The same, in stratocumulus and cumulus, if the cloud base `b` is more than one level below the cloud top, `cp`
times the upward flux of heat from the ground is more than 0.1 J m/(kg s), and the flux of latent heat is more than
four times that. The second term ends at the cloud base. -/
noncomputable def mixedShapeCloud (z h b : ℝ) : ℝ := z * (1 - z / h) ^ 4 + z * (1 - min 1 (z / b)) ^ 2

/-- `K,surface`: the diffusivity for the shape `s`. `a` is 39 for heat and 15 for the wind, and `L` is `obukhov`. -/
noncomputable def surfaceStrength (κ a us L z s : ℝ) : ℝ := κ / (1 - a * (z / L)) ^ (-(1 / 3) : ℝ) * us * s

/-- `ZKCLD`: the part from the cooling `D` at the top `h` of a stratocumulus, at the height `z`. `T` is the
temperature of the layer above this height. -/
noncomputable def cloudStrength (κ g T D h z : ℝ) : ℝ :=
  0.85 * κ * (g / T * h * D) ^ (1 / 3 : ℝ) * (z ^ 2 / h) * (1 - z / h) ^ (1 / 2 : ℝ)

/-- `ZDRADFLX`: the cooling at the top of a stratocumulus by radiation, which heats the two layers there at the rates
`H` and `H'`. `dz` is the thickness of the lower one. It is zero without stratocumulus. -/
noncomputable def cloudCooling (H H' dz : ℝ) : ℝ := max (-min H H' * dz) 0

/-- `ZDTV`: the jump at the top of the mixed layer, from the differences `ds` of the dry static energy and `dq` of the
vapour and the temperatures `T` and `T'` of the two layers. `r` is `RETV`. -/
noncomputable def topJump (cp r ds dq T T' : ℝ) : ℝ := ds / cp + r * 0.5 * dq * (T + T')

/-- `ZKH`: the diffusivity at the top of the mixed layer. `w` is the flux of buoyancy from the ground, `D` is
`cloudCooling`, `dz` the distance between the two layers and `dT` is `topJump`. It is zero if the jump is too small.
-/
noncomputable def topStrength (w D dz dT : ℝ) : ℝ := if 1e-3 < dT then max 0 (-0.2 * w + 0.2 * D) * dz / dT else 0

theorem obukhov_neg {κ g tiny us T w : ℝ} (h : 0 < tiny) (hw : w < 0) : obukhov κ g tiny us T w < 0 := by
  rw [obukhov, ite_eq_left hw]
  exact neg_neg_of_pos (h.trans_le (le_max_left _ _))

theorem mixedShape_nonneg {z h : ℝ} (hz : 0 ≤ z) : 0 ≤ mixedShape z h := by unfold mixedShape; positivity

theorem mixedShapeCloud_nonneg {z h b : ℝ} (hz : 0 ≤ z) : 0 ≤ mixedShapeCloud z h b := by
  unfold mixedShapeCloud; positivity

/-- At the top of the mixed layer the part from the ground is zero. -/
theorem mixedShape_top {h : ℝ} (hh : h ≠ 0) : mixedShape h h = 0 := by simp [mixedShape, hh]

theorem surfaceStrength_nonneg {κ a us L z s : ℝ} (hκ : 0 ≤ κ) (ha : 0 ≤ a) (hu : 0 ≤ us) (hL : L < 0) (hz : 0 ≤ z)
    (hs : 0 ≤ s) : 0 ≤ surfaceStrength κ a us L z s := by
  have : 0 ≤ 1 - a * (z / L) := by nlinarith [mul_nonneg ha (div_nonneg_of_nonpos (neg_nonpos.2 hz) hL.le), neg_div L z]
  unfold surfaceStrength; positivity

/-- **In a mixed layer heat is mixed more than the wind.** -/
theorem surfaceStrength_le {κ a a' us L z s : ℝ} (hκ : 0 ≤ κ) (ha : 0 ≤ a) (h : a ≤ a') (hu : 0 ≤ us) (hL : L < 0)
    (hz : 0 ≤ z) (hs : 0 ≤ s) : surfaceStrength κ a us L z s ≤ surfaceStrength κ a' us L z s := by
  have hzL : z / L ≤ 0 := div_nonpos_of_nonneg_of_nonpos hz hL.le
  have h₁ : 0 < 1 - a * (z / L) := by nlinarith
  have h₂ : 1 - a * (z / L) ≤ 1 - a' * (z / L) := by nlinarith
  have h₃ := rpow_le_rpow_of_nonpos h₁ h₂ (show (-(1 / 3) : ℝ) ≤ 0 by norm_num)
  have h₄ := rpow_pos_of_pos (h₁.trans_le h₂) (-(1 / 3) : ℝ)
  unfold surfaceStrength
  gcongr

theorem cloudStrength_nonneg {κ g T D h z : ℝ} (hκ : 0 ≤ κ) (hg : 0 ≤ g) (hT : 0 ≤ T) (hD : 0 ≤ D) (hh : 0 ≤ h)
    (hz : z ≤ h) : 0 ≤ cloudStrength κ g T D h z := by
  have : 0 ≤ 1 - z / h := sub_nonneg.2 (div_le_one_of_le₀ hz hh)
  unfold cloudStrength; positivity

theorem cloudCooling_nonneg (H H' dz : ℝ) : 0 ≤ cloudCooling H H' dz := le_max_right _ _

theorem topStrength_nonneg {w D dz dT : ℝ} (hz : 0 ≤ dz) : 0 ≤ topStrength w D dz dT := by
  unfold topStrength
  split_ifs with h
  · have : (0 : ℝ) < dT := lt_trans (by norm_num) h
    positivity
  · rfl

/-! ### The coefficient for the solver -/

/-- `PCFM` and `PCFH`: density over distance times the diffusivity `k`, which is at most 1,000,000 m² per s. `p` is the
pressure between the layers, `dφ` their difference in geopotential and `Tv` and `Tv'` their virtual temperatures. -/
noncomputable def mixingCoefficient (g Rd p dφ Tv Tv' k : ℝ) : ℝ := min k 1e6 * (g * p / (0.5 * Rd * dφ * (Tv + Tv')))

/-- **The coefficient is not negative**, which `WindDiffusion.lean` assumes. -/
theorem mixingCoefficient_nonneg {g Rd p dφ Tv Tv' k : ℝ} (hg : 0 ≤ g) (hR : 0 ≤ Rd) (hp : 0 ≤ p) (hφ : 0 ≤ dφ)
    (hT : 0 ≤ Tv) (hT' : 0 ≤ Tv') (hk : 0 ≤ k) : 0 ≤ mixingCoefficient g Rd p dφ Tv Tv' k := by
  have : 0 ≤ min k 1e6 := le_min hk (by norm_num)
  unfold mixingCoefficient; positivity

end Bjerknes.Physics
