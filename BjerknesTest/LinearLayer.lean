module

import Bjerknes.Column.LinearLayer

/-!
# Examples: a two-layer column whose temperature is linear in pressure

Half levels are at 200, 600 and 1000 hPa. Temperature is `200 + q / 1000`, so 220 K at the top and
300 K at the surface, with layer means 240 K and 280 K.
-/

open Bjerknes.Column

namespace BjerknesTest.LinearLayer

/-- Half-level pressure. -/
noncomputable def p (k : ℕ) : ℝ := 20000 + 40000 * k

/-- Layer-mean temperature. -/
noncomputable def T (i : ℕ) : ℝ := 240 + 40 * i

theorem increasing : ∀ i < 2, p i < p (i + 1) := by
  intro i _
  simp only [p]
  push_cast
  linarith

theorem means : ∀ i < 2, T i = 200 + 1 / 1000 * midPressure p i := by
  intro i _
  simp only [T, midPressure, p]
  push_cast
  ring

/-- N1 holds for this column and any slopes. -/
example (phis : ℝ) (b : ℕ → ℝ) :=
  linear_column_energy_identity (n := 2) (R := 287) (phis := phis) (T := T) (b := b) increasing

/-- N2: the new scheme is exact at the top of this column. -/
example (phis : ℝ) := linearHalf_exact (n := 2) (k := 0) (R := 287) (phis := phis) le_rfl
  (by norm_num [p]) increasing (by norm_num) means

/-- N2: the OpenIFS scheme is not. -/
example (phis : ℝ) := constant_error_ne_zero (n := 2) (k := 0) (R := 287) (phis := phis)
  (toppres := 1 / 10) (by norm_num [p]) increasing (by norm_num)
  (by rintro ⟨-, h⟩; norm_num [p] at h) (by norm_num) (by norm_num) means

/-- N3 for this column and any mass divergence. -/
example (phis : ℝ) (D : ℕ → ℝ) :=
  sum_linearLayer_mul (n := 2) (R := 287) (phis := phis) (T := T) increasing D

end BjerknesTest.LinearLayer
