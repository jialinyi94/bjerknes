module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# The spline fit has only one solution

OpenIFS fits a cubic spline to the values at the full levels, with zero slope at the top and at the
surface. The interior knots are the full levels except the first and the last. This file shows that
only the zero spline fits zero data, for any number of layers and any increasing levels.

The proof follows `E = f' f''`. On a piece where the cubic vanishes at both ends, `E` does not
decrease, and it is unchanged only if the cubic is zero (`energy_step`). Zero slope at the top makes
`E` at the second level not negative, and zero slope at the surface makes `E` at the last level but
one not positive. So `E` is constant and every piece is zero.
-/

@[expose] public section

namespace Bjerknes.Column

/-- A cubic with coefficients `a b c d`, its slope and its second derivative. -/
def cub (a b c d s : ℝ) : ℝ := a + b * s + c * s ^ 2 + d * s ^ 3
def cub' (b c d s : ℝ) : ℝ := b + 2 * c * s + 3 * d * s ^ 2
def cub'' (c d s : ℝ) : ℝ := 2 * c + 6 * d * s

/-- A cubic that vanishes at `u` and `v` is a product with a linear function. -/
private theorem factor {a b c d u v : ℝ} (huv : u < v) (hu : cub a b c d u = 0)
    (hv : cub a b c d v = 0) :
    ∃ m : ℝ, a = u * v * m ∧ b = u * v * d - (u + v) * m ∧ c = m - (u + v) * d := by
  refine ⟨c + (u + v) * d, ?_, ?_, by ring⟩ <;> unfold cub at hu hv
  · have : (v - u) * (a - u * v * (c + (u + v) * d)) = 0 := by linear_combination v * hu - u * hv
    linarith [(mul_eq_zero.1 this).resolve_left (by linarith)]
  · have : (v - u) * (b - (u * v * d - (u + v) * (c + (u + v) * d))) = 0 := by
      linear_combination hv - hu
    linarith [(mul_eq_zero.1 this).resolve_left (by linarith)]

/-- On a piece with zero values at both ends, `f' f''` does not decrease, and it is unchanged only for
the zero cubic. -/
theorem energy_step {a b c d u v : ℝ} (huv : u < v) (hu : cub a b c d u = 0)
    (hv : cub a b c d v = 0) :
    cub' b c d u * cub'' c d u ≤ cub' b c d v * cub'' c d v ∧
      (cub' b c d u * cub'' c d u = cub' b c d v * cub'' c d v →
        a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) := by
  obtain ⟨m, rfl, rfl, rfl⟩ := factor huv hu hv
  have key : cub' (u * v * d - (u + v) * m) (m - (u + v) * d) d v * cub'' (m - (u + v) * d) d v
      - cub' (u * v * d - (u + v) * m) (m - (u + v) * d) d u * cub'' (m - (u + v) * d) d u
      = (v - u) * ((2 * (m + d * u) - (m + d * v)) ^ 2 + 3 * (m + d * v) ^ 2) := by
    simp only [cub', cub'']
    ring
  have h : 0 < v - u := sub_pos.2 huv
  refine ⟨by nlinarith [mul_nonneg h.le (by positivity :
    0 ≤ (2 * (m + d * u) - (m + d * v)) ^ 2 + 3 * (m + d * v) ^ 2)], fun e => ?_⟩
  rw [e, sub_self] at key
  have h0 := (mul_eq_zero.1 key.symm).resolve_left h.ne'
  have hB : m + d * v = 0 := by
    have : (m + d * v) ^ 2 = 0 := by
      nlinarith [sq_nonneg (2 * (m + d * u) - (m + d * v)), sq_nonneg (m + d * v)]
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  have hA : m + d * u = 0 := by
    rw [hB] at h0
    have : (m + d * u) ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  have hd : d = 0 := by
    have : (v - u) * d = 0 := by linear_combination hB - hA
    exact (mul_eq_zero.1 this).resolve_left h.ne'
  have hm : m = 0 := by rw [hd] at hA; linarith
  subst hd hm
  simp

/-- The first piece: zero slope at 0 and zeros at `0 < u < v` make `f' f''` at `v` positive, unless
the cubic is zero. -/
theorem energy_top {a b c d u v : ℝ} (h0 : 0 < u) (huv : u < v) (hu : cub a b c d u = 0)
    (hv : cub a b c d v = 0) (hs : cub' b c d 0 = 0) :
    0 ≤ cub' b c d v * cub'' c d v ∧
      (cub' b c d v * cub'' c d v = 0 → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) := by
  obtain ⟨m, rfl, rfl, rfl⟩ := factor huv hu hv
  have hb : u * v * d = (u + v) * m := by
    simp only [cub'] at hs
    linarith
  have hv0 : 0 < v := h0.trans huv
  have hsum : 0 < u + v := by positivity
  have key : (u + v) ^ 2 * (cub' (u * v * d - (u + v) * m) (m - (u + v) * d) d v
      * cub'' (m - (u + v) * d) d v)
      = 2 * (v - u) * (v ^ 2 + 2 * (u * v)) * (2 * (v ^ 2 - u ^ 2) + u ^ 2 + 2 * (u * v)) * d ^ 2 := by
    obtain rfl : m = u * v * d / (u + v) := by field_simp; linarith
    simp only [cub', cub'']
    field_simp
    ring
  have hpos : 0 < 2 * (v - u) * (v ^ 2 + 2 * (u * v)) * (2 * (v ^ 2 - u ^ 2) + u ^ 2 + 2 * (u * v)) := by
    have h1 : 0 < v - u := sub_pos.2 huv
    have h2 : 0 < v ^ 2 - u ^ 2 := by nlinarith
    positivity
  have hsq : 0 < (u + v) ^ 2 := by positivity
  refine ⟨?_, fun e => ?_⟩
  · refine nonneg_of_mul_nonneg_right ?_ hsq
    rw [key]
    positivity
  · rw [e, mul_zero] at key
    have hd : d = 0 := pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 key.symm).resolve_left hpos.ne')
    have hm : m = 0 := by
      rw [hd, mul_zero] at hb
      exact (mul_eq_zero.1 hb.symm).resolve_left hsum.ne'
    subst hd hm
    simp

/-- The last piece, by reflection: `f' f''` at `u` is negative, unless the cubic is zero. -/
theorem energy_bottom {a b c d u v : ℝ} (huv : u < v) (h1 : v < 1) (hu : cub a b c d u = 0)
    (hv : cub a b c d v = 0) (hs : cub' b c d 1 = 0) :
    cub' b c d u * cub'' c d u ≤ 0 ∧
      (cub' b c d u * cub'' c d u = 0 → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) := by
  have r0 (s : ℝ) : cub (a + b + c + d) (-(b + 2 * c + 3 * d)) (c + 3 * d) (-d) (1 - s)
      = cub a b c d s := by
    simp only [cub]
    ring
  have r1 (s : ℝ) : cub' (-(b + 2 * c + 3 * d)) (c + 3 * d) (-d) (1 - s) = -cub' b c d s := by
    simp only [cub']
    ring
  have r2 (s : ℝ) : cub'' (c + 3 * d) (-d) (1 - s) = cub'' c d s := by
    simp only [cub'']
    ring
  obtain ⟨h, h'⟩ := energy_top (by linarith : 0 < 1 - v) (by linarith : 1 - v < 1 - u)
    ((r0 v).trans hv) ((r0 u).trans hu) (by simpa [hs] using r1 1)
  rw [r1, r2] at h h'
  refine ⟨by linarith, fun e => ?_⟩
  obtain ⟨e1, e2, e3, e4⟩ := h' (by linarith)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- One cubic on the whole column, for two layers. -/
theorem single_piece {a b c d u v : ℝ} (h0 : 0 < u) (huv : u < v) (h1 : v < 1)
    (hu : cub a b c d u = 0) (hv : cub a b c d v = 0) (hs0 : cub' b c d 0 = 0)
    (hs1 : cub' b c d 1 = 0) : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  simp only [cub, cub'] at *
  have hb : b = 0 := by linarith
  have hc : c = -(3 / 2) * d := by linarith
  subst hb hc
  have key : d * ((v - u) * (3 / 2 * (u + v) - (u ^ 2 + u * v + v ^ 2))) = 0 := by
    linear_combination hu - hv
  have hv0 := h0.trans huv
  have p1 := mul_pos h0 (sub_pos.2 (huv.trans h1))
  have p2 := mul_pos hv0 (sub_pos.2 h1)
  have p3 := mul_pos h0 (sub_pos.2 h1)
  have p4 := mul_pos hv0 (sub_pos.2 (huv.trans h1))
  have hpos : 0 < (v - u) * (3 / 2 * (u + v) - (u ^ 2 + u * v + v ^ 2)) :=
    mul_pos (sub_pos.2 huv) (by nlinarith only [p1, p2, p3, p4])
  have hd : d = 0 := (mul_eq_zero.1 key).resolve_right hpos.ne'
  subst hd
  refine ⟨by linarith, rfl, by ring, rfl⟩

open Set

/-- `f` is one cubic between `u` and `v`. -/
def IsCubicOn (f : ℝ → ℝ) (u v : ℝ) : Prop :=
  ∃ a b c d : ℝ, ∀ s ∈ Icc u v, f s = cub a b c d s

/-- The slope and the second derivative of a cubic piece, up to its ends. -/
theorem deriv_piece {f : ℝ → ℝ} {a b c d u v : ℝ} (hf : ContDiff ℝ 2 f) (huv : u < v)
    (h : ∀ s ∈ Icc u v, f s = cub a b c d s) :
    (∀ s ∈ Icc u v, deriv f s = cub' b c d s) ∧
      ∀ s ∈ Icc u v, deriv (deriv f) s = cub'' c d s := by
  have hf1 : ContDiff ℝ 1 (deriv f) := ((contDiff_succ_iff_deriv (n := 1)).1 hf).2.2
  have d1 (s : ℝ) : HasDerivAt (cub a b c d) (cub' b c d s) s := by
    have := (((hasDerivAt_id s).const_mul b).const_add a).add
      (((hasDerivAt_pow 2 s).const_mul c).add ((hasDerivAt_pow 3 s).const_mul d))
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun y => ?_)
    · simp [cub']
      ring
    · simp [cub]
      ring
  have d2 (s : ℝ) : HasDerivAt (cub' b c d) (cub'' c d s) s := by
    have := (((hasDerivAt_id s).const_mul (2 * c)).const_add b).add
      ((hasDerivAt_pow 2 s).const_mul (3 * d))
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun y => ?_)
    · simp [cub'']
      ring
    · simp [cub']
  have e1 : ∀ s ∈ Icc u v, deriv f s = cub' b c d s := fun s hs =>
    (uniqueDiffOn_Icc huv s hs).eq_deriv _
      (((hf.differentiable two_ne_zero) s).hasDerivAt.hasDerivWithinAt)
      ((d1 s).hasDerivWithinAt.congr h (h s hs))
  exact ⟨e1, fun s hs => (uniqueDiffOn_Icc huv s hs).eq_deriv _
    (((hf1.differentiable one_ne_zero) s).hasDerivAt.hasDerivWithinAt)
    ((d2 s).hasDerivWithinAt.congr e1 (e1 s hs))⟩

/-- **Only the zero spline fits zero data.** `x 0 < ... < x (n + 1)` are the full levels of `n + 2`
layers; the knots are `x 1, ..., x n`, and `f` is one cubic on every part of the column without a knot
inside. -/
theorem spline_eq_zero {n : ℕ} {x : ℕ → ℝ} {f : ℝ → ℝ} (h0 : 0 < x 0) (h1 : x (n + 1) < 1)
    (hx : ∀ i ≤ n, x i < x (i + 1)) (hf : ContDiff ℝ 2 f)
    (hc : ∀ u v, 0 ≤ u → u < v → v ≤ 1 → (∀ i, 1 ≤ i → i ≤ n → x i ∉ Ioo u v) → IsCubicOn f u v)
    (hv : ∀ i ≤ n + 1, f (x i) = 0) (hs0 : deriv f 0 = 0) (hs1 : deriv f 1 = 0) :
    ∀ s ∈ Icc (0 : ℝ) 1, f s = 0 := by
  have mono : ∀ i j, i ≤ j → j ≤ n + 1 → x i ≤ x j := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ j hj ih => intro h; exact (ih (by omega)).trans (hx j (by omega)).le
  have zero {a b c d s : ℝ} (h : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) : cub a b c d s = 0 := by
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    simp [cub]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨a, b, c, d, h⟩ := hc 0 1 le_rfl one_pos le_rfl fun i _ _ => by omega
    have h01 := hx 0 le_rfl
    obtain ⟨e1, -⟩ := deriv_piece hf one_pos h
    have hp := single_piece h0 h01 h1 ((h _ ⟨h0.le, by linarith⟩).symm.trans (hv 0 (by omega)))
      ((h _ ⟨by linarith, h1.le⟩).symm.trans (hv 1 le_rfl))
      ((e1 0 ⟨le_rfl, zero_le_one⟩).symm.trans hs0) ((e1 1 ⟨zero_le_one, le_rfl⟩).symm.trans hs1)
    exact fun s hs => (h s hs).trans (zero hp)
  let E : ℝ → ℝ := fun s => deriv f s * deriv (deriv f) s
  have x01 := hx 0 (by omega)
  have xn := hx n le_rfl
  have x1n := mono 1 n hn (by omega)
  -- first piece
  obtain ⟨a, b, c, d, hT⟩ := hc 0 (x 1) le_rfl (h0.trans x01) (by linarith) fun i hi hi' hm =>
    absurd hm.2 (not_lt.2 (mono 1 i hi (by omega)))
  obtain ⟨T1, T2⟩ := deriv_piece hf (h0.trans x01) hT
  have m1 : x 1 ∈ Icc 0 (x 1) := ⟨by linarith, le_rfl⟩
  obtain ⟨T, T'⟩ := energy_top h0 x01 ((hT _ ⟨h0.le, x01.le⟩).symm.trans (hv 0 (by omega)))
    ((hT _ m1).symm.trans (hv 1 (by omega))) ((T1 0 ⟨le_rfl, by linarith⟩).symm.trans hs0)
  rw [← T1 _ m1, ← T2 _ m1] at T T'
  -- last piece
  obtain ⟨a', b', c', d', hB⟩ := hc (x n) 1 (by linarith) (by linarith) le_rfl fun i hi hi' hm =>
    absurd hm.1 (not_lt.2 (mono i n hi' (by omega)))
  obtain ⟨B1, B2⟩ := deriv_piece hf (by linarith : x n < 1) hB
  have mn : x n ∈ Icc (x n) 1 := ⟨le_rfl, by linarith⟩
  obtain ⟨B, B'⟩ := energy_bottom xn h1 ((hB _ mn).symm.trans (hv n (by omega)))
    ((hB _ ⟨xn.le, h1.le⟩).symm.trans (hv (n + 1) le_rfl))
    ((B1 1 ⟨by linarith, le_rfl⟩).symm.trans hs1)
  rw [← B1 _ mn, ← B2 _ mn] at B B'
  -- middle pieces
  have step : ∀ j, 1 ≤ j → j < n → E (x j) ≤ E (x (j + 1)) ∧
      (E (x j) = E (x (j + 1)) → ∀ s ∈ Icc (x j) (x (j + 1)), f s = 0) := by
    intro j hj hjn
    have hlt := hx j (by omega)
    obtain ⟨a, b, c, d, h⟩ := hc (x j) (x (j + 1)) (h0.le.trans (mono 0 j (by omega) (by omega))) hlt
      ((mono (j + 1) (n + 1) (by omega) le_rfl).trans h1.le) fun i hi hi' hm => by
        rcases Nat.lt_or_ge j i with h | h
        · exact absurd hm.2 (not_lt.2 (mono (j + 1) i h (by omega)))
        · exact absurd hm.1 (not_lt.2 (mono i j h (by omega)))
    obtain ⟨e1, e2⟩ := deriv_piece hf hlt h
    have l : x j ∈ Icc (x j) (x (j + 1)) := ⟨le_rfl, hlt.le⟩
    have r : x (j + 1) ∈ Icc (x j) (x (j + 1)) := ⟨hlt.le, le_rfl⟩
    obtain ⟨S, S'⟩ := energy_step hlt ((h _ l).symm.trans (hv j (by omega)))
      ((h _ r).symm.trans (hv (j + 1) (by omega)))
    rw [← e1 _ l, ← e2 _ l, ← e1 _ r, ← e2 _ r] at S S'
    exact ⟨S, fun e s hs => (h s hs).trans (zero (S' e))⟩
  have up : ∀ i j, 1 ≤ i → i ≤ j → j ≤ n → E (x i) ≤ E (x j) := by
    intro i j hi hij
    induction j, hij using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ j hj ih => intro h; exact (ih (by omega)).trans (step j (by omega) (by omega)).1
  have hE : ∀ j, 1 ≤ j → j ≤ n → E (x j) = 0 := fun j hj hjn =>
    le_antisymm ((up j n hj hjn le_rfl).trans B) (T.trans (up 1 j le_rfl hj hjn))
  have left : ∀ j, 1 ≤ j → j ≤ n → ∀ s ∈ Icc 0 (x j), f s = 0 := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => intro _ s hs; exact (hT s hs).trans (zero (T' (hE 1 le_rfl hn)))
    | succ j hj ih =>
      intro hjn s hs
      rcases le_total s (x j) with h | h
      · exact ih (by omega) s ⟨hs.1, h⟩
      · exact (step j hj (by omega)).2 (by rw [hE j hj (by omega), hE (j + 1) (by omega) hjn]) s
          ⟨h, hs.2⟩
  intro s hs
  rcases le_total s (x n) with h | h
  · exact left n hn le_rfl s ⟨hs.1, h⟩
  · exact (hB s ⟨h, hs.2⟩).trans (zero (B' (hE n hn le_rfl)))

end Bjerknes.Column
