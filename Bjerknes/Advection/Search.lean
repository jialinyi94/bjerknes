module

public import Bjerknes.Advection.SphereWind
public import Bjerknes.Spectral.GaussianLatitudes
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
import Bjerknes.Spectral.GaussianBounds

/-!
# Finding the points around a departure point

`LASCAW` (`arpifs/interpol/`, CY48R1.1) finds the row, the longitudes and the layer in which a departure point lies. For
the row and the layer it does not search: it computes a first guess, from equally spaced latitudes and from a table with
equal steps in the vertical coordinate (`SUVSLETA`), and then corrects it at most once. The same search serves the
interpolation of wind in the trajectory (`LARCINA`) and that of all fields afterwards (`LARCINB`).

* `rowBefore_spec`: **one correction of the row is enough**, if the latitudes are close enough to equally spaced ones.
  `rowBefore_gaussian`: the Gaussian latitudes are, for every number of rows.
* `column_spec`: the point lies between the column found and the next one.
* `levelBefore_spec`: **one correction of the level is enough**, if the steps of the table are not larger than the
  distances between levels. `levelBefore_program`: with the steps that `SUVSLETA` chooses they never are.

Near the poles the interpolation needs rows beyond the pole. `SLEXTPOL` fills them with the rows on the other side, and
`SLCSET` shifts the points in them by half a turn.

* `position_beyond`, `windVector_beyond`: **this is the same point on the sphere, and the same wind**, because the
  program changes the sign of both wind components there.
* `oppositePoint_spec`: on a row with an even number of points, the point opposite to a grid point is a grid point.
* `mirrorRow_spec`: **so each grid point beyond a pole is the grid point whose values the program uses there**.

The program adds a very small number to avoid divisions by zero and ties; this is left out. It truncates towards zero
where `column` takes the floor, which is the same for longitudes that are not negative. `SLEXTPOL` also copies points to
the ends of each row, so that the points west of the first and east of the last one exist; here the numbers of points
are read modulo the length of the row. Rows are numbered from 1 at the north, and the rows 0 and `N + 1` lie beyond the
poles.
-/

@[expose] public section

namespace Bjerknes.Advection

open scoped Real

section Definitions

variable {K : Type*} [Field K] [LinearOrder K] [FloorRing K]

/-- `LASCAW`, `ILAV + 1`: the last row that is not south of latitude `θ`. The program has `(4 * N + 2) / (4 * π)` for
`scale` and `π / 2` for `pole`. -/
def rowBefore (scale pole : K) (lat : ℤ → K) (θ : K) : ℤ :=
  let guess := ⌊scale * (pole - θ) + 3 / 4⌋
  if θ ≤ lat guess then guess else guess - 1

/-- `LASCAW`: the last point of a row that is not east of longitude `l`, counted from 0 at longitude 0. The number of
points per unit of longitude is `density`. -/
def column (density l : K) : ℤ := ⌊l * density⌋

/-- `SUVSLETA`: one step in the construction of `NVAUTF`. The table has steps of size `c`, and `k` is the level for the
step before `j`. The coordinate of level `k` is `eta k`, and there are `n` levels. -/
def advance (c : K) (eta : ℕ → K) (n j k : ℕ) : ℕ := if eta (k + 1) ≤ j * c ∧ k < n - 1 then k + 1 else k

/-- `SUVSLETA`, `NVAUTF`. -/
def levelTable (c : K) (eta : ℕ → K) (n : ℕ) : ℕ → ℕ
  | 0 => advance c eta n 0 1
  | j + 1 => advance c eta n (j + 1) (levelTable c eta n j)

/-- `LASCAW`, `KLEV + 1`: the last of the levels from 1 to `n - 1` that is not below `η`, or level 1. -/
def levelBefore (c : K) (eta : ℕ → K) (n : ℕ) (table : ℕ → ℕ) (η : K) : ℕ :=
  let k := table ⌊η / c⌋₊
  if k < n - 1 ∧ eta (k + 1) < η then k + 1 else k

/-- `SUVSLETA`, `NRLEVX`: the number of steps of the table, for a smallest distance `d` between half levels. The program
rounds `2 / d + 1 / 2` to the nearest integer, which adds another half. -/
def tableSize (d : K) : ℕ := ⌊2 / d + 1 / 2 + 1 / 2⌋₊ + 1

/-- `LASCAW`, `IILEV` for the lower one of the three interpolations with four levels: the first of its levels, if the
point lies between the levels `k` and `k + 1`. The central one starts at `k - 1`. -/
def lowerStart (n k : ℕ) : ℕ := min (n - 3) k

/-- The same for the upper one. -/
def upperStart (k : ℕ) : ℕ := max 1 (k - 2)

/-- `SLEXTPOL`, `IGLSGLO`: the row whose values are copied to row `j`. -/
def mirrorRow (N j : ℤ) : ℤ := if j < 1 then 1 - j else if N < j then 2 * N + 1 - j else j

/-- `SLCSET`, `NSLEXT`: the point that is used instead of point `i` of a row beyond the pole, for `n` points. Both are
counted from 0 at longitude 0, and the result is to be read modulo `n`. -/
def oppositePoint (n i : ℤ) : ℤ := i + n / 2

/-- `SLEXTPOL` and `SLCSET` together: the values beyond the poles at longitude `l` and latitude `θ`, for a field `f`
that is a function of longitude and latitude. By default the `sign` (`PARSLB`) is -1 for the two wind components and 1
for other fields. -/
def beyondPole (sign turn flat : K) (f : K → K → K) (l θ : K) : K := sign * f (l + turn) (flat - θ)

end Definitions

/-- **One correction of the row is enough.** The latitudes of the rows 1 to `N` are close to equally spaced ones, in the
sense of `h`. The rows 0 and `N + 1` lie beyond the poles. Then the point lies between the row found and the next one.
-/
theorem rowBefore_spec {scale pole : ℝ} {lat : ℤ → ℝ} {N : ℤ} (hs : 0 < scale) (hpole : scale * (2 * pole) = N + 1 / 2)
    (h : ∀ j ∈ Set.Icc 1 N, scale * (pole - lat j) ∈ Set.Ioo (j - 1 / 2 : ℝ) j)
    (north : pole ≤ lat 0) (south : lat (N + 1) < -pole) {θ : ℝ} (hθ : θ ∈ Set.Icc (-pole) pole) :
    rowBefore scale pole lat θ ∈ Set.Icc 0 N ∧ θ ≤ lat (rowBefore scale pole lat θ)
      ∧ lat (rowBefore scale pole lat θ + 1) < θ := by
  have cancel {a b : ℝ} (h : scale * (pole - a) < scale * (pole - b)) : b < a := by
    have := lt_of_mul_lt_mul_left h hs.le
    linarith
  rw [rowBefore]
  set g := ⌊scale * (pole - θ) + 3 / 4⌋ with hg
  have g1 := Int.floor_le (scale * (pole - θ) + 3 / 4)
  have g2 := Int.lt_floor_add_one (scale * (pole - θ) + 3 / 4)
  rw [← hg] at g1 g2
  have x0 : 0 ≤ scale * (pole - θ) := mul_nonneg hs.le (by linarith [hθ.2])
  have x1 : scale * (pole - θ) ≤ N + 1 / 2 := by
    rw [← hpole]; exact mul_le_mul_of_nonneg_left (by linarith [hθ.1]) hs.le
  have g0 : 0 ≤ g := Int.floor_nonneg.2 (by linarith)
  have gN : g ≤ N + 1 := by
    have : (g : ℝ) < (N + 1 : ℤ) + 1 := by push_cast; linarith
    exact_mod_cast Int.lt_add_one_iff.1 (by exact_mod_cast this)
  dsimp only
  split
  · rename_i c
    have gN' : g ≤ N := by
      by_contra hc
      rw [show g = N + 1 by omega] at c
      linarith [hθ.1]
    refine ⟨⟨g0, gN'⟩, c, ?_⟩
    rcases eq_or_lt_of_le gN' with e | e
    · rw [e]; linarith [hθ.1]
    · have := (h (g + 1) ⟨by omega, by omega⟩).1
      push_cast at this
      exact cancel (by linarith)
  · rename_i c
    have g1' : 1 ≤ g := by
      by_contra hc
      rw [show g = 0 by omega] at c
      linarith [hθ.2]
    refine ⟨⟨by omega, by omega⟩, ?_, by rw [sub_add_cancel]; exact not_le.1 c⟩
    rcases eq_or_lt_of_le g1' with e | e
    · rw [← e, sub_self]; linarith [hθ.2]
    · have := (h (g - 1) ⟨by omega, by omega⟩).2
      push_cast at this
      exact (cancel (by linarith)).le

/-- **For Gaussian latitudes the row is always the right one.** The program sets the rows beyond the poles like this. -/
theorem rowBefore_gaussian {N : ℕ} (hN : 0 < N) {lat : ℤ → ℝ}
    (h : ∀ j : Fin N, lat (j + 1) = Real.arcsin (Spectral.latitude N j)) (north : lat 0 = π - lat 1)
    (south : lat (N + 1) = -π - lat N) {θ : ℝ} (hθ : θ ∈ Set.Icc (-(π / 2)) (π / 2)) :
    let j := rowBefore ((4 * N + 2) / (4 * π)) (π / 2) lat θ
    j ∈ Set.Icc 0 (N : ℤ) ∧ θ ≤ lat j ∧ lat (j + 1) < θ := by
  have hπ := Real.pi_pos
  have rows : ∀ j ∈ Set.Icc 1 (N : ℤ), (4 * N + 2) / (4 * π) * (π / 2 - lat j) ∈ Set.Ioo (j - 1 / 2 : ℝ) j := by
    intro j hj
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k + 1 := ⟨(j - 1).toNat, by have := hj.1; omega⟩
    have hk : k < N := by have := hj.2; omega
    have b := Spectral.arccos_latitude_mem ⟨k, hk⟩
    have e := h ⟨k, hk⟩
    simp only at b e
    rw [e, ← Real.arccos_eq_pi_div_two_sub_arcsin]
    have s : (4 * (N : ℝ) + 2) / (4 * π) * (π / (N + 1 / 2)) = 1 := by field_simp; ring
    have s0 : 0 < (4 * (N : ℝ) + 2) / (4 * π) := by positivity
    constructor
    · have := mul_lt_mul_of_pos_left b.1 s0
      rw [mul_left_comm, s] at this
      push_cast
      linarith
    · have := mul_lt_mul_of_pos_left b.2 s0
      rw [mul_left_comm, s] at this
      push_cast
      linarith
  refine rowBefore_spec (by positivity) (by push_cast; field_simp; ring) rows ?_ ?_ hθ
  · have := h ⟨0, hN⟩
    simp only [Nat.cast_zero, zero_add] at this
    rw [north, this]
    linarith [Real.arcsin_le_pi_div_two (Spectral.latitude N ⟨0, hN⟩)]
  · have := h ⟨N - 1, by omega⟩
    have m := Spectral.latitude_mem (⟨N - 1, by omega⟩ : Fin N)
    rw [show (((⟨N - 1, by omega⟩ : Fin N) : ℕ) : ℤ) + 1 = N by simp only; omega] at this
    rw [south, this]
    linarith [Real.neg_pi_div_two_lt_arcsin.2 m.1]

/-- **The point lies between the column found and the next one.** -/
theorem column_spec {density : ℝ} (h : 0 < density) (l : ℝ) :
    l ∈ Set.Ico (column density l / density) ((column density l + 1) / density) := by
  rw [Set.mem_Ico, div_le_iff₀ h, lt_div_iff₀ h]
  exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩

/-- The table gives the last level that is not below the step `j * c`, or the first or the last layer. -/
theorem levelTable_spec {c : ℝ} {eta : ℕ → ℝ} {n : ℕ} (hn : 2 ≤ n) (hc : 0 ≤ c) (pos : 0 < eta 2)
    (step : ∀ k ∈ Set.Ico 1 n, eta k + c ≤ eta (k + 1)) (j : ℕ) :
    levelTable c eta n j ∈ Set.Icc 1 (n - 1) ∧ (levelTable c eta n j = 1 ∨ eta (levelTable c eta n j) ≤ j * c)
      ∧ (levelTable c eta n j = n - 1 ∨ j * c < eta (levelTable c eta n j + 1)) := by
  induction j with
  | zero =>
    have : levelTable c eta n 0 = 1 := by
      rw [levelTable, advance, ite_eq_right]
      simp [pos]
    rw [this]
    exact ⟨⟨le_rfl, by omega⟩, Or.inl rfl, Or.inr (by simpa using pos)⟩
  | succ j ih =>
    obtain ⟨⟨k1, k2⟩, a, b⟩ := ih
    rw [levelTable, advance]
    set k := levelTable c eta n j
    split
    · rename_i h
      refine ⟨⟨by omega, by omega⟩, Or.inr h.1, ?_⟩
      have b' := b.resolve_left (by omega)
      have := step (k + 1) ⟨by omega, by omega⟩
      refine Or.inr ?_
      push_cast
      linarith
    · rename_i h
      refine ⟨⟨k1, k2⟩, a.imp_right fun a => by push_cast; linarith, ?_⟩
      by_cases e : k = n - 1
      · exact Or.inl e
      · exact Or.inr (not_le.1 fun h' => h ⟨h', by omega⟩)

/-- **One correction of the level is enough.** The point lies between the level found and the next one, except above
the first and below the last level, where the outermost layer is taken. -/
theorem levelBefore_spec {c : ℝ} {eta : ℕ → ℝ} {n : ℕ} (hn : 2 ≤ n) (hc : 0 < c) (pos : 0 < eta 2)
    (step : ∀ k ∈ Set.Ico 1 n, eta k + c ≤ eta (k + 1)) {η : ℝ} (hη : 0 ≤ η) :
    let k := levelBefore c eta n (levelTable c eta n) η
    k ∈ Set.Icc 1 (n - 1) ∧ (k = 1 ∨ eta k ≤ η) ∧ (k = n - 1 ∨ η ≤ eta (k + 1)) := by
  obtain ⟨⟨k1, k2⟩, a, b⟩ := levelTable_spec hn hc.le pos step ⌊η / c⌋₊
  have f1 : ⌊η / c⌋₊ * c ≤ η := (le_div_iff₀ hc).1 (Nat.floor_le (by positivity))
  have f2 : η < (⌊η / c⌋₊ + 1) * c := (div_lt_iff₀ hc).1 (Nat.lt_floor_add_one _)
  simp only [levelBefore]
  set k := levelTable c eta n ⌊η / c⌋₊
  split
  · rename_i h
    refine ⟨⟨by omega, by omega⟩, Or.inr h.2.le, Or.inr ?_⟩
    have b' := b.resolve_left (by omega)
    have := step (k + 1) ⟨by omega, by omega⟩
    linarith
  · rename_i h
    refine ⟨⟨k1, k2⟩, a.imp_right fun a => a.trans f1, ?_⟩
    by_cases e : k = n - 1
    · exact Or.inl e
    · exact Or.inr (not_lt.1 fun h' => h ⟨by omega, h'⟩)

/-- **The steps of the table are small enough.** The coordinate runs from 0 to 1, and `d` is the smallest distance
between half levels. -/
theorem tableStep_lt {d : ℝ} (hd : 0 < d) : 1 / (tableSize d : ℝ) < d / 2 := by
  have h := Nat.lt_floor_add_one (2 / d + 1 / 2 + 1 / 2)
  have p : 2 / d < tableSize d := by
    rw [tableSize]
    push_cast
    linarith
  have q : 0 < 2 / d := by positivity
  rw [div_lt_iff₀ (q.trans p)]
  calc (1 : ℝ) = d / 2 * (2 / d) := by field_simp
    _ < d / 2 * tableSize d := mul_lt_mul_of_pos_left p (by positivity)

/-- **For the levels of the program the layer is always the right one.** The half levels `half` increase from 0 to 1,
and full levels lie half-way between them. So the distances of full levels are not smaller than the smallest distance
`d` of half levels. The proof does not use that the last half level is 1, which makes `c` the step of the program, nor
that `η` is at most 1, which keeps it inside the table of the program. -/
theorem levelBefore_program {n : ℕ} (hn : 2 ≤ n) {half eta : ℕ → ℝ} {d : ℝ} (hd : 0 < d) (top : half 0 = 0)
    (dist : ∀ k < n, d ≤ half (k + 1) - half k) (full : ∀ k ∈ Set.Icc 1 n, eta k = (half (k - 1) + half k) / 2)
    {η : ℝ} (hη : 0 ≤ η) :
    let c := 1 / (tableSize d : ℝ)
    let k := levelBefore c eta n (levelTable c eta n) η
    k ∈ Set.Icc 1 (n - 1) ∧ (k = 1 ∨ eta k ≤ η) ∧ (k = n - 1 ∨ η ≤ eta (k + 1)) := by
  have small := tableStep_lt hd
  refine levelBefore_spec hn (by rw [tableSize]; positivity) ?_ (fun k hk => ?_) hη
  · have a := dist 0 (by omega)
    have b := dist 1 (by omega)
    rw [full 2 ⟨by omega, hn⟩]
    simp only [Nat.add_one_sub_one, zero_add, Nat.reduceAdd] at a b ⊢
    linarith
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by have := hk.1; omega⟩
    have hj : j + 1 < n := hk.2
    have a := dist j (by omega)
    have b := dist (j + 1) hj
    rw [full (j + 1) ⟨by omega, by omega⟩, full (j + 1 + 1) ⟨by omega, by omega⟩]
    simp only [Nat.add_one_sub_one]
    linarith

/-- **The rows beyond the poles describe the same points.** Going on across the pole, latitude `θ` becomes `π - θ` on
the opposite meridian. At the south pole this is `-π - θ`, which is the same angle. -/
theorem position_beyond (l θ : ℝ) : position (l + π) (π - θ) = position l θ := by
  ext i
  fin_cases i <;> simp [position, Real.cos_pi_sub, Real.cos_add_pi, Real.sin_add_pi]

/-- **The wind there is the same vector if both components change sign.** -/
theorem windVector_beyond (l θ u v : ℝ) : windVector (l + π) (π - θ) (-u) (-v) = windVector l θ u v := by
  ext i
  fin_cases i <;> simp [windVector, Real.cos_pi_sub, Real.cos_add_pi, Real.sin_add_pi]

/-- So a field that is a function of the position continues smoothly across the pole. -/
theorem beyondPole_scalar (g : Space → ℝ) (l θ : ℝ) :
    beyondPole 1 π π (fun l θ => g (position l θ)) l θ = g (position l θ) := by
  rw [beyondPole, one_mul, position_beyond]

/-- The same for the wind. -/
theorem beyondPole_wind {u v : ℝ → ℝ → ℝ} {V : Space → Space}
    (h : ∀ l θ, windVector l θ (u l θ) (v l θ) = V (position l θ)) (l θ : ℝ) :
    windVector l θ (beyondPole (-1) π π u l θ) (beyondPole (-1) π π v l θ) = V (position l θ) := by
  rw [beyondPole, beyondPole, neg_one_mul, neg_one_mul, ← position_beyond, ← h, ← windVector_beyond l θ]
  simp only [neg_neg]

/-- **On a row with an even number of points the opposite point is half a turn away.** With an odd number it is not. -/
theorem oppositePoint_spec {n : ℤ} (hn : 0 < n) (even : Even n) (i : ℤ) :
    (oppositePoint n i : ℝ) * (2 * π / n) = i * (2 * π / n) + π := by
  obtain ⟨m, rfl⟩ := even
  have : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  rw [oppositePoint, show (m + m) / 2 = m by omega]
  push_cast
  field_simp
  ring

/-- **The values beyond the poles are those of the same points.** The latitudes `lat` of the rows beyond the poles are
set as in the program, and each row there has as many points as the row that it copies. Then point `i` of row `j` is the
same point on the sphere as the one whose values the program uses. The wind is the same too, if both components change
sign.
-/
theorem mirrorRow_spec {N n : ℤ} (hn : 0 < n) (even : Even n) {lat : ℤ → ℝ} (north : ∀ j < 1, lat j = π - lat (1 - j))
    (south : ∀ j > N, lat j = -π - lat (2 * N + 1 - j)) {j : ℤ} (hj : j < 1 ∨ N < j) (i : ℤ) :
    let l := (i : ℝ) * (2 * π / n)
    let l' := (oppositePoint n i : ℝ) * (2 * π / n)
    position l (lat j) = position l' (lat (mirrorRow N j))
      ∧ ∀ u v, windVector l (lat j) (-u) (-v) = windVector l' (lat (mirrorRow N j)) u v := by
  intro l l'
  have turn : l' = l + π := oppositePoint_spec hn even i
  have angle : Real.cos (lat j) = -Real.cos (lat (mirrorRow N j))
      ∧ Real.sin (lat j) = Real.sin (lat (mirrorRow N j)) := by
    rw [mirrorRow]
    split
    · rename_i h
      rw [north j h, Real.cos_pi_sub, Real.sin_pi_sub]
      exact ⟨rfl, rfl⟩
    · rename_i h
      have h' := hj.resolve_left h
      rw [ite_eq_left h', south j h', show ∀ x, -π - x = -(x + π) by intro x; ring, Real.cos_neg, Real.sin_neg,
        Real.cos_add_pi, Real.sin_add_pi, neg_neg]
      exact ⟨rfl, rfl⟩
  rw [turn]
  refine ⟨?_, fun u v => ?_⟩
  · ext k
    fin_cases k <;> simp [position, angle.1, angle.2, Real.cos_add_pi, Real.sin_add_pi]
  · ext k
    fin_cases k <;> simp [windVector, angle.1, angle.2, Real.cos_add_pi, Real.sin_add_pi]

end Bjerknes.Advection
