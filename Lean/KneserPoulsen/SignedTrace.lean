module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# §8.4. Signed trace and the positive plane

The argument has no upper bound on the distinguished diagonal entry.
In fact it works for an arbitrary finite list of positive axes and the
strict finite inequality trace > -c, without taking any limits.
-/

@[expose] public section
noncomputable section

namespace KneserPoulsen

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type} [Fintype ι]

/-- Positivity for all nonzero coordinate pairs also forces the two axes
to be linearly independent. -/
def PositivePlane (M : E →L[ℝ] E →L[ℝ] ℝ) (e₀ e : E) : Prop :=
  ∀ s t : ℝ, s ≠ 0 ∨ t ≠ 0 → 0 < M (s • e₀ + t • e) (s • e₀ + t • e)

/-- The mixed row bound in the unit ball of spatial and scaling components. -/
def RowBound (M : E →L[ℝ] E →L[ℝ] ℝ) (e₀ : E) (e : ι → E) (c : ℝ) : Prop :=
  ∀ a : ι → ℝ, (∑ i, a i ^ 2) ≤ 1 → c ≤ M e₀ (e₀ + ∑ i, a i • e i)

variable {M : E →L[ℝ] E →L[ℝ] ℝ} {e₀ : E} {e : ι → E} {c : ℝ}

theorem RowBound.norm_le (h : RowBound M e₀ e c) :
    Real.sqrt (∑ i, M e₀ (e i) ^ 2) ≤ M e₀ e₀ - c := by
  let r := Real.sqrt (∑ i, M e₀ (e i) ^ 2)
  have hs : (∑ i, M e₀ (e i) ^ 2) = r ^ 2 := (Real.sq_sqrt (by positivity)).symm
  by_cases hz : r = 0
  · have h0 := h (fun _ => 0) (by simp)
    simp only [zero_smul, Finset.sum_const_zero, add_zero] at h0
    exact hz.trans_le (sub_nonneg.mpr h0)
  let a := fun i => -r⁻¹ * M e₀ (e i)
  have hunit : (∑ i, a i ^ 2) = 1 := by
    simp only [a, mul_pow, neg_sq, ← Finset.mul_sum, hs]
    field_simp
  have hb := h a hunit.le
  rw [map_add, map_sum] at hb
  have hid : (∑ i, M e₀ (a i • e i)) = -r := by
    simp only [map_smul, smul_eq_mul, a, mul_assoc, ← sq, ← Finset.mul_sum, hs]
    field_simp
  rw [hid] at hb
  change r ≤ _
  linarith

theorem positivePlane_of_det (hsym : ∀ x y, M x y = M y x) {v : E}
    (h₀ : 0 < M e₀ e₀) (hd : M e₀ v ^ 2 < M e₀ e₀ * M v v) :
    PositivePlane M e₀ v := by
  intro s t h
  have he : M e₀ e₀ * M (s • e₀ + t • v) (s • e₀ + t • v) =
      (M e₀ e₀ * s + M e₀ v * t) ^ 2 + (M e₀ e₀ * M v v - M e₀ v ^ 2) * t ^ 2 := by
    simp only [map_add, map_smul, add_apply, smul_apply,
      smul_eq_mul, hsym v e₀]
    ring
  apply pos_of_mul_pos_right _ h₀.le
  rw [he]
  by_cases ht : t = 0
  · have hs := h.resolve_right (not_ne_iff.mpr ht)
    rw [ht]
    simpa using sq_pos_of_ne_zero (mul_ne_zero h₀.ne' hs)
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (sub_pos.mpr hd) (sq_pos_of_ne_zero ht))

theorem positivePlane_of_signedTrace (hsym : ∀ x y, M x y = M y x)
    (hc : 0 < c) (hrow : RowBound M e₀ e c)
    (htrace : -c < -M e₀ e₀ + ∑ i, M (e i) (e i)) :
    ∃ i, PositivePlane M e₀ (e i) := by
  have hn := hrow.norm_le
  have hp : 0 ≤ M e₀ e₀ - c := (Real.sqrt_nonneg _).trans hn
  have hm : 0 < M e₀ e₀ := by linarith
  have hs : (∑ i, M e₀ (e i) ^ 2) ≤ M e₀ e₀ * (M e₀ e₀ - c) := by
    calc
      _ = Real.sqrt (∑ i, M e₀ (e i) ^ 2) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ ≤ (M e₀ e₀ - c) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hn 2
      _ ≤ _ := by nlinarith [mul_nonneg hc.le hp]
  by_contra! h
  have hle : M e₀ e₀ * (∑ i, M (e i) (e i)) ≤ ∑ i, M e₀ (e i) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => le_of_not_gt fun hi =>
      h i (positivePlane_of_det hsym hm hi)
  have hlt : M e₀ e₀ - c < ∑ i, M (e i) (e i) := by linarith
  exact not_lt_of_ge (hle.trans hs) (mul_lt_mul_of_pos_left hlt hm)

theorem signedTrace_le_of_no_positivePlane (hsym : ∀ x y, M x y = M y x)
    (hc : 0 < c) (hrow : RowBound M e₀ e c)
    (hno : ∀ v, ¬PositivePlane M e₀ v) :
    -M e₀ e₀ + (∑ i, M (e i) (e i)) ≤ -c := by
  by_contra! h
  obtain ⟨i, hi⟩ := positivePlane_of_signedTrace hsym hc hrow h
  exact hno _ hi

end KneserPoulsen
