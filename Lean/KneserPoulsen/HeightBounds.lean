module

public import KneserPoulsen.GeodesicBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# §8.2. From the maximum test to the uniform height bound

Only the control inequality for a constant upper test and a fixed
geometric constant enter the scalar estimate.
-/

@[expose] public section
noncomputable section
open Set Metric

namespace KneserPoulsen

variable {n : ℕ}

theorem max_test_bound {ε x K : ℝ} (hε : 0 < ε) (hx : 0 < x) (hK : 0 < K)
    (ht : ε ≤ K * x ^ n / (Real.sqrt (1 + x ^ 2)) ^ (2 * n + 1)) :
    x ≤ K ^ (((n : ℝ) + 1)⁻¹) * ε ^ ((-1 : ℝ) / ((n : ℝ) + 1)) := by
  have he : x ≤ Real.sqrt (1 + x ^ 2) :=
    (Real.sqrt_sq hx.le).symm.trans_le (Real.sqrt_le_sqrt (by linarith))
  have hp := (le_div_iff₀ (pow_pos (hx.trans_le he) (2 * n + 1))).mp ht
  have hm := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le he (2 * n + 1)) hε.le).trans hp
  rw [show 2 * n + 1 = (n + 1) + n by omega, pow_add, ← mul_assoc] at hm
  have hh : ε * x ^ (n + 1) ≤ K := le_of_mul_le_mul_right hm (pow_pos hx n)
  have hl : x ^ (n + 1) ≤ K / ε := (le_div_iff₀ hε).mpr ((mul_comm _ _).trans_le hh)
  have hr := Real.rpow_le_rpow (pow_nonneg hx.le _) hl
    (by positivity : 0 ≤ ((↑(n + 1) : ℝ)⁻¹))
  rw [Real.pow_rpow_inv_natCast hx.le (Nat.succ_ne_zero n), Real.div_rpow hK.le hε.le,
    Nat.cast_add, Nat.cast_one, div_eq_mul_inv] at hr
  rw [neg_div, one_div, Real.rpow_neg hε.le]
  exact hr

/-- The analytic part of testing with the constant height at a maximum. -/
def MaximumTest (C : ℕ → Set C(Sphere n, ℝ)) (ε : ℕ → ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ k, ∀ s ∈ C k, ∀ θ, (∀ x, s x ≤ s θ) →
    0 < s θ ∧ ε k ≤ K * s θ ^ n / (Real.sqrt (1 + s θ ^ 2)) ^ (2 * n + 1)

theorem norm_bound_of_maximum_test {A : Set C(Sphere n, ℝ)} {C : ℕ → Set C(Sphere n, ℝ)}
    {ε : ℕ → ℝ} (hε : ∀ k, 0 < ε k) (ht : MaximumTest C ε)
    (hsub : ∀ k, C k ⊆ A) (hb : UpperBoundControlsNorm A) :
    ∃ K : ℝ, ∀ k, ∀ s ∈ C k, ‖s‖ ≤ K * ε k ^ ((-1 : ℝ) / ((n : ℝ) + 1)) := by
  have : Nonempty (Sphere n) := (NormedSpace.sphere_nonempty.mpr zero_le_one).coe_sort
  obtain ⟨K, hK, hm⟩ := ht
  refine ⟨K ^ (((n : ℝ) + 1)⁻¹), fun k s hs => ?_⟩
  obtain ⟨θ, _, hθ⟩ := isCompact_univ.exists_isMaxOn univ_nonempty s.continuous.continuousOn
  have hmax (x) : s x ≤ s θ := hθ (mem_univ _)
  obtain ⟨hp, h⟩ := hm k s hs θ hmax
  exact (hb (hsub k hs) hmax).trans (max_test_bound (hε k) hp hK h)

theorem compact_of_bounded_heights {C : Set C(Sphere n, ℝ)}
    (hc : ∀ r : ℝ, 0 < r → IsCompact (C ∩ closedBall 0 r))
    {M : ℝ} (hm : ∀ s ∈ C, ‖s‖ ≤ M) : IsCompact C := by
  have h : C ⊆ closedBall (0 : C(Sphere n, ℝ)) (|M| + 1) := by
    intro s hs
    rw [mem_closedBall, dist_zero_right]
    exact (hm s hs).trans ((le_abs_self _).trans (lt_add_one _).le)
  simpa only [inter_eq_left.mpr h] using hc _ (by positivity : 0 < |M| + 1)

end KneserPoulsen
