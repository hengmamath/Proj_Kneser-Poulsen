module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# §11.1. Gram inequalities and one-point extension

Separation takes place in the finite-dimensional coordinate space of constraints.
The separating functional is nonnegative on every coordinate direction. Testing
it on a normalized positive combination of the target vectors gives a contradiction.
-/

@[expose] public section
noncomputable section
open Set Metric
open scoped RealInnerProductSpace

namespace KneserPoulsen

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι]

/-- The last inequality in the separation argument, before taking square roots. -/
theorem gram_norm_le (p q : ι → E) (hpq : ∀ i j, ⟪p i, p j⟫ ≤ ⟪q i, q j⟫)
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ‖∑ i, a i • p i‖ ≤ ‖∑ i, a i • q i‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hpq j i) (ha j)) (ha i)

/-- Coordinates of a functional bounded below on the upper orthant. -/
private theorem orthant_weights (f : (ι → ℝ) →L[ℝ] ℝ) (b : ι → ℝ) (v : ℝ)
    (hf : ∀ y ∈ Ici b, v < f y) :
    ∃ a : ι → ℝ, (∀ i, 0 ≤ a i) ∧ ∀ y : ι → ℝ, f y = ∑ i, a i * y i := by
  classical
  let a (i : ι) := f (Pi.single i 1)
  refine ⟨a, ?_, ?_⟩
  · intro i
    by_contra! hi
    let t := (v - f b) / a i
    have ht : 0 ≤ t := div_nonneg_of_nonpos (sub_nonpos.mpr (hf b self_mem_Ici).le) hi.le
    have hy : b + t • (Pi.single i 1 : ι → ℝ) ∈ Ici b :=
      mem_Ici.mpr (le_add_of_nonneg_right (smul_nonneg ht (Pi.single_nonneg.mpr zero_le_one)))
    have hlt := hf _ hy
    rw [map_add, map_smul, smul_eq_mul] at hlt
    have heq : t * a i = v - f b := div_mul_cancel₀ _ hi.ne
    change v < f b + t * a i at hlt
    linarith
  · intro y
    calc
      f y = f (∑ i, Pi.single i (y i)) := by rw [Finset.univ_sum_single]
      _ = _ := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        have h : (Pi.single i (y i) : ι → ℝ) = y i • Pi.single i 1 := by
          rw [← Pi.single_smul', smul_eq_mul, mul_one]
        rw [h, map_smul, smul_eq_mul, mul_comm]

private theorem unit_ball_support (x : E) :
    ∃ w : E, ‖w‖ ≤ 1 ∧ ⟪x, w⟫ = ‖x‖ := by
  by_cases hx : x = 0
  · exact ⟨0, by simp, by simp [hx]⟩
  have hn := norm_ne_zero_iff.mpr hx
  refine ⟨‖x‖⁻¹ • x, ?_, ?_⟩
  · simp [norm_smul, hn]
  · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      inv_mul_cancel₀ hn, one_mul]

/-- Existence of the vector in the closed unit ball in equation (11.2).
Neither containment in a hemisphere nor a unit-norm condition on the data is needed. -/
theorem extend_to_ball [FiniteDimensional ℝ E] (p q : ι → E)
    (hpq : ∀ i j, ⟪p i, p j⟫ ≤ ⟪q i, q j⟫) (x : E) (hx : ‖x‖ ≤ 1) :
    ∃ w : E, ‖w‖ ≤ 1 ∧ ∀ i, ⟪p i, x⟫ ≤ ⟪q i, w⟫ := by
  let T : E →L[ℝ] (ι → ℝ) := ContinuousLinearMap.pi (fun i => innerSL ℝ (q i))
  let b (i : ι) := ⟪p i, x⟫
  let S := T '' closedBall 0 1
  have hc : Convex ℝ S := (convex_closedBall (0 : E) 1).linear_image T.toLinearMap
  have hk : IsCompact S := (isCompact_closedBall (0 : E) 1).image T.continuous
  by_cases hd : Disjoint S (Ici b)
  · obtain ⟨f, u, v, hu, huv, hv⟩ :=
      geometric_hahn_banach_compact_closed hc hk (convex_Ici b) isClosed_Ici hd
    obtain ⟨a, ha, hf⟩ := orthant_weights f b v hv
    obtain ⟨w, hw, hweq⟩ := unit_ball_support (∑ i, a i • q i)
    have hstrict : f (T w) < f b :=
      (hu _ ⟨w, mem_closedBall_zero_iff.mpr hw, rfl⟩).trans (huv.trans (hv b self_mem_Ici))
    have hle : f b ≤ f (T w) := calc
      f b = ⟪∑ i, a i • p i, x⟫ := by rw [hf]; simp [b, sum_inner, real_inner_smul_left]
      _ ≤ ‖∑ i, a i • p i‖ * ‖x‖ := (abs_le.mp (abs_real_inner_le_norm _ _)).2
      _ ≤ ‖∑ i, a i • p i‖ := mul_le_of_le_one_right (norm_nonneg _) hx
      _ ≤ ‖∑ i, a i • q i‖ := gram_norm_le p q hpq a ha
      _ = ⟪∑ i, a i • q i, w⟫ := hweq.symm
      _ = f (T w) := by rw [hf]; simp [T, sum_inner, real_inner_smul_left]
    exact (not_lt_of_ge hle hstrict).elim
  · obtain ⟨_, ⟨w, hw, rfl⟩, hb⟩ := not_disjoint_iff.mp hd
    exact ⟨w, mem_closedBall_zero_iff.mp hw, hb⟩

end KneserPoulsen
