module

public import KneserPoulsen.MassBound

/-!
§5. Bounds for the smooth cost and for all forward masses on bounded sets

The exponential factor gives a monotone quantity along every positive
ray. A bounded height rises above z after a uniformly bounded shift.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology ContDiff Matrix.Norms.L2Operator

namespace KneserPoulsen

open Garding Matrix

variable {n : ℕ} {γ ε d t : ℝ}

namespace SmoothShifts

variable (P : SmoothShifts n) {s w : C(Sphere n, ℝ)}

open MeasureTheory

variable (m : Measure (Sphere n)) [IsFiniteMeasure m]

theorem cost_le_forward (h : P.LineVariation m) (hs : s ∈ P.admissible) (ht : 0 ≤ t) :
    P.smoothCost m s ≤ Real.exp (t * P.massFactor) * P.smoothCost m (s + t • P.z) := by
  let f := fun r : ℝ => Real.exp (r * P.massFactor) * P.smoothCost m (s + r • P.z)
  let g := fun r : ℝ => Real.exp (r * P.massFactor) *
    (P.massFactor * P.smoothCost m (s + r • P.z) - P.smoothMass m (s + r • P.z))
  have hd (r : ℝ) : HasDerivAt f (g r) r := by
    unfold f g
    convert (((hasDerivAt_id' r).mul_const P.massFactor).exp.mul (P.shift_deriv m h hs.1 r))
      using 1
    ring
  have hm : MonotoneOn f (Icc (0:ℝ) t) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun r _ => (hd r).continuousAt.continuousWithinAt)
      (fun r _ => (hd r).hasDerivWithinAt)
      (fun r hr => mul_nonneg (Real.exp_pos _).le
        (sub_nonneg.mpr (P.mass_le_cost m h (P.shift hs (interior_subset hr).1))))
  simpa only [f, zero_mul, Real.exp_zero, one_mul, zero_smul, add_zero] using
    hm (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht

theorem z_floor : ∃ b : ℝ, 0 < b ∧ ∀ x, b ≤ P.z x := by
  obtain ⟨b, hb, he⟩ := isCompact_univ.exists_forall_le' P.z.continuous.continuousOn
    (fun x _ => P.positive x)
  exact ⟨b, hb, fun x => he x (mem_univ _)⟩

theorem forward_above (R : ℝ) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ s : C(Sphere n, ℝ), ‖s‖ ≤ R → ∀ x, P.z x ≤ (s + t • P.z) x := by
  obtain ⟨b, hb, he⟩ := P.z_floor
  refine ⟨1 + |R| / b, by positivity, fun s hs x => ?_⟩
  have hl := ((s.norm_coe_le_norm x).trans hs).trans (le_abs_self _)
  rw [Real.norm_eq_abs] at hl
  have hv := mul_le_mul_of_nonneg_left (he x) (show 0 ≤ |R| / b by positivity)
  rw [div_mul_cancel₀ _ hb.ne'] at hv
  change P.z x ≤ s x + (1 + |R| / b) * P.z x
  linarith [(abs_le.mp hl).1]

theorem cost_bound (h : P.LineVariation m) (hl : P.LinearHeights) (R : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ P.admissible, ‖s‖ ≤ R → P.smoothCost m s ≤ C := by
  obtain ⟨r, hr, he⟩ := P.forward_above R
  have hb := P.smoothCost_nonneg m P.z_mem
  refine ⟨Real.exp (r * P.massFactor) * P.smoothCost m P.z + 1, by positivity, ?_⟩
  intro s hs hs'
  exact (P.cost_le_forward m h hs hr).trans ((mul_le_mul_of_nonneg_left
    (P.smooth_order m (P.affine_of_linear hl) (h.first hl) P.z_mem (P.shift hs hr) (he _ hs'))
    (Real.exp_pos _).le).trans (lt_add_one _).le)

theorem forward_mass_bound (h : P.LineVariation m) (hl : P.LinearHeights) (R : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ P.admissible, ‖s‖ ≤ R → ∀ t : ℝ, 0 ≤ t →
      P.smoothMass m (s + t • P.z) ≤ C := by
  obtain ⟨C, hc, he⟩ := P.cost_bound m h hl R
  refine ⟨P.massFactor * C, mul_pos P.massFactor_pos hc, ?_⟩
  intro s hs hs' t ht
  refine (P.mass_le_cost m h (P.shift hs ht)).trans
    (mul_le_mul_of_nonneg_left (le_trans ?_ (he _ hs hs')) P.massFactor_pos.le)
  apply P.smooth_order m (P.affine_of_linear hl) (h.first hl) hs (P.shift hs ht)
  intro x
  exact le_add_of_nonneg_right (mul_nonneg ht (P.positive x).le)

end SmoothShifts
end KneserPoulsen
