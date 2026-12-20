module

public import KneserPoulsen.UniformVariation

/-!
§5. The cost is locally Lipschitz in the uniform norm

A fixed smooth translation is allowed to move the segment out of
the admissible set. The estimate still uses only the uniform distance
between the original heights, not the size of their derivatives.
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

open Metric
open scoped NNReal

def ballClass (R : ℝ) := P.admissible ∩ closedBall (0 : C(Sphere n, ℝ)) R

theorem ballClass_iff {R : ℝ} : s ∈ P.ballClass R ↔ s ∈ P.admissible ∧ ‖s‖ ≤ R := by
  simp [ballClass]

theorem ballClass_convex (hl : P.LinearHeights) (R : ℝ) : Convex ℝ (P.ballClass R) :=
  (P.smoothClass_convex (P.affine_of_linear hl) le_rfl).inter (convex_closedBall 0 R)

theorem cost_lipschitz (hl : P.LinearHeights) (h : P.LineVariation m) (R : ℝ)
    {u : C(Sphere n, ℝ)} (hu : u ∈ P.smooth) :
    ∃ C : ℝ≥0, LipschitzOnWith C (fun f => P.smoothCost m (f+u)) (P.ballClass R) := by
  obtain ⟨C,hC,hb⟩ := P.perturbed_variation m hl h R hu hu
  refine ⟨⟨C,hC.le⟩, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro f hf g hg
  have hs := P.add_smooth hl hf.1.1 hu
  have hd := h _ hs _ (P.sub_smooth hl hg.1.1 hf.1.1)
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope _ _ zero_lt_one
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
  have hm := (P.ballClass_iff.mp ((P.ballClass_convex hl R).add_smul_sub_mem hf hg
    (Ioo_subset_Icc_self ht)))
  have ha := (hb _ hm.1 hm.2 0 (by simp) (g-f)).1
  simp only [sub_zero, div_one, zero_smul, one_smul, add_zero] at he
  rw [show f + u + t • (g-f) = f + t • (g-f) + u by abel,
    show f + u + (g-f) = g + u by abel] at he
  rw [Real.dist_eq, abs_sub_comm, ← he, abs_neg, dist_comm f g, dist_eq_norm]
  exact ha

omit [IsFiniteMeasure m] in
theorem cost_quotient {u v : C(Sphere n, ℝ)} (hl : P.LinearHeights) (h : P.LineVariation m)
    (hs : s ∈ P.admissible) (hu : u ∈ P.smooth) (hv : v ∈ P.smooth) (ht : 0 < t) :
    ∃ r ∈ Ioo (0:ℝ) t, (P.smoothCost m (s+u) - P.smoothCost m (s+(u+t • v))) / t =
      P.oneForm m (s+u+r • v) v := by
  have hd := h _ (P.add_smooth hl hs.1 hu) _ hv
  obtain ⟨r,hr,he⟩ := exists_hasDerivAt_eq_slope _ _ ht
    (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => hd x)
  simp only [sub_zero, zero_smul, add_zero, add_assoc] at he
  refine ⟨r,hr,?_⟩
  rw [add_assoc, ← neg_inj, he, ← neg_div, neg_sub]

end SmoothShifts
end KneserPoulsen
