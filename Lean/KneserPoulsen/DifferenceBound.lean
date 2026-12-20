module

public import KneserPoulsen.DifferenceLimit
public import KneserPoulsen.RadialKernel

/-!
The lower quadratic bound gives a uniform lower bound on the constant-coefficient differences.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Radial

variable {H F : E → ℝ} {x θ : E}

namespace LinearTest

variable (L : LinearTest E n) {a t d : ℝ} {q : E} {Z : E →L[ℝ] E}

open Metric MeasureTheory

variable [FiniteDimensional ℝ E] {K R η : ℝ}

theorem lower_bound (hc : Continuous H) (h : LowerBound H K) (R : ℝ) :
    ∃ C : ℝ, ∀ x, ‖x‖ ≤ R → ∀ t : ℝ, 0 < t → t ≤ 1 → -C ≤ L.difference H x t := by
  let Z := -K • ContinuousLinearMap.id ℝ E
  let g := fun z : E × E × ℝ =>
    L.value (H z.1) z.2.1 Z + z.2.2 * ⟪Z L.w,L.w⟫ / 2
  have hg : Continuous g := by unfold g value; fun_prop
  have hm := (isCompact_closedBall (0 : E) R).prod
    ((isCompact_closedBall (0 : E) (K*R)).prod (isCompact_Icc (a := (0:ℝ)) (b := 1)))
  obtain ⟨C,hC⟩ := hm.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨C,fun x hx t ht ht' => ?_⟩
  obtain ⟨q,hq,hs⟩ := h.2 x
  have hq' := hq.trans (mul_le_mul_of_nonneg_left hx h.1.le)
  have hb := hC (x,q,t) ⟨by simpa using hx,by simpa using hq',ht.le,ht'⟩
  have he (z : E) : quadraticTest x (H x) q Z z ≤ H z := by
    simp only [quadraticTest,Z,smul_apply,ContinuousLinearMap.id_apply,
      real_inner_smul_left,real_inner_self_eq_norm_sq]
    linarith [hs z]
  refine le_trans ?_ (L.difference_le ht (H := quadraticTest x (H x) q Z)
    (F := H) (quadraticTest_at _ _ _ _) (fun _ => he _) (fun _ => he _) (he _))
  rw [L.quadratic ht]
  exact (abs_le.mp hb).1

variable [MeasurableSpace E] [BorelSpace E] (φ : RadialKernel E η)

def smooth (H : E → ℝ) (z : E) := φ.average H z 1

theorem smooth_eq (H : E → ℝ) (z : E) :
    smooth φ H z = ∫ y, φ.density y * H (z-y) := by simp only [smooth,RadialKernel.average,one_smul]

theorem smooth_contDiff (hc : Continuous H) : ContDiff ℝ ∞ (smooth φ H) := φ.smooth_average_one hc

theorem shifted_integrable (hc : Continuous H) (z : E) :
    Integrable (fun y => φ.density y * H (z-y)) :=
  φ.integrable_mul (hc.comp (continuous_const.sub continuous_id))

end LinearTest
end Radial
end KneserPoulsen
