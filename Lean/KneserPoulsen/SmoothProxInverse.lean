module

public import KneserPoulsen.ProxDerivative

/-!
Inverse derivatives and the orientation of the proximal change of variables at regular points.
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

variable [FiniteDimensional ℝ E] {K δ : ℝ}

namespace TwoBound

variable (h : TwoBound H K)
include h

variable (hδ : 0 < δ) (hk : δ*K ≤ 1/4)
include hδ hk

omit hδ hk in
theorem forward_continuous (δ : ℝ) : Continuous (forward H δ) :=
  continuous_id.add (continuous_const.smul h.gradient_continuous)

omit hδ hk in
theorem forward_deriv (hx : x ≠ 0) :
    HasFDerivAt (forward H δ)
      (ContinuousLinearMap.id ℝ E + δ • fderiv ℝ (gradient H) x) x :=
  (hasFDerivAt_id _).add
    (((smooth_gradient_at (h.smooth _ hx)).differentiableAt (by simp)).hasFDerivAt.const_smul δ)

variable {y : E} {A : E →L[ℝ] E}

theorem inverse_deriv (hy : y ≠ 0) (ha : HasFDerivAt (prox H δ) A y) (v : E) :
    A ((ContinuousLinearMap.id ℝ E + δ • fderiv ℝ (gradient H) (prox H δ y)) v) = v := by
  have he := h.right_inverse hδ hk y
  have ha' : HasFDerivAt (prox H δ) A (forward H δ (prox H δ y)) := by rwa [he]
  have hh := ha'.comp _ (h.forward_deriv (δ := δ) ((h.proximal hδ hk).nonzero hy))
  rw [show prox H δ ∘ forward H δ = id from funext (h.left_inverse hδ hk)] at hh
  exact DFunLike.congr_fun (hh.unique (hasFDerivAt_id _)) v

theorem jacobian_pos (hy : y ≠ 0) (ha : HasFDerivAt (prox H δ) A y) : 0 < A.det := by
  have hs : Function.Surjective A.toLinearMap := fun v => ⟨_,h.inverse_deriv hδ hk hy ha v⟩
  have hi : Function.Injective A.toLinearMap := LinearMap.injective_iff_surjective.mpr hs
  exact lt_of_le_of_ne (det_nonnegative ((h.proximal hδ hk).nonnegative ha))
    (Ne.symm (det_ne_zero (fun v hv => hi (hv.trans A.map_zero.symm))))

theorem inverse_symmetric (hy : y ≠ 0) (v w : E) :
    ⟪(ContinuousLinearMap.id ℝ E + δ • fderiv ℝ (gradient H) (prox H δ y)) v,w⟫ =
    ⟪(ContinuousLinearMap.id ℝ E + δ • fderiv ℝ (gradient H) (prox H δ y)) w,v⟫ := by
  simp only [add_apply,smul_apply,ContinuousLinearMap.id_apply,inner_add_left,real_inner_smul_left]
  rw [symmetric_hessian (h.smooth _ ((h.proximal hδ hk).nonzero hy)) v w, real_inner_comm w v]

end TwoBound
end Radial
end KneserPoulsen
