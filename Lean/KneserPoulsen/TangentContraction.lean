module

public import KneserPoulsen.LiftCostLimit
public import KneserPoulsen.HeightTheory

/-!
§10.3. The tangential derivative of a contraction

We only assume a smooth representative on the sphere. No Lipschitz
estimate is imposed on its values off the sphere.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

open Hyperbolic Radial Flat

open StrictSupport

namespace Lift

variable {u : Space (n+1) → ℝ} {p θ : Space (n+1)}

theorem tangent_path (x : Sphere n) {v : Space (n+1)} (hv : ⟪x.val,v⟫ = 0) :
    ∃ c : ℝ → Sphere n, c 0 = x ∧ HasDerivAt (fun t => (c t).val) v 0 := by
  let c (t : ℝ) := x.val + t • v
  have h : HasDerivAt c v 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x.val)
  have hc : c 0 = x.val := by simp [c]
  have hx := norm_eq_of_mem_sphere x
  have hn := ne_zero_of_mem_unit_sphere x
  have hd := (norm_derivative_unit hx).comp_hasDerivAt_of_eq 0 h hc.symm
  have he : (fun t => (direction (c t)).val) =ᶠ[𝓝 0] fun t => normalize (c t) := by
    have ht := h.continuousAt.tendsto
    rw [hc] at ht
    exact (ht.eventually (eventually_ne_nhds hn)).mono fun t ht' => direction_val ht'
  refine ⟨fun t => direction (c t), ?_, he.hasDerivAt_iff.mpr ?_⟩
  · exact Subtype.ext (by dsimp only; rw [hc,direction_val hn,normalize_eq_self_of_norm_eq_one hx])
  · have h₁ := (hd.inv (by simp [hc,hx])).smul h
    simp only [Pi.inv_apply, Function.comp_apply, hc, hx, inv_one, one_smul,
      innerSL_apply_apply, hv, neg_zero, zero_div, zero_smul, add_zero] at h₁
    exact h₁

variable {f : Sphere n → Sphere n} {F : Space (n+1) → Space (n+1)}

theorem tangent_contraction (hf : ∀ x : Sphere n, ContDiffAt ℝ ∞ F x.val ∧ F x.val = (f x).val)
    (hl : LipschitzWith 1 f) (x : Sphere n) {v : Space (n+1)} (hv : ⟪x.val,v⟫ = 0) :
    ⟪F x.val,fderiv ℝ F x.val v⟫ = 0 ∧ ‖fderiv ℝ F x.val v‖ ≤ ‖v‖ := by
  obtain ⟨c,hc,hd⟩ := tangent_path x hv
  have he := ((hf x).1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hd
    (by rw [hc])
  constructor
  · have hnorm : (fun t => ‖F (c t).val‖ ^ 2) = fun _ => (1 : ℝ) := by
      funext t
      rw [(hf _).2, norm_eq_of_mem_sphere, one_pow]
    have h := he.norm_sq
    simp only [Function.comp_apply, hnorm, hc] at h
    exact (mul_eq_zero.mp (h.unique (hasDerivAt_const _ _))).resolve_left (by norm_num)
  · apply le_of_tendsto_of_tendsto he.tendsto_slope_zero_right.norm hd.tendsto_slope_zero_right.norm
    refine Eventually.of_forall fun t => ?_
    simp only [Function.comp_apply, norm_smul, zero_add, (hf _).2]
    have h := hl.dist_le_mul (c t) (c 0)
    simp only [NNReal.coe_one, one_mul, Subtype.dist_eq, dist_eq_norm_sub] at h
    exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

end Lift
end KneserPoulsen
