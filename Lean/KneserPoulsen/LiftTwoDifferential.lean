module

public import KneserPoulsen.LiftTwoContinuity

/-!
Ambient first derivative and full Hessian of the degree-two extension.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

open Hyperbolic Radial Flat

namespace StrictSupport

variable {u : Space (n+1) → ℝ} {p θ : Space (n+1)}

variable {s : C(Sphere n,ℝ)} (hs : s ∈ heights u)

include hs

theorem liftTwo_gradient (hθ : θ ≠ 0) :
    gradient (liftTwo u s) θ = ‖θ‖ • gradient (extension u s) θ +
      extension u s θ • normalize θ := by
  have hd := (norm_derivative hθ).mul (SmoothOne.diff hs hθ).hasFDerivAt
  change HasFDerivAt (liftTwo u s) _ θ at hd
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left,hd.fderiv,inner_add_left,real_inner_smul_left,
    real_inner_smul_left,inner_gradient_left]
  rfl

theorem liftTwo_hessian (hh : ‖θ‖ = 1) (v : Space (n+1)) :
    ⟪fderiv ℝ (gradient (liftTwo u s)) θ v,v⟫ =
      ⟪fderiv ℝ (gradient (extension u s)) θ v,v⟫ +
      2 * ⟪θ,v⟫ * ⟪gradient (extension u s) θ,v⟫ +
      extension u s θ * (‖v‖^2 - ⟪θ,v⟫^2) := by
  have hn := norm_pos_iff.mp (zero_lt_one.trans_eq hh.symm)
  have he : gradient (liftTwo u s) =ᶠ[𝓝 θ] fun z =>
      ‖z‖ • gradient (extension u s) z + extension u s z • normalize z :=
    (eventually_ne_nhds hn).mono fun _ h => liftTwo_gradient hs h
  have h₁ := (norm_derivative_unit hh).smul (SmoothOne.diff_gradient hs hn).hasFDerivAt
  have h₂ := (SmoothOne.diff hs hn).hasFDerivAt.smul
    ((smooth_normalize hn).differentiableAt (by simp)).hasFDerivAt
  have hd := h₁.add h₂
  change HasFDerivAt (fun z => ‖z‖ • gradient (extension u s) z +
    extension u s z • normalize z) _ θ at hd
  rw [he.fderiv_eq, hd.fderiv]
  simp only [add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,
    diff_normalize hn,hh,normalize_eq_self_of_norm_eq_one hh,inv_one,one_smul,
    inner_add_left,real_inner_smul_left,inner_sub_left,real_inner_self_eq_norm_sq,inner_gradient_left]
  ring

end StrictSupport
end KneserPoulsen
