module

public import KneserPoulsen.FlatGradient

/-!
§10.3. Euclidean derivatives of the homogeneous deficit on the sphere
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Hyperbolic Radial StrictSupport

namespace RegularSupport

variable [FiniteDimensional ℝ E] {u : E → ℝ} {x θ : E}

omit [FiniteDimensional ℝ E] in
theorem smoothOne (hu : RegularSupport u) : SmoothOne u :=
  ⟨fun _ ht => hu.homogeneous ht.le, hu.smooth⟩

omit [FiniteDimensional ℝ E] in
theorem deficit_smooth (hu : RegularSupport u) : SmoothOne (deficit u) := by
  refine ⟨?_,fun y hy => (contDiffAt_norm ℝ hy).sub (hu.smooth y hy)⟩
  intro t ht y
  simp only [deficit, norm_smul_of_nonneg ht.le, hu.homogeneous ht.le, smul_eq_mul, mul_sub]

variable (hu : RegularSupport u)
include hu

theorem deficit_gradient (hx : x ≠ 0) :
    gradient (deficit u) x = normalize x - gradient u x := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left, inner_sub_left, inner_gradient_left]
  exact DFunLike.congr_fun ((norm_derivative hx).sub (hu.smoothOne.diff hx).hasFDerivAt).fderiv v

theorem deficit_gradient_unit (hx : ‖x‖ = 1) :
    gradient (deficit u) x = x - gradient u x := by
  rw [hu.deficit_gradient (norm_pos_iff.mp (zero_lt_one.trans_eq hx.symm)),
    normalize_eq_self_of_norm_eq_one hx]

theorem deficit_hessian (hx : ‖x‖ = 1) (v : E) :
    fderiv ℝ (gradient (deficit u)) x v =
      v - ⟪x,v⟫ • x - fderiv ℝ (gradient u) x v := by
  have hn := norm_pos_iff.mp (zero_lt_one.trans_eq hx.symm)
  have hd : DifferentiableAt ℝ NormedSpace.normalize x :=
    (show ContDiffAt ℝ ∞ NormedSpace.normalize x from
      ((contDiffAt_norm ℝ hn).inv (norm_ne_zero_iff.mpr hn)).smul contDiffAt_id).differentiableAt
        (by simp)
  have he : gradient (deficit u) =ᶠ[𝓝 x] NormedSpace.normalize - gradient u :=
    (eventually_ne_nhds hn).mono fun _ hy => hu.deficit_gradient hy
  have ht := (norm_derivative_unit hx).smul hd.hasFDerivAt
  have hid : (norm : E → ℝ) • NormedSpace.normalize = id := funext (fun y : E => norm_smul_normalize y)
  rw [hid] at ht
  have hv := DFunLike.congr_fun (ht.unique (hasFDerivAt_id (𝕜 := ℝ) x)) v
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, hx, one_smul,
    innerSL_apply_apply, normalize_eq_self_of_norm_eq_one hx, ContinuousLinearMap.id_apply] at hv
  rw [he.fderiv_eq, (hd.hasFDerivAt.sub (hu.smoothOne.diff_gradient hn).hasFDerivAt).fderiv,
    sub_apply, eq_sub_of_add_eq hv]

theorem plateau_derivatives (hx : ‖x‖ = 1) (h : u x = 1) :
    gradient u x = x ∧ ∀ v : E, fderiv ℝ (gradient u) x v = v - ⟪x,v⟫ • x := by
  obtain ⟨h₁,h₂⟩ := hu.flat_deficit hx h
  have hn := norm_pos_iff.mp (zero_lt_one.trans_eq hx.symm)
  constructor
  · symm
    apply sub_eq_zero.mp
    rw [← hu.deficit_gradient_unit hx]
    apply (toDual ℝ E).injective
    rw [toDual_gradient, h₁, map_zero]
  intro v
  symm
  apply sub_eq_zero.mp
  rw [← hu.deficit_hessian hx]
  apply ext_inner_right ℝ
  intro w
  rw [hu.deficit_smooth.derivative_contact hn, h₂, zero_apply, zero_apply, inner_zero_left]

theorem near_plateau (hx : ‖x‖ = 1) (h : u x = 1) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ y in 𝓝 x, ‖gradient (deficit u) y‖ ^ 2 ≤ C * deficit u y := by
  obtain ⟨h₁,h₂⟩ := hu.flat_deficit hx h
  exact flat_gradient hu.deficit_smooth.smooth (fun y => sub_nonneg.mpr
    ((_root_.abs_le.mp (hu.abs_le y)).2)) (norm_pos_iff.mp (zero_lt_one.trans_eq hx.symm)) h₁ h₂ hC

end RegularSupport
end KneserPoulsen
