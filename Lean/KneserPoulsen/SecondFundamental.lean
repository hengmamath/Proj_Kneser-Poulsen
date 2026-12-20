module

public import KneserPoulsen.InducedMetric

/-!
§3.1. The second fundamental form

The terms involving the derivative of the normalizing factor cancel
against the time component of db.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Hyperbolic Radial

namespace StrictSupport

variable [FiniteDimensional ℝ E] {u : E → ℝ} {p θ y : E}

def II (u : E → ℝ) (θ v w : E) :=
  ⟪fderiv ℝ (N u) θ v, fderiv ℝ (b u) θ w⟫ -
    fderiv ℝ (fun x => κ (N u x)) θ v * fderiv ℝ (fun x => u x / r u x) θ w

variable (hu : StrictSupport u) (hθ : θ ≠ 0)
include hu hθ

theorem normalTime_smooth : ContDiffAt ℝ ∞ (fun x => κ (N u x)) θ := by
  apply ((hu.sqrtR_smooth hθ).inv (hu.sqrtR_pos hθ).ne').congr_of_eventuallyEq
  exact (eventually_ne_nhds hθ).mono fun _ h => hu.κ_N h

theorem N_derivative (v : E) :
    fderiv ℝ (N u) θ v = κ (N u θ) • fderiv ℝ (gradient u) θ v +
      fderiv ℝ (fun x => κ (N u x)) θ v • gradient u θ := by
  have hd := ((hu.normalTime_smooth hθ).differentiableAt (by simp)).hasFDerivAt.smul
    (hu.diff_gradient hθ).hasFDerivAt
  have he : N u =ᶠ[𝓝 θ] (fun x => κ (N u x)) • gradient u :=
    (eventually_ne_nhds hθ).mono fun _ h => hu.N_eq h
  rw [(hd.congr_of_eventuallyEq he).fderiv]
  rfl

theorem hessian_b {F : E → ℝ} (hf : SmoothOne F) (v w : E) :
    ⟪fderiv ℝ (gradient F) θ v, fderiv ℝ (b u) θ w⟫ =
      ⟪fderiv ℝ (gradient F) θ v, w⟫ / r u θ := by
  rw [eq_div_iff (hu.r_pos hθ).ne', mul_comm, ← real_inner_smul_right,
    hu.b_scaled hθ, inner_sub_right, real_inner_smul_right, b, real_inner_smul_right,
    real_inner_comm θ (fderiv ℝ (gradient F) θ v), hf.tangent hθ]
  ring

theorem II_formula (v w : E) :
    II u θ v w = ⟪fderiv ℝ (gradient u) θ v, w⟫ / (r u θ * Real.sqrt (R u θ)) := by
  rw [II, hu.N_derivative hθ, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    hu.b_time_derivative hθ, add_sub_cancel_right, hu.hessian_b hθ hu.smoothOne, hu.κ_N hθ]
  ring

theorem II_symmetric (v w : E) : II u θ v w = II u θ w v := by
  rw [hu.II_formula hθ, hu.II_formula hθ, hu.symmetric hθ]

omit hθ in
theorem II_pos (hh : ‖θ‖ = 1) {v : E} (hv : ⟪θ,v⟫ = 0) (hne : v ≠ 0) : 0 < II u θ v v := by
  have hn := norm_pos_iff.mp (zero_lt_one.trans_eq hh.symm)
  rw [hu.II_formula hn]
  exact div_pos (hu.curvature_pos hh hv hne) (mul_pos (hu.r_pos hn) (hu.sqrtR_pos hn))

theorem N_tangent (v : E) :
    ⟪fderiv ℝ (N u) θ v, b u θ⟫ =
      fderiv ℝ (fun x => κ (N u x)) θ v * (u θ / r u θ) := by
  rw [hu.N_derivative hθ, b, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_right, hu.contact hθ,
    real_inner_comm θ (fderiv ℝ (gradient u) θ v), hu.tangent hθ]
  ring

theorem N_orthogonal (v : E) :
    ⟪N u θ, fderiv ℝ (N u) θ v⟫ =
      κ (N u θ) * fderiv ℝ (fun x => κ (N u x)) θ v := by
  have ht := (Stokes.directional ((hu.normalTime_smooth hθ).differentiableAt (by simp)) v).pow 2
  have hs := (Stokes.directional ((hu.N_smooth hθ).differentiableAt (by simp)) v).norm_sq.const_add
    (1 : ℝ)
  have he := (ht.congr_of_eventuallyEq (Eventually.of_forall (fun t =>
    (κ_sq (N u (θ + t • v))).symm))).unique hs
  simp only [zero_smul, add_zero, Nat.cast_ofNat, Nat.reduceSub, pow_one] at he
  linarith

end StrictSupport
end KneserPoulsen
