module

public import KneserPoulsen.SecondFundamental

/-!
§3.1–2. Ambient lift of a height

The lift lies in the orthogonal complement of N. Its pairing with b
is the height, and its pairing with db is the differential of the height.
We compute the tangential part of its derivative in the same coordinates.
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

def liftTime (u F : E → ℝ) (θ : E) := ⟪gradient u θ, gradient F θ⟫ / R u θ

def liftSpace (u F : E → ℝ) (θ : E) :=
  gradient F θ + liftTime u F θ • gradient u θ

/-- Tangential derivative of the lift of F/r. -/
def W (u F : E → ℝ) (θ v w : E) :=
  ⟪fderiv ℝ (liftSpace u F) θ v, fderiv ℝ (b u) θ w⟫ -
    fderiv ℝ (liftTime u F) θ v * fderiv ℝ (fun x => u x / r u x) θ w

variable {F : E → ℝ} (hu : StrictSupport u) (hθ : θ ≠ 0)

include hu hθ

theorem liftTime_eq (F : E → ℝ) :
    liftTime u F θ = κ (N u θ) * ⟪N u θ, gradient F θ⟫ := by
  have h := congrArg (fun x : E => ⟪x, gradient F θ⟫) (hu.N_eq hθ)
  rw [real_inner_smul_left] at h
  rw [h, ← mul_assoc, ← sq, hu.κ_N hθ, inv_pow, Real.sq_sqrt (hu.R_pos hθ).le, liftTime,
    div_eq_inv_mul]

theorem liftSpace_eq (F : E → ℝ) :
    liftSpace u F θ = boostLinear (N u θ) (boostLinear (N u θ) (gradient F θ)) := by
  rw [boostLinear_twice, liftSpace, hu.liftTime_eq hθ, mul_comm, mul_smul,
    ← hu.N_eq hθ]

theorem lift_orthogonal (F : E → ℝ) :
    ⟪N u θ, liftSpace u F θ⟫ = κ (N u θ) * liftTime u F θ := by
  rw [hu.liftSpace_eq hθ, boostLinear_tangent, boostLinear_tangent, hu.liftTime_eq hθ]

variable (hf : SmoothOne F)
include hf

theorem lift_height :
    ⟪liftSpace u F θ, b u θ⟫ - liftTime u F θ * (u θ / r u θ) = F θ / r u θ := by
  rw [liftSpace, inner_add_left, real_inner_smul_left, b, real_inner_smul_right,
    real_inner_smul_right, hf.contact hθ, hu.contact hθ]
  ring

theorem lift_gradient (v : E) :
    ⟪liftSpace u F θ, fderiv ℝ (b u) θ v⟫ -
      liftTime u F θ * fderiv ℝ (fun x => u x / r u x) θ v =
      fderiv ℝ (fun x => F x / r u x) θ v := by
  rw [liftSpace, inner_add_left, real_inner_smul_left, hu.b_time_derivative hθ,
    add_sub_cancel_right, hu.height_derivative hθ hf]

theorem liftTime_smooth : ContDiffAt ℝ ∞ (liftTime u F) θ :=
  ((hu.smooth_gradient hθ).inner ℝ (hf.smooth_gradient hθ)).div
    (contDiffAt_const.sub ((hu.smooth_gradient hθ).norm_sq ℝ)) (hu.R_pos hθ).ne'

theorem liftSpace_smooth : ContDiffAt ℝ ∞ (liftSpace u F) θ :=
  (hf.smooth_gradient hθ).add ((hu.liftTime_smooth hθ hf).smul (hu.smooth_gradient hθ))

theorem liftSpace_derivative (v : E) :
    fderiv ℝ (liftSpace u F) θ v = fderiv ℝ (gradient F) θ v +
      (liftTime u F θ • fderiv ℝ (gradient u) θ v +
        fderiv ℝ (liftTime u F) θ v • gradient u θ) := by
  have hd := (hf.diff_gradient hθ).hasFDerivAt.add
    (((hu.liftTime_smooth hθ hf).differentiableAt (by simp)).hasFDerivAt.smul
      (hu.diff_gradient hθ).hasFDerivAt)
  exact DFunLike.congr_fun hd.fderiv v

theorem lift_derivative_tangent (v : E) :
    ⟪fderiv ℝ (liftSpace u F) θ v, b u θ⟫ = fderiv ℝ (liftTime u F) θ v * (u θ / r u θ) := by
  rw [hu.liftSpace_derivative hθ hf, b, real_inner_smul_right,
    inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_comm θ (fderiv ℝ (gradient F) θ v), hf.tangent hθ,
    real_inner_comm θ (fderiv ℝ (gradient u) θ v), hu.tangent hθ, hu.contact hθ]
  ring

theorem W_formula (v w : E) :
    W u F θ v w = (⟪fderiv ℝ (gradient F) θ v, w⟫ +
      liftTime u F θ * ⟪fderiv ℝ (gradient u) θ v, w⟫) / r u θ := by
  rw [W, hu.liftSpace_derivative hθ hf, inner_add_left, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, hu.b_time_derivative hθ, hu.hessian_b hθ hf, hu.hessian_b hθ hu.smoothOne]
  ring

theorem W_symmetric (v w : E) : W u F θ v w = W u F θ w v := by
  rw [hu.W_formula hθ hf, hu.W_formula hθ hf, hu.symmetric hθ, hf.symmetric hθ]

end StrictSupport
end KneserPoulsen
