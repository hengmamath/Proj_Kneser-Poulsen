module

public import KneserPoulsen.TangentFrame

/-!
§3.1. The differential of the supporting plane

The derivative of F/r in direction v is the pairing of the Euclidean
gradient of F with the spatial derivative of b.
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

variable (hu : StrictSupport u) (hθ : θ ≠ 0)
include hu hθ

theorem r_derivative (v : E) :
    fderiv ℝ (r u) θ v = (⟪θ, v⟫ - u θ * fderiv ℝ u θ v) / r u θ := by
  have h := ((hasStrictFDerivAt_norm_sq θ).hasFDerivAt.sub
    ((hu.diff hθ).hasFDerivAt.pow 2)).sqrt (hu.r_sq_pos hθ).ne'
  have he : fderiv ℝ (r u) θ = _ := h.fderiv
  rw [he]
  simp only [smul_apply, sub_apply, innerSL_apply_apply, Pi.sub_apply, nsmul_eq_mul,
    smul_eq_mul, r]
  ring

theorem b_smooth : ContDiffAt ℝ ∞ (b u) θ :=
  ((hu.r_smooth hθ).inv (hu.r_pos hθ).ne').smul contDiffAt_id

theorem b_diff : DifferentiableAt ℝ (b u) θ := (hu.b_smooth hθ).differentiableAt (by simp)

theorem b_derivative (v : E) :
    r u θ • fderiv ℝ (b u) θ v + fderiv ℝ (r u) θ v • b u θ = v := by
  have h := ((hu.r_smooth hθ).differentiableAt (by simp)).hasFDerivAt.smul
    (hu.b_diff hθ).hasFDerivAt
  have he : r u • b u =ᶠ[𝓝 θ] id := by
    filter_upwards [eventually_ne_nhds hθ] with x hx
    exact smul_inv_smul₀ (hu.r_pos hx).ne' x
  exact DFunLike.congr_fun ((h.congr_of_eventuallyEq he.symm).unique
    (hasFDerivAt_id (𝕜 := ℝ) θ)) v

theorem b_radial : fderiv ℝ (b u) θ θ = 0 := by
  have he : DegreeZero (b u) := by
    intro t ht x
    rw [b, hu.r_homogeneous _ ht, smul_eq_mul, mul_inv, mul_comm, mul_smul,
      inv_smul_smul₀ ht.ne']
    rfl
  exact he.euler (hu.b_diff hθ)

theorem height_derivative {F : E → ℝ} (hf : SmoothOne F) (v : E) :
    fderiv ℝ (fun x => F x / r u x) θ v = ⟪gradient F θ, fderiv ℝ (b u) θ v⟫ := by
  have hd := (Stokes.directional (hf.diff_gradient hθ) v).inner ℝ
    (Stokes.directional (hu.b_diff hθ) v)
  have he : (fun t : ℝ => F (θ + t • v) / r u (θ + t • v)) =ᶠ[𝓝 0]
      fun t : ℝ => ⟪gradient F (θ + t • v), b u (θ + t • v)⟫ := by
    have ht : Tendsto (fun t : ℝ => θ + t • v) (𝓝 0) (𝓝 θ) := by
      simpa using! (continuous_const.add (continuous_id.smul (continuous_const (y := v))) :
        Continuous (fun t : ℝ => θ + t • v)).continuousAt (x := 0) |>.tendsto
    filter_upwards [ht.eventually (eventually_ne_nhds hθ)] with t h
    rw [b, real_inner_smul_right, hf.contact h, div_eq_inv_mul]
  have hs := ((hf.smooth _ hθ).div (hu.r_smooth hθ) (hu.r_pos hθ).ne').differentiableAt
    (by simp)
  have hh := (Stokes.directional hs v).unique (hd.congr_of_eventuallyEq he)
  simp only [zero_smul, add_zero, b, real_inner_smul_right, real_inner_comm θ
    (fderiv ℝ (gradient F) θ v), hf.tangent hθ, mul_zero] at hh
  exact hh

theorem b_time_derivative (v : E) :
    fderiv ℝ (fun x => u x / r u x) θ v = ⟪gradient u θ, fderiv ℝ (b u) θ v⟫ :=
  hu.height_derivative hθ hu.smoothOne v

theorem b_normal (v : E) :
    ⟪N u θ, fderiv ℝ (b u) θ v⟫ = κ (N u θ) * fderiv ℝ (fun x => u x / r u x) θ v := by
  have he := congrArg (fun x : E => ⟪x, fderiv ℝ (b u) θ v⟫) (hu.N_eq hθ)
  rw [real_inner_smul_left, ← hu.b_time_derivative hθ] at he
  exact he

end StrictSupport
end KneserPoulsen
