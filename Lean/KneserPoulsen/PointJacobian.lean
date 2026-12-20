module

public import KneserPoulsen.CostShell

/-!
§7.1. Determinant and image of the limiting affine map

The radial variation changes the height, the n orthogonal directions
change the gradient. The determinant is exactly the product that remains
from the metric volume, the forward height and the second form.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory NormedSpace
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open Flat
open scoped RealInnerProductSpace

namespace PointCap

open Radial
open scoped ENNReal

open StrictSupport Hyperbolic

variable {u : Space (n+1) → ℝ} {p θ : Space (n+1)} {s : C(Sphere n, ℝ)}

open InnerProductSpace
variable {F G : Space (n+1) → ℝ}

def limitLinear (u : Space (n+1) → ℝ) (θ : Space (n+1)) (G : Space (n+1) → ℝ) :=
  (boostLinear (N u θ)).comp
    (κ (N u θ) • fderiv ℝ (gradient u) θ + (innerSL ℝ θ).smulRight (gradient G θ))

def limitJet (u : Space (n+1) → ℝ) (θ : Space (n+1)) (F G : Space (n+1) → ℝ) (v : Space (n+1)) :=
  boostLinear (N u θ) (gradient F θ) + limitLinear u θ G v

theorem limitJet_eq (u : Space (n+1) → ℝ) (θ : Space (n+1)) (F G : Space (n+1) → ℝ)
    (v : Space (n+1)) :
    limitJet u θ F G v = boostLinear (N u θ)
      (gradient F θ + κ (N u θ) • fderiv ℝ (gradient u) θ v + ⟪θ,v⟫ • gradient G θ) := by
  rw [limitJet, limitLinear, ContinuousLinearMap.comp_apply, ← map_add]
  simp [add_assoc]

variable (hu : StrictSupport u)
include hu

theorem column_det (hh : ‖θ‖ = 1) (g : Space (n+1)) :
    (fderiv ℝ (gradient u) θ + (innerSL ℝ θ).smulRight g).det = ⟪θ,g⟫ * (A u θ).det := by
  have he : fderiv ℝ (gradient u) θ + (innerSL ℝ θ).smulRight g =
      A u θ + ((innerSL ℝ θ).comp (A u θ)).smulRight (g-θ) := by
    rw [hu.A_inner hh]
    ext v
    simp [A_apply, smul_sub]
  rw [he, Radial.det_add_precomp, innerSL_apply_apply, inner_sub_right,
    real_inner_self_eq_norm_sq, hh]
  ring

theorem limitLinear_det (hh : ‖θ‖ = 1) (hg : SmoothOne G) :
    (limitLinear u θ G).det =
      volumeFactor u θ n * (G θ / r u θ) * curvature u θ n := by
  have hx := norm_pos_iff.mp (zero_lt_one.trans_eq hh.symm)
  let c := κ (N u θ)
  have hc : 0 < c := κ_pos _
  have he : c • fderiv ℝ (gradient u) θ + (innerSL ℝ θ).smulRight (gradient G θ) =
      c • (fderiv ℝ (gradient u) θ + (innerSL ℝ θ).smulRight (c⁻¹ • gradient G θ)) := by
    ext v
    simp [smul_add, smul_comm c ⟪θ,v⟫, smul_inv_smul₀ hc.ne']
  have hg' : ⟪θ,gradient G θ⟫ = G θ := (real_inner_comm _ _).trans (hg.contact hx)
  rw [limitLinear, Radial.det_comp, he, Radial.det_smul, finrank_euclideanSpace_fin,
    column_det hu hh, real_inner_smul_right, hg', det_boostLinear, volumeFactor, curvature]
  unfold c
  have hR := Real.sqrt_pos.mpr (hu.R_pos hx)
  have hr := hu.r_pos hx
  rw [hu.κ_N hx, inv_inv, div_pow, inv_pow, pow_succ _ (n+1), pow_succ _ (n+1)]
  field_simp

theorem limitJet_component (hx : θ ≠ 0) (hf : SmoothOne F) (hg : SmoothOne G)
    (v : Space (n+1)) :
    ⟪axis u θ,limitJet u θ F G v⟫ = F θ / r u θ + ⟪θ,v⟫ * (G θ / r u θ) := by
  rw [limitJet_eq, ← boostLinear_symmetric, hu.axis_spatial hx, b, real_inner_smul_left,
    inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    hu.tangent hx, real_inner_comm (gradient F θ), real_inner_comm (gradient G θ),
    hf.contact hx, hg.contact hx]
  ring

end PointCap
end KneserPoulsen
