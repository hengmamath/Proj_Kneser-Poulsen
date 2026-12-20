module

public import KneserPoulsen.LiftTwoDifferential
public import KneserPoulsen.RelaxedCompact

/-!
A lower ambient Hessian bound by the gradient and the fixed smooth time translation.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace MeasureTheory
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

open Hyperbolic Radial Flat

namespace StrictSupport

variable {u : Space (n+1) → ℝ} {p θ : Space (n+1)}

variable (hu : StrictSupport u) (hp : ‖p‖ < 1) (hg : Separated u p) (hn : 2 ≤ n)
  {s : C(Sphere n, ℝ)}


theorem tangent_energy {F : Space (n+1) → ℝ} (hf : SmoothOne F) (hθ : θ ≠ 0)
    (v : Space (n+1)) :
    ⟪fderiv ℝ (gradient F) θ (v - ⟪θ,v⟫ • θ),v - ⟪θ,v⟫ • θ⟫ =
      ⟪fderiv ℝ (gradient F) θ v,v⟫ := by
  rw [map_sub,map_smul,hf.radial_zero hθ,smul_zero,sub_zero,
    inner_sub_right,real_inner_smul_right,real_inner_comm θ,hf.tangent hθ,mul_zero,sub_zero]

theorem ambient_lower (hs : s ∈ (hu.model hp hg hn).admissible)
    (x : Sphere n) (v : Space (n+1)) :
    0 ≤ ⟪fderiv ℝ (gradient (extension u s)) x.val v,v⟫ +
      liftTime u (extension u s) x.val * ⟪fderiv ℝ (gradient u) x.val v,v⟫ := by
  have hh := norm_eq_of_mem_sphere x
  have hx := ne_zero_of_mem_unit_sphere x
  let w := v - ⟪x.val,v⟫ • x.val
  have hw : ⟪x.val,w⟫ = 0 := by simp [w,inner_sub_right,real_inner_smul_right,hh]
  have hl : 0 ≤ W u (extension u s) x.val w w := by
    by_cases hnw : w = 0
    · simp [W,hnw]
    exact (hu.model_W_pos hp hg hn hs x hw hnw).le
  rw [hu.W_formula hx hs.1,tangent_energy hs.1 hx v,tangent_energy hu.smoothOne hx v] at hl
  simpa only [zero_mul] using (le_div_iff₀ (hu.r_pos hx)).mp hl

def lowerExpression (u G : Space (n+1) → ℝ) (d : ℝ)
    (x v w : Space (n+1)) : ℝ :=
  -(d * ⟪fderiv ℝ (gradient G) x v,v⟫) -
    (⟪gradient u x,w + d • gradient G x⟫ / R u x) * ⟪fderiv ℝ (gradient u) x v,v⟫ +
    2 * ⟪x,v⟫ * ⟪w,v⟫ + ⟪w,x⟫ * (‖v‖^2 - ⟪x,v⟫^2)

theorem lowerExpression_le {z : C(Sphere n, ℝ)} {d : ℝ} (hs : s ∈ heights u)
    (hz : z ∈ heights u) (ha : s + d • z ∈ (hu.model hp hg hn).admissible)
    (x : Sphere n) (v : Space (n+1)) :
    lowerExpression u (extension u z) d x.val v (gradient (extension u s) x.val) ≤
      ⟪fderiv ℝ (gradient (liftTwo u s)) x.val v,v⟫ := by
  have hx := ne_zero_of_mem_unit_sphere x
  have he := hu.ambient_lower hp hg hn ha x v
  rw [extension_line, hessian_line hs hz hx,add_apply,smul_apply,inner_add_left,
    real_inner_smul_left,liftTime,gradient_line hs hz hx] at he
  rw [liftTwo_hessian hs (norm_eq_of_mem_sphere x), lowerExpression,SmoothOne.contact hs hx]
  linarith

end StrictSupport
end KneserPoulsen
