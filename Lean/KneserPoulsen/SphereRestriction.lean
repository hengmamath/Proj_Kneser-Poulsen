module

public import KneserPoulsen.QuadraticScaling
public import KneserPoulsen.HeightCoordinates

/-!
Heights obtained from ambient functions by restriction and division by r.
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

variable {H : Space (n+1) → ℝ} {s : C(Sphere n, ℝ)} {ρ : ℝ}

variable (hu : StrictSupport u)

def slice (hu : StrictSupport u) (H : Space (n+1) → ℝ)
    (hd : ∀ x : Sphere n, ContDiffAt ℝ ∞ H x.val) : C(Sphere n, ℝ) where
  toFun x := H x.val / r u x.val
  continuous_toFun := continuous_iff_continuousAt.mpr fun x =>
    ((hd x).continuousAt.comp continuous_subtypeVal.continuousAt).div
      ((hu.r_smooth (ne_zero_of_mem_unit_sphere x)).continuousAt.comp continuous_subtypeVal.continuousAt) (hu.r_pos (ne_zero_of_mem_unit_sphere x)).ne'

include hu

theorem extension_slice {s : C(Sphere n, ℝ)}
    (he : ∀ x : Sphere n, s x = H x.val / r u x.val) :
    extension u s = restrictOne H := by
  apply hu.extension_unique
  · intro t ht y
    rw [restrictOne, normalize_smul_of_pos ht,norm_smul,Real.norm_eq_abs,abs_of_pos ht,
      restrictOne,smul_eq_mul,mul_assoc]
  intro x
  rw [restrictOne,norm_eq_of_mem_sphere x,normalize_eq_self_of_norm_eq_one
    (norm_eq_of_mem_sphere x),one_mul,he,mul_div_cancel₀ _ (hu.r_pos
      (ne_zero_of_mem_unit_sphere x)).ne']

theorem slice_smooth (hd : ∀ x : Sphere n, ContDiffAt ℝ ∞ H x.val) :
    hu.slice H hd ∈ heights u := by
  refine ⟨hu.extension_homogeneous _,fun x hx => ?_⟩
  rw [hu.extension_slice (H := H) (fun _ => rfl)]
  have he := hd (direction x)
  rw [direction_val hx] at he
  exact (contDiffAt_norm ℝ hx).mul (he.comp x (smooth_normalize hx))

def liftTwo (u : Space (n+1) → ℝ) (s : C(Sphere n, ℝ)) (x : Space (n+1)) : ℝ :=
  ‖x‖ * extension u s x

theorem liftTwo_scale (hρ : 0 < ρ) (s : C(Sphere n, ℝ)) (x : Space (n+1)) :
    liftTwo u s (ρ • x) = ρ^2 * liftTwo u s x := by
  rw [liftTwo, norm_smul,Real.norm_eq_abs,abs_of_pos hρ,hu.extension_homogeneous _ _ hρ,
    smul_eq_mul,liftTwo]
  ring

theorem liftTwo_unit (hρ : 0 < ρ) (s : C(Sphere n, ℝ)) (x : Sphere n) :
    liftTwo u s (ρ • x.val) = ρ^2 * (r u x.val * s x) := by
  rw [hu.liftTwo_scale hρ,liftTwo,norm_eq_of_mem_sphere x,one_mul,extension_unit]

omit hu in
theorem liftTwo_smooth (hs : s ∈ heights u) {x : Space (n+1)} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (liftTwo u s) x :=
  (contDiffAt_norm ℝ hx).mul (SmoothOne.smooth hs x hx)

end StrictSupport
end KneserPoulsen
