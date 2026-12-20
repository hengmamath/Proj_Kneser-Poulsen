module

public import KneserPoulsen.CausalComparison

/-!
§8.1. Translation heights for arbitrary ambient vectors, with independent time component.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace Matrix MeasureTheory
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

open Hyperbolic Radial Flat

namespace StrictSupport

variable {u : Space (n+1) → ℝ} {p θ : Space (n+1)}

open Garding
open scoped Matrix.Norms.L2Operator

variable (hu : StrictSupport u)

def translation (w : Space (n+1)) (t : ℝ) : C(Sphere n, ℝ) :=
  hu.ambientHeight w + (t - κ w) • hu.ambientHeight 0

theorem translation_apply (w : Space (n+1)) (t : ℝ) (x : Sphere n) :
    hu.translation w t x = t * (u x.val / r u x.val) - ⟪w,b u x.val⟫ := by
  change z u w x.val + (t-κ w) * z u 0 x.val = _
  rw [z,z,κ_zero,inner_zero_left,b,real_inner_smul_right]
  ring

theorem translation_mem (w : Space (n+1)) (t : ℝ) : hu.translation w t ∈ heights u :=
  heights_line (hu.ambient_mem w) (hu.ambient_mem 0) _

theorem translation_observer (w : Space (n+1)) :
    hu.translation w (κ w) = hu.ambientHeight w := by
  simp [translation]

theorem translation_normal_first (w : Space (n+1)) (t : ℝ) (x : Sphere n) (D : Frame u x.val) :
    (D.jet (extension u (hu.translation w t))).1 =
      D.basis.repr (-rest (N u x.val) w t) := by
  have hx := ne_zero_of_mem_unit_sphere x
  rw [translation,extension_line,hu.extension_ambient,hu.extension_ambient]
  change D.first _ = _
  rw [D.first_line (hu.ambient_smooth w) (hu.ambient_smooth 0) hx,
    D.first_ambient hu hx,D.first_ambient hu hx,← map_smul,← map_add]
  congr 1
  rw [rest,rest,rest,map_zero,κ_zero]
  module

theorem translation_normal_matrix (w : Space (n+1)) (t : ℝ) (x : Sphere n) (D : Frame u x.val) :
    jetMatrix D.frame (D.jet (extension u (hu.translation w t))) =
      time (N u x.val) w t • (identityDirection n).1 := by
  have hx := ne_zero_of_mem_unit_sphere x
  have hh := norm_eq_of_mem_sphere x
  rw [translation,extension_line,hu.extension_ambient,hu.extension_ambient,
    D.jet_line (hu.ambient_smooth w) (hu.ambient_smooth 0) hx hu,map_add,map_smul,
    D.jet_ambient hu hh,D.jet_ambient hu hh,smul_smul,← add_smul]
  change (jetLength (D.first (ambient u w)) + (t - κ w) * jetLength (D.first (ambient u 0))) • _ = _
  rw [D.ambient_length hu hx,D.ambient_length hu hx,← hu.time_observer hx,← hu.time_observer hx]
  congr 1
  rw [time,time,time,κ_zero,inner_zero_right]
  ring

theorem translation_normal_norm (w : Space (n+1)) (t : ℝ) (x : Sphere n) (D : Frame u x.val) :
    ‖(D.jet (extension u (hu.translation w t))).1‖ ^ 2 =
      ‖w‖^2 - t^2 + time (N u x.val) w t ^ 2 := by
  rw [hu.translation_normal_first,D.basis.repr.norm_map,norm_neg,← real_inner_self_eq_norm_sq,
    rest_inner,real_inner_self_eq_norm_sq,sq t,sq (time _ _ _)]
end StrictSupport
end KneserPoulsen
