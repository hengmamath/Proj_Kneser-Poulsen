module

public import KneserPoulsen.JetLine

/-!
§3.1. Smooth heights and functions on the sphere

The homogeneous extension of a continuous height s is the unique
function of degree one with values r s on the sphere.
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

def extension (u : Space (n+1) → ℝ) (s : C(Sphere n, ℝ)) (x : Space (n+1)) :=
  r u x * s (direction x)

def heights (u : Space (n+1) → ℝ) : Set C(Sphere n, ℝ) :=
  {s | SmoothOne (extension u s)}

theorem extension_unit (s : C(Sphere n, ℝ)) (x : Sphere n) :
    extension u s x.val = r u x.val * s x := by
  have h : direction x.val = x := Subtype.ext ((direction_val
    (ne_zero_of_mem_unit_sphere x)).trans (normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere x)))
  rw [extension, h]

theorem extension_line (u : Space (n+1) → ℝ) (s k : C(Sphere n, ℝ)) (t : ℝ) :
    extension u (s + t • k) = extension u s + t • extension u k := by
  funext v
  simp only [extension, add_apply, smul_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

theorem heights_line {s k : C(Sphere n, ℝ)} (hs : s ∈ heights u) (hk : k ∈ heights u) (t : ℝ) :
    s + t • k ∈ heights u := by
  change SmoothOne (extension u (s + t • k))
  rw [extension_line]
  exact SmoothOne.add hs (SmoothOne.smul hk t)

theorem degree_zero_value {F : Space (n+1) → ℝ} (h : DegreeOne F) : F 0 = 0 := by
  have he := h 2 (by norm_num) 0
  rw [smul_zero, smul_eq_mul] at he
  linarith

variable (hu : StrictSupport u)

include hu

theorem extension_homogeneous (s : C(Sphere n, ℝ)) : DegreeOne (extension u s) := by
  intro t ht x
  have he : direction (t • x) = direction x := by
    by_cases hx : x = 0
    · simp [hx]
    apply Subtype.ext
    rw [direction_val (smul_ne_zero ht.ne' hx), normalize_smul_of_pos ht, direction_val hx]
  rw [extension, he, hu.r_homogeneous _ ht, extension, smul_eq_mul, smul_eq_mul, mul_assoc]

theorem extension_unique {F : Space (n+1) → ℝ} (h : DegreeOne F) {s : C(Sphere n, ℝ)}
    (he : ∀ x : Sphere n, F x.val = r u x.val * s x) : extension u s = F := by
  funext v
  by_cases hv : v = 0
  · rw [hv, degree_zero_value (hu.extension_homogeneous s), degree_zero_value h]
  have h₁ := hu.extension_homogeneous s _ (norm_pos_iff.mpr hv) (direction v).val
  have h₂ := h _ (norm_pos_iff.mpr hv) (direction v).val
  rw [direction_val hv, norm_smul_normalize] at h₁ h₂
  have h₃ : extension u s (direction v).val = F (direction v).val :=
    (extension_unit _ _).trans (he _).symm
  rw [direction_val hv] at h₃
  rw [h₁, h₂, h₃]

def ambientHeight (hu : StrictSupport u) (w : Space (n+1)) : C(Sphere n, ℝ) where
  toFun x := z u w x.val
  continuous_toFun := continuous_iff_continuousAt.mpr fun x =>
    (hu.z_smooth w (ne_zero_of_mem_unit_sphere x)).continuousAt.comp
      continuous_subtypeVal.continuousAt

theorem extension_ambient (w : Space (n+1)) :
    extension u (hu.ambientHeight w) = ambient u w :=
  hu.extension_unique (hu.ambient_smooth w).homogeneous
    (fun x => hu.ambient_eq (ne_zero_of_mem_unit_sphere x) w)

theorem ambient_mem (w : Space (n+1)) : hu.ambientHeight w ∈ heights u := by
  change SmoothOne (extension u _)
  rw [hu.extension_ambient]
  exact hu.ambient_smooth w

def basisAt (hu : StrictSupport u) (x : Sphere n) : Frame u x.val :=
  (hu.frame_exists (ne_zero_of_mem_unit_sphere x)).some

theorem jet_height {s : C(Sphere n, ℝ)} (hs : s ∈ heights u) (x : Sphere n) (D : Frame u x.val) :
    (D.jet (extension u s)).1 0 = s x := by
  have hx := ne_zero_of_mem_unit_sphere x
  change D.first (extension u s) 0 = _
  rw [D.first_zero hu hx hs, extension_unit, mul_div_cancel_left₀ _ (hu.r_pos hx).ne']

end StrictSupport
end KneserPoulsen
