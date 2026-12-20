module

public import KneserPoulsen.JetLimit

/-!
§10.3. Normalized jets for the old, raised and observer heights
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace Matrix 
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

open Hyperbolic Radial Flat

open StrictSupport

namespace RegularSupport

variable {u : Space (n+1) → ℝ} {p θ : Space (n+1)}

open Filter
open scoped Filter

open scoped MatrixOrder Matrix.Norms.L2Operator
open Garding

variable (hu : RegularSupport u)

theorem modified_ambient_jet (w : Space (n+1)) :
    Tendsto (fun j => (z (shrunk u j.1) w j.2.val)⁻¹ •
      (hu.frameAt j).jet (ambient (shrunk u j.1) w)) (modified u)
        (𝓝 (EuclideanSpace.single 0 1, 0)) := by
  refine jet_limit (W := fun j => (hu.frameAt j).heightForm (ambient (shrunk u j.1) w))
    (hu.modified_z w) (fun j => (hu.frameAt j).first_ambient_zero (hu.strict_shrunk j.1)
      (ne_zero_of_mem_unit_sphere j.2) w) (hu.modified_ambient_derivative w)
    (fun j => (hu.frameAt j).hessian_eq (hu.strict_shrunk j.1)
      (ne_zero_of_mem_unit_sphere j.2) ((hu.strict_shrunk j.1).ambient_smooth w)) ?_
  have h := (hu.modified_L_ratio w).smul hu.modified_second
  rw [one_smul] at h
  refine h.congr fun j => ?_
  rw [(hu.frameAt j).heightForm_ambient (hu.strict_shrunk j.1)
    (ne_zero_of_mem_unit_sphere j.2), smul_smul, div_eq_inv_mul]

theorem modified_Z_jet :
    Tendsto (fun j => (Lift.Z j.1 (u j.2.val))⁻¹ • (hu.frameAt j).jet (shrunk u j.1))
      (modified u) (𝓝 (EuclideanSpace.single 0 1, 0)) := by
  refine (hu.modified_ambient_jet 0).congr fun j => ?_
  rw [ambient_origin, z_origin, shrunk_Z _ _ (norm_eq_of_mem_sphere _)]

theorem modified_raised_jet :
    Tendsto (fun j => (Lift.a j.1 (u j.2.val))⁻¹ •
      (hu.frameAt j).jet (composeHeight (shrunk u j.1) (shrunk u j.1) (Lift.φ j.1)))
        (modified u) (𝓝 (EuclideanSpace.single 0 1, 0)) := by
  refine jet_limit (modified_a u) ?_ (hu.modified_raised_derivative)
    (fun j => (hu.frameAt j).hessian_eq (hu.strict_shrunk j.1)
      (ne_zero_of_mem_unit_sphere j.2) ((hu.strict_shrunk j.1).compose_smooth
        (hu.strict_shrunk j.1).smoothOne (Lift.φ_smooth j.1))) hu.modified_raised_form
  intro j
  exact ((hu.frameAt j).compose_first_zero (hu.strict_shrunk j.1)
    (ne_zero_of_mem_unit_sphere j.2) j.1).trans
      (congrArg (Lift.φ j.1) (shrunk_Z u j.1 (norm_eq_of_mem_sphere j.2)))

theorem modified_raised_length :
    Tendsto (fun j => jetLength ((hu.frameAt j).first
      (composeHeight (shrunk u j.1) (shrunk u j.1) (Lift.φ j.1))) / Lift.a j.1 (u j.2.val))
      (modified u) (𝓝 1) :=
  length_limit (x := fun j => (hu.frameAt j).first
    (composeHeight (shrunk u j.1) (shrunk u j.1) (Lift.φ j.1)))
    (modified_a u) (continuous_fst.continuousAt.tendsto.comp hu.modified_raised_jet)

end RegularSupport
end KneserPoulsen
