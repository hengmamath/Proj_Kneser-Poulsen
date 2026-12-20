module

public import KneserPoulsen.PositiveLimit

/-!
§10.3. The second-order inequality (Qa) everywhere on the sphere

Below the transition the two jets agree. In the transition and above
it, the estimate is uniform, including the level Z = L.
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

variable {β : ℝ}

theorem unchanged_gap (hu : StrictSupport u) (D : Frame u θ) (hx : ‖θ‖ = 1)
    {F : Space (n+1) → ℝ} (hf : SmoothOne F) (he : D.jet F = D.jet u) (hb : β < 1) :
    (D.heightForm F - (β * jetLength (D.first F)) • D.second).PosDef := by
  have hn := norm_pos_iff.mp (zero_lt_one.trans_eq hx.symm)
  have h := D.hessian_eq hu hn hf
  have h₀ := D.heightForm_ambient hu hn 0
  have h₁ := D.ambient_length hu hn 0
  rw [ambient_origin] at h₀ h₁
  rw [he, D.hessian_eq hu hn hu.smoothOne, h₀] at h
  have hi : D.first F = D.first u := congrArg Prod.fst he
  rw [← h, hi, h₁, ← sub_smul]
  exact (D.second_pos hu hx).smul (by nlinarith [hu.L_pos 0 hn])

theorem raised_gap (hu : RegularSupport u) (hn : 2 ≤ n) (hb : β < 1) :
    ∀ᶠ k in atTop, ∀ x : Sphere n,
      let D := (hu.strict_shrunk k).basisAt x
      let F := extension (shrunk u k) ((hu.strict_shrunk k).raised k)
      (D.heightForm F - (β * jetLength (D.first F)) • D.second).PosDef := by
  have h := eventually_posDef_gap
    (A := fun j => (hu.frameAt j).heightForm
      (composeHeight (shrunk u j.1) (shrunk u j.1) (Lift.φ j.1)))
    (B := fun j => (hu.frameAt j).second)
    (d := fun j => jetLength ((hu.frameAt j).first
      (composeHeight (shrunk u j.1) (shrunk u j.1) (Lift.φ j.1))))
    hn hb (modified_a u)
    (fun j => (hu.frameAt j).heightForm_symm (hu.strict_shrunk j.1)
      (ne_zero_of_mem_unit_sphere j.2) ((hu.strict_shrunk j.1).compose_smooth
        (hu.strict_shrunk j.1).smoothOne (Lift.φ_smooth j.1)))
    (fun j => (hu.frameAt j).second_symm (hu.strict_shrunk j.1) (ne_zero_of_mem_unit_sphere j.2))
    hu.modified_raised_form hu.modified_second hu.modified_raised_length
  filter_upwards [eventually_modified.mp h] with k hk
  intro x
  dsimp only
  rw [(hu.strict_shrunk k).extension_raised]
  rcases lt_or_ge (Lift.Z k (u x.val)) (Lift.L k) with hlt | hge
  · refine unchanged_gap (hu.strict_shrunk k) _ (norm_eq_of_mem_sphere x)
      ((hu.strict_shrunk k).compose_smooth (hu.strict_shrunk k).smoothOne (Lift.φ_smooth k))
      ?_ hb
    exact ((hu.strict_shrunk k).basisAt x).compose_jet_eq (hu.strict_shrunk k)
      (ne_zero_of_mem_unit_sphere x) k (by rwa [shrunk_Z _ k (norm_eq_of_mem_sphere x)])
  · exact hk x hge

end RegularSupport
end KneserPoulsen
