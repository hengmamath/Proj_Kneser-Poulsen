module

public import KneserPoulsen.LiftConstraint

/-!
§9 and §10.3. A second-order gap gives strict admissibility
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

variable {α β : ℝ}

theorem scalar_interior (ha : IsGreatest {t : ℝ | (equalEigenvalues n n 1).IsRoot t} α)
    (hab : α < β) : scalarPair n β 1 ∈ interior (Γ n n) := by
  rw [Γ, (matrixForm_direction (le_refl n)).interior_cone]
  intro a hpos
  rw [scalarPair_zero, scalarPair_add, add_zero, scalarPair_value]
  exact above_largest_root ha (hab.trans_le (le_add_of_nonneg_right hpos))

theorem strict_of_form (hu : StrictSupport u) (D : Frame u θ) (hx : ‖θ‖ = 1)
    {F : Space (n+1) → ℝ} (hf : SmoothOne F)
    (ha : IsGreatest {t : ℝ | (equalEigenvalues n n 1).IsRoot t} α) (hab : α < β)
    (hg : (D.heightForm F - (β * jetLength (D.first F)) • D.second).PosSemidef) (γ : ℝ) :
    D.jet F ∈ strictJets D.frame γ 0 := by
  let d := jetLength (D.first F)
  let T := jetMatrix D.frame (D.jet F) - (d * β) • (identityDirection n).1
  have ht : T.val.PosSemidef := by
    have h := hg.conjTranspose_mul_mul_same D.frame
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, D.frame_eq hu hx,
      mul_comm β, ← D.jetMatrix_eq hu (norm_pos_iff.mp (zero_lt_one.trans_eq hx.symm)) hf] at h
    exact h
  have h := scale_interior_Γ le_rfl (scalar_interior ha hab) (jetLength_pos (D.first F))
  rw [scalarPair_smul, mul_one] at h
  have he : (T,0) + scalarPair n (d*β) d = jetPair D.frame (D.jet F) := by
    apply Prod.ext
    · exact sub_add_cancel _ _
    · exact zero_add _
  rw [strict_zero_iff, ← he]
  exact add_mem_interior_Γ le_rfl (posSemidef_mem_Γ n T ht) h

theorem raised_strict (hu : RegularSupport u) (hn : 2 ≤ n) :
    ∀ᶠ k in atTop, ∀ x : Sphere n, ∀ γ : ℝ,
      let D := (hu.strict_shrunk k).basisAt x
      D.jet (extension (shrunk u k) ((hu.strict_shrunk k).raised k)) ∈ strictJets D.frame γ 0 := by
  obtain ⟨α,ha⟩ := largest_root hn
  obtain ⟨β,hab,hb⟩ := exists_between (largest_root_bounds hn ha).2
  filter_upwards [hu.raised_gap hn hb] with k hk
  intro x γ
  exact strict_of_form (hu.strict_shrunk k) _ (norm_eq_of_mem_sphere x)
    ((hu.strict_shrunk k).raised_mem k) ha hab (hk x).posSemidef γ

theorem raised_admissible (hu : RegularSupport u) (hn : 2 ≤ n) (hp : ‖p‖ < 1) :
    ∀ᶠ k in atTop, ∀ hg : Separated (shrunk u k) p,
      (hu.strict_shrunk k).raised k ∈ ((hu.strict_shrunk k).model hp hg hn).admissible := by
  filter_upwards [hu.raised_strict hn] with k hk
  intro hg
  exact ⟨(hu.strict_shrunk k).raised_mem k, fun x => strictJets_subset _ _ _ (hk x _)⟩

end RegularSupport
end KneserPoulsen
