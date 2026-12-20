module

public import KneserPoulsen.DensitySlope

/-!
Restore admissibility after rescaling an arbitrary height by a nonnegative constant.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology ContDiff Matrix.Norms.L2Operator

namespace KneserPoulsen

open Garding Matrix

variable {n : ℕ} {γ ε d t : ℝ}

namespace SmoothShifts

variable (P : SmoothShifts n) {s w : C(Sphere n, ℝ)}


variable (hl : P.LinearHeights)
include hl

theorem smul_jet (hs : s ∈ P.smooth) (a : ℝ) (p : Sphere n) :
    P.jet (a • s) p = a • P.jet s p := by
  have he := hl.jet_line _ hs _ hs (a-1) p
  rwa [show s + (a-1) • s = a • s by module,
    show P.jet s p + (a-1) • P.jet s p = a • P.jet s p by module] at he

omit hl in
theorem scale_jetPair (B : Matrix (Fin n) (Fin n) ℝ) (u : HeightJet n)
    {a : ℝ} (ha : 0 ≤ a) :
    ‖jetPair B (a • u) - a • jetPair B u‖ ≤ 1+a := by
  rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd]
  simp only [jetPair,map_smul,Prod.smul_fst,sub_self,norm_zero,Real.norm_eq_abs,smul_eq_mul]
  refine max_le (by positivity) (abs_le.mpr ?_)
  have hu := DensitySamples.length_bound (a • u.1)
  have hu' := norm_lt_jetLength (a • u.1)
  rw [norm_smul_of_nonneg ha] at hu hu'
  constructor
  · linarith [mul_le_mul_of_nonneg_left (DensitySamples.length_bound u.1) ha]
  · linarith [mul_le_mul_of_nonneg_left (norm_lt_jetLength u.1).le ha]

theorem restore_scale {a : ℝ} (ha : 0 ≤ a) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ f ∈ P.admissible, a • f + r • P.z ∈ P.admissible := by
  let r := 2 * P.lengthBound * (2*(1+a)) + 1
  have hL : 0 ≤ P.lengthBound := norm_nonneg _
  have hr : 0 < r := by unfold r; positivity
  refine ⟨r, hr.le, ?_⟩
  intro f hf
  have hs := P.smul_smooth hl hf.1 a
  refine P.strictClass_subset _ ⟨P.translate _ hs _ hr.le, fun p => ?_⟩
  rw [strict_zero_iff, P.shift_jet _ hs _ hr.le, P.smul_jet hl hf.1]
  have hg := add_identity_after_change P.dimension
    ((matrixForm_direction le_rfl).scale (zeroFloor_iff.mp (hf.2 p)) ha)
    (scale_jetPair (P.frame p) (P.jet f p) ha)
  have h := add_mem_interior_Γ le_rfl hg (forward_cone P.dimension (a • P.jet f p)
    (P.ambient p) (P.length_le p) (by positivity : 0 ≤ 2*(1+a))
    (show 2 * P.lengthBound * (2*(1+a)) < r from lt_add_one _))
  rwa [add_sub_cancel] at h

theorem restore_affine {a : ℝ} (ha : 0 ≤ a) (hw : w ∈ P.smooth) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ f ∈ P.admissible, a • f + w + r • P.z ∈ P.admissible := by
  obtain ⟨r,hr,h₁⟩ := P.restore_scale hl ha
  obtain ⟨t,ht,h₂⟩ := P.restore hl hw
  refine ⟨r+t, by positivity, fun f hf => ?_⟩
  rw [show a • f + w + (r+t) • P.z = a • f + r • P.z + w + t • P.z by module]
  exact P.strictClass_subset _ (h₂ _ (h₁ _ hf))

end SmoothShifts
end KneserPoulsen
