module

public import KneserPoulsen.MixedRegularity

/-!
Common translated classes under affine perturbations of the height.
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


variable (hl : P.LinearHeights) {x : ℕ → C(Sphere n, ℝ)} {a r : ℝ}
include hl

theorem affine_shift (r : ℝ) (ha : 0 ≤ a) (hw : w ∈ P.smooth) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ f : C(Sphere n, ℝ),
      f + r • P.z ∈ P.admissible → a • f + w + t • P.z ∈ P.admissible := by
  obtain ⟨t,ht,he⟩ := P.restore_affine hl ha
    (P.sub_smooth hl hw (P.smul_smooth hl P.z_smooth (a*r)))
  refine ⟨t,ht,fun f hf => ?_⟩
  rw [show a • f + w + t • P.z = a • (f + r • P.z) + (w-(a*r) • P.z) + t • P.z by module]
  exact he _ hf

theorem affine_afterShift (hx : P.afterShift x) (ha : 0 ≤ a) (hw : w ∈ P.smooth) :
    P.afterShift (fun i => a • x i + w) := by
  obtain ⟨r,hr⟩ := hx
  obtain ⟨t,_,ht⟩ := P.affine_shift hl r ha hw
  exact ⟨t,fun i => ht _ (hr i)⟩

theorem affine_translated (hs : s ∈ P.translated r) (ha : 0 ≤ a) (hw : w ∈ P.smooth) :
    ∃ t : ℝ, a • s + w ∈ P.translated t := by
  obtain ⟨x,hx,ht⟩ := P.translated_approx hs
  obtain ⟨t,he⟩ := P.affine_afterShift hl ⟨r,hx⟩ ha hw
  exact ⟨t,mem_closure_of_tendsto (((ht.const_smul a).add_const w).add_const (t • P.z))
    (Eventually.of_forall he)⟩

theorem afterShift_line (hx : P.afterShift x) (hw : w ∈ P.smooth) (ht : 0 ≤ 1+t*a) :
    P.afterShift (fun i => x i + t • (a • x i+w)) := by
  rw [show (fun i => x i + t • (a • x i+w)) = (fun i => (1+t*a) • x i + t • w)
    by funext i; module]
  exact P.affine_afterShift hl hx ht (P.smul_smooth hl hw t)

theorem translated_line (hs : s ∈ P.translated r) (hw : w ∈ P.smooth) (ht : 0 ≤ 1+t*a) :
    ∃ b : ℝ, s + t • (a • s+w) ∈ P.translated b := by
  rw [show s + t • (a • s+w) = (1+t*a) • s + t • w by module]
  exact P.affine_translated hl hs ht (P.smul_smooth hl hw t)

end SmoothShifts
end KneserPoulsen
