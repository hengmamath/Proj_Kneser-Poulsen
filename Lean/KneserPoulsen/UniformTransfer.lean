module

public import KneserPoulsen.NearbyControl

/-!
The allowed radius is uniform in the frame, control, and bounded lower-order data.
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

namespace FrameSpace

open scoped MatrixOrder Matrix.Norms.L2Operator
open Garding

variable {a t₀ t ε ρ : ℝ} {q : Space (n+1)} {Z : Space (n+1) →L[ℝ] Space (n+1)}
  {C M : Matrix (Fin n) (Fin n) ℝ} {V : Fin n → Space (n+1)}

open Metric
variable (hu : StrictSupport u) (hn : 2 ≤ n) (hε : 0 ≤ ε)
include hu hn hε

theorem uniform_transfer (ht : t₀ < t) (hρ : 0 < ρ) (R : ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∀ (F : FrameSpace u) (C : Matrix (Fin n) (Fin n) ℝ),
      C ∈ controls n → ∀ (a : ℝ) (q x : Space (n+1)), |a| ≤ R → ‖q‖ ≤ R →
      dist x (ρ • F.x.val) < η → F.compares ε t₀ t ρ C a q x := by
  let := FrameSpace.compact hu
  let : CompactSpace (controls n) := isCompact_iff_compactSpace.mp (compact_controls n)
  let S := (univ : Set (FrameSpace u)) ×ˢ (univ : Set (controls n)) ×ˢ
    closedBall (0 : ℝ × Space (n+1)) R
  have hS : IsCompact S := isCompact_univ.prod (isCompact_univ.prod (isCompact_closedBall _ _))
  have h : ∀ᶠ y : Space (n+1) in 𝓝 0, ∀ z ∈ S,
      z.1.compares ε t₀ t ρ z.2.1.val z.2.2.1 z.2.2.2 (ρ • z.1.x.val + y) := by
    refine hS.eventually_forall_of_forall_eventually ?_
    intro z _
    let l := 𝓝 ((0 : Space (n+1)),z)
    have hf : Tendsto (fun w : Space (n+1) × FrameSpace u × ↥(controls n) × ℝ × Space (n+1) =>
        w.2.1) l (𝓝 z.1) := continuous_snd.fst.continuousAt.tendsto
    have hx := ((continuous_subtypeVal.comp continuous_x).tendsto _).comp hf
    have hy : Tendsto Prod.fst l (𝓝 (0 : Space (n+1))) := continuous_fst.continuousAt.tendsto
    have hl := (hx.const_smul ρ).add hy
    rw [add_zero] at hl
    exact compare_near hu hn hε ht hρ hf
      continuous_snd.snd.snd.fst.continuousAt.tendsto
      continuous_snd.snd.snd.snd.continuousAt.tendsto z.2.1.property
      (continuous_subtypeVal.comp continuous_snd.snd.fst).continuousAt.tendsto
      (Eventually.of_forall fun w => w.2.2.1.property) hl
  obtain ⟨η,hη,hη'⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨η,hη,fun F C hC a q x ha hq hx => ?_⟩
  have hm : (F,⟨C,hC⟩,a,q) ∈ S := by
    refine ⟨trivial,trivial,?_⟩
    rw [mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs]
    exact max_le ha hq
  have hh := hη' (show x - ρ • F.x.val ∈ ball 0 η by
    rw [mem_ball,dist_zero_right,← dist_eq_norm]; exact hx) _ hm
  simpa only [add_sub_cancel] using hh

end FrameSpace
end StrictSupport
end KneserPoulsen
