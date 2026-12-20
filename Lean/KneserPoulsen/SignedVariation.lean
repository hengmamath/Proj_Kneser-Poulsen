module

public import KneserPoulsen.DominatedVariation

/-!
Signed first variations on translated classes as differences of two finite positive measures.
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

open MeasureTheory

variable (m : Measure (Sphere n)) [IsFiniteMeasure m]

variable (hl : P.LinearHeights) (h : P.LineVariation m) (hd : Dense P.smooth)

def DensityRecovery (ε b : ℝ) : Prop :=
  ∀ w ∈ P.relaxedClass ε b, ∀ μ ν : Measure (Sphere n), IsFiniteMeasure μ → IsFiniteMeasure ν →
    (∀ ψ : C(Sphere n, ℝ), P.correctedVariation m ε w ψ =
      (∫ θ, ψ θ ∂μ) - ∫ θ, ψ θ ∂ν) →
    (∀ᵐ θ ∂m, (ν.rnDeriv m θ).toReal ≤ (μ.rnDeriv m θ).toReal) → w ∈ P.closedClass ε

include hl h hd

theorem translated_signed {r : ℝ} (hε : 0 ≤ ε) (hs : s ∈ P.translated r) :
    ∃ μ ν : Measure (Sphere n), IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧
      ∀ ψ : C(Sphere n, ℝ), P.correctedVariation m ε s ψ =
        (∫ θ, ψ θ ∂μ) - ∫ θ, ψ θ ∂ν := by
  obtain ⟨L,hL⟩ := P.dominating_linear m hl h hd hε hs
  obtain ⟨μ,hμ,hm⟩ := measure_of_positive_linear L (fun _ hk => (hL _ hk).1)
  obtain ⟨ν,hν,hn⟩ := measure_of_positive_linear (L-P.correctedLinear m hl h hd hs ε)
    (fun _ hk => sub_nonneg.mpr (hL _ hk).2)
  refine ⟨μ,ν,hμ,hν,fun ψ => ?_⟩
  rw [← hm,← hn,LinearMap.sub_apply,sub_sub_cancel]
  rfl

theorem relaxed_signed (hf : P.RegularFrames) (hε : 0 ≤ ε) (hs : s ∈ P.relaxedClass ε t) :
    ∃ μ ν : Measure (Sphere n), IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧
      ∀ ψ : C(Sphere n, ℝ), P.correctedVariation m ε s ψ =
        (∫ θ, ψ θ ∂μ) - ∫ θ, ψ θ ∂ν := by
  obtain ⟨_,_,hr⟩ := P.relaxed_translated hf hε t
  exact P.translated_signed m hl h hd hε (hr hs)

theorem recovery_of_density (hf : P.RegularFrames) (hε : 0 ≤ ε) (hr : P.DensityRecovery m ε t) :
    P.RecoveryLaw m ε t := by
  intro w hw
  obtain ⟨μ,ν,hμ,hν,he⟩ := P.relaxed_signed m hl h hd hf hε hw
  exact ⟨μ,ν,hμ,hν,he,hr w hw μ ν hμ hν he⟩

end SmoothShifts
end KneserPoulsen
