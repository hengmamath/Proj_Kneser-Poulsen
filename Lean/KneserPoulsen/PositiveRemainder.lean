module

public import KneserPoulsen.MixedMeasure

/-!
Explicit positive remainder for the measure inequality of Lemma 6.4.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace MeasureTheory
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

open Hyperbolic Radial Flat

namespace StrictSupport

variable {u : Space (n+1) → ℝ} {p θ : Space (n+1)}

variable (hu : StrictSupport u) (hp : ‖p‖ < 1) (hg : Separated u p) (hn : 2 ≤ n)
  {s : C(Sphere n, ℝ)}



theorem positive_remainder {α β : ℝ} (hα : IsGreatest {x : ℝ | (equalEigenvalues n n 1).IsRoot x} α)
    (hs : s ∈ closure (hu.model hp hg hn).admissible) {a : C(Sphere n, ℝ)}
    (ha : a ∈ heights u) (hβ : hu.CurvatureBound a β) :
    let M := hu.model hp hg hn
    ∃ μ ν τ : Measure (Sphere n), IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧ IsFiniteMeasure τ ∧
      (∀ k : C(Sphere n, ℝ), hu.traceIntegral hp hg hn s k = ∫ x, k x ∂μ) ∧
      (∀ k : C(Sphere n, ℝ), M.variation (dVg u) s k = ∫ x, k x ∂ν) ∧
      ∀ k : C(Sphere n, ℝ), M.mixedVariation (dVg u) s 0 a k =
        (β-α) * (∫ x, k x * hu.length a x ∂μ) -
        (2*(n:ℝ)+1) * (∫ x, k x * hu.length a x ∂ν) + ∫ x, k x ∂τ := by
  let := hu.volume_finite
  let M := hu.model hp hg hn
  have hl := hu.model_linear hp hg hn
  have hv := hu.lineVariation hp hg hn
  have hb := hu.model_firstBound hp hg hn
  have hd : Dense M.smooth := hu.dense_heights
  obtain ⟨μ,ν,hμ,hν,h₁,h₂,_,h₃⟩ := hu.lemma_6_4 hp hg hn hα hs
  obtain ⟨L,hL⟩ := M.mixed_test_linear (dVg u) hl hv hd hb (s := s) (r := 0)
    (by rw [M.translated_zero]; exact hs) ha
  let d : C(Sphere n, ℝ) := ⟨hu.length a,hu.length_continuous ha⟩
  obtain ⟨τ,hτ,he⟩ := measure_remainder (μ := μ) (ν := ν) L d (β-α) (2*(n:ℝ)+1)
    (fun k hk => (h₃ ha hβ k hk).trans_eq (hL k).symm)
  exact ⟨μ,ν,τ,hμ,hν,hτ,h₁,h₂,fun k => (hL k).symm.trans (he k)⟩

end StrictSupport
end KneserPoulsen
