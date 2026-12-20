module

public import KneserPoulsen.TraceEstimates

/-!
Finite positive measures for the trace and the mass, with the two estimates of Lemma 6.4.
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



theorem mass_measure (hs : s ∈ closure (hu.model hp hg hn).admissible) :
    let M := hu.model hp hg hn
    ∃ ν : Measure (Sphere n), IsFiniteMeasure ν ∧ ∀ k : C(Sphere n, ℝ),
      M.variation (dVg u) s k = ∫ x, k x ∂ν := by
  obtain ⟨_,ν,hν,_,he⟩ := hu.residual hp hg hn le_rfl hs
  exact ⟨ν,hν,fun k => by simpa using he k⟩

theorem lemma_6_4 {α : ℝ} (hα : IsGreatest {x : ℝ | (equalEigenvalues n n 1).IsRoot x} α)
    (hs : s ∈ closure (hu.model hp hg hn).admissible) :
    let M := hu.model hp hg hn
    ∃ μ ν : Measure (Sphere n), IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧
      (∀ k : C(Sphere n, ℝ), hu.traceIntegral hp hg hn s k = ∫ x, k x ∂μ) ∧
      (∀ k : C(Sphere n, ℝ), M.variation (dVg u) s k = ∫ x, k x ∂ν) ∧
      (∫ x, M.ratio x * (1+s x ^ 2) ∂μ) ≤ weightConstant n α * M.B (dVg u) s ∧
      ∀ {a : C(Sphere n, ℝ)} {β : ℝ}, a ∈ heights u → hu.CurvatureBound a β →
        ∀ k : C(Sphere n, ℝ), (∀ x, 0 ≤ k x) →
        (β-α) * (∫ x, k x * hu.length a x ∂μ) -
          (2*(n:ℝ)+1) * (∫ x, k x * hu.length a x ∂ν) ≤
          M.mixedVariation (dVg u) s 0 a k := by
  obtain ⟨μ,hμ,h₁⟩ := hu.trace_measure hp hg hn hs
  obtain ⟨ν,hν,h₂⟩ := hu.mass_measure hp hg hn hs
  refine ⟨μ,ν,hμ,hν,h₁,h₂,?_,?_⟩
  · have he := hu.extended_weight hp hg hn hα hs
    dsimp only at he
    rw [h₁] at he
    simpa using he
  · intro a β ha hβ k hk
    have he := hu.extended_positive hp hg hn hα hs ha hβ k hk
    dsimp only at he
    rw [h₁,h₂] at he
    exact he

end StrictSupport
end KneserPoulsen
