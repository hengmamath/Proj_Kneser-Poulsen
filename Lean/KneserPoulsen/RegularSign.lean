module

public import KneserPoulsen.RegularFiber
public import KneserPoulsen.FiberMeasure

/-!
§5. Recovering the sign of the unshifted graph above almost every base direction.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace MeasureTheory Metric 
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

open Hyperbolic Radial Flat

namespace StrictSupport

variable {u : Space (n+1) → ℝ} {p θ : Space (n+1)}

variable {hu : StrictSupport u} {hp : ‖p‖ < 1} {hg : Separated u p} {hn : 2 ≤ n}
    {ε b t d : ℝ} {s k w : C(Sphere n,ℝ)}

namespace GraphFamily

variable (G : GraphFamily hu hp hg hn ε b)

variable {x y z : Space (n+1)}

variable {A B : Space (n+1) →L[ℝ] Space (n+1)}
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

open Annulus WeakJacobian
open scoped NNReal ENNReal

variable {μ ν : Measure (Sphere n)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem regular_sign (hs : s ∈ G.domain b)
    (he : let := hu.volume_finite
      ∀ ψ : C(Sphere n,ℝ), (hu.model hp hg hn).correctedVariation (dVg u) ε s ψ =
        (∫ θ, ψ θ ∂μ) - ∫ θ, ψ θ ∂ν)
    (hd : ∀ᵐ θ ∂dVg u, (ν.rnDeriv (dVg u) θ).toReal ≤ (μ.rnDeriv (dVg u) θ).toReal) :
    ∃ S : Set (Sphere n), MeasurableSet S ∧ dVg u Sᶜ = 0 ∧
      ∀ᵐ y ∂base n, (fderiv ℝ (G.P s) y).det ≠ 0 → G.point s y ∈ S → 0 ≤ G.density 0 s y := by
  let := hu.volume_finite
  obtain ⟨S,hS,hS₀,hle⟩ := domination_domain (dVg u) μ ν hd
  let R := {y | y ≠ (0 : Space (n+1))} ∩ {y | DifferentiableAt ℝ (G.P s) y} ∩
    {y | (fderiv ℝ (G.P s) y).det ≠ 0}
  have hm : MeasurableSet R := by
    have hdet : Measurable (fun y => (fderiv ℝ (G.P s) y).det) :=
      ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ _)
    exact ((measurableSet_singleton (0 : Space (n+1))).compl.inter
      (measurableSet_of_differentiableAt ℝ _)).inter (hdet (measurableSet_singleton 0).compl)
  have hc : ContinuousOn (G.point s) R := fun y hy =>
    ((direction_continuousAt (G.nonzero hs hy.1.1)).comp (G.lipschitz hs).continuous.continuousAt
      ).continuousWithinAt
  have h := weightedDensity.nonnegative_on_fibers (G.integrable_density hs 0)
    (G.measurable_point hs) (fun ψ => (G.action hs ψ).symm.trans (he ψ)) hS hle hm hc
    (by
      filter_upwards [G.ae_derivative hs] with z hz y hy hneg heq
      exact G.fiber_sign hs hy.1.1 hz.1 hy.1.2 hy.2 hz.2 hneg heq)
  refine ⟨S,hS,hS₀,?_⟩
  filter_upwards [h,G.ae_derivative hs] with y hy hy' hdet hmem
  exact hy ⟨hy',hdet⟩ hmem

end GraphFamily
end StrictSupport
end KneserPoulsen
