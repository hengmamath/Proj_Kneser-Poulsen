module

public import KneserPoulsen.RegularImage

/-!
§5. At almost every point in the annulus the unshifted, regular branch is admissible.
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

include hu in
theorem ae_direction {S : Set (Sphere n)} (hS : MeasurableSet S) (h₀ : dVg u Sᶜ = 0) :
    ∀ᵐ x ∂(volume : Measure (Space (n+1))), ‖x‖ ∈ Ioo (1:ℝ) 2 → direction x ∈ S := by
  have ha : area n ≪ dVg u :=
    withDensity_absolutelyContinuous' (ENNReal.continuous_ofReal.comp hu.volume_continuous).aemeasurable
      (Eventually.of_forall fun z => (ENNReal.ofReal_pos.mpr
        (hu.volumeFactor_pos (ne_zero_of_mem_unit_sphere z) n)).ne')
  have ht : ∀ᵐ θ ∂area n, θ ∈ S := ae_iff.mpr (ha h₀)
  rw [← map_direction,ae_map_iff (p := fun θ => θ ∈ S) direction_measurable.aemeasurable hS,
    Annulus.measure,ae_withDensity_iff (f := fun x : Space (n+1) => ENNReal.ofReal (weight n ‖x‖))
      (((weight_continuous n).comp continuous_norm).measurable.ennreal_ofReal)] at ht
  filter_upwards [ht] with x hx hx'
  exact hx (ENNReal.ofReal_ne_zero_iff.mpr (weight_pos.mpr hx'))

theorem annular_jets (hr : (hu.model hp hg hn).Rollback b) (hb : 0 ≤ b) (hε : 0 < ε)
    (hs : s ∈ G.domain b)
    (he : let := hu.volume_finite
      ∀ ψ : C(Sphere n,ℝ), (hu.model hp hg hn).correctedVariation (dVg u) ε s ψ =
        (∫ θ, ψ θ ∂μ) - ∫ θ, ψ θ ∂ν)
    (hd : ∀ᵐ θ ∂dVg u, (ν.rnDeriv (dVg u) θ).toReal ≤ (μ.rnDeriv (dVg u) θ).toReal) :
    ∀ᵐ x ∂(volume : Measure (Space (n+1))), ‖x‖ ∈ Ioo (1:ℝ) 2 →
      ∃ (y : Space (n+1)) (A B : Space (n+1) →L[ℝ] Space (n+1)),
        G.P s y = x ∧ HasFDerivAt (G.P s) A y ∧ (∀ v, A (B v) = v) ∧ (∀ v, B (A v) = v) ∧
        let M := hu.model hp hg hn
        G.testJet s y B ∈ admissibleJets (M.frame (G.point s y)) (M.γ (G.point s y)) ε := by
  obtain ⟨S,hS,hS₀,hreg⟩ := G.regular_sign hs he hd
  filter_upwards [G.regular_image hs (hreg.and (G.sign le_rfl hs)),
    ae_direction (hu := hu) hS hS₀] with x hx hdir hx'
  obtain ⟨y,rfl,hy,ht,h₀,hp',hh⟩ := hx hx'
  let A := fderiv ℝ (G.P s) y
  let e := A.toLinearMap.equivOfDetNeZero ht
  let B := e.symm.toContinuousLinearMap
  have hi (v) : A (B v) = v := e.apply_symm_apply v
  exact ⟨y,A,B,rfl,hy.hasFDerivAt,hi,fun v => e.symm_apply_apply v,
    G.regular_branch hr hb hε hs hy.hasFDerivAt ht hi (G.factor_pos.mpr hx')
      (h₀ ht (hdir hx')) hp' hh⟩

end GraphFamily
end StrictSupport
end KneserPoulsen
