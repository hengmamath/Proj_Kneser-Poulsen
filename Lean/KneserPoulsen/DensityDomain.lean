module

public import KneserPoulsen.FirstVariation
public import KneserPoulsen.WeightedDensity

/-!
Domination of the absolutely continuous parts gives comparison on a common full-measure set.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped ENNReal

theorem domination_domain {X : Type} [MeasurableSpace X] (m μ ν : Measure X)
    [IsFiniteMeasure m] [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ᵐ x ∂m, (ν.rnDeriv m x).toReal ≤ (μ.rnDeriv m x).toReal) :
    ∃ S : Set X, MeasurableSet S ∧ m Sᶜ = 0 ∧ ∀ U ⊆ S, ν U ≤ μ U := by
  obtain ⟨S,hS,hν,hm⟩ := Measure.mutuallySingular_singularPart ν m
  have hd : ν.rnDeriv m ≤ᵐ[m] μ.rnDeriv m := by
    filter_upwards [h,Measure.rnDeriv_ne_top ν m,Measure.rnDeriv_ne_top μ m] with x hx h₁ h₂
    exact (ENNReal.toReal_le_toReal h₁ h₂).mp hx
  refine ⟨S,hS,hm,fun U hU => ?_⟩
  have he := congrArg (fun ρ : Measure X => ρ U) (Measure.singularPart_add_rnDeriv ν m)
  simp only [add_apply,measure_mono_null hU hν,zero_add] at he
  exact he.ge.trans ((withDensity_mono hd).trans (Measure.withDensity_rnDeriv_le μ m) U)

end KneserPoulsen
