module

public import KneserPoulsen.LinearTests
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
§6.3. The full positive residual measure on a closed density level.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology ContDiff Matrix.Norms.L2Operator

namespace KneserPoulsen

open Garding Matrix

variable {n : ℕ} {γ ε d t : ℝ}


open MeasureTheory
open scoped CompactlySupported

theorem measure_of_positive_linear {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (L : C(X, ℝ) →ₗ[ℝ] ℝ)
    (h : ∀ f : C(X, ℝ), (∀ x, 0 ≤ f x) → 0 ≤ L f) :
    ∃ μ : Measure X, IsFiniteMeasure μ ∧ ∀ f : C(X, ℝ), L f = ∫ x, f x ∂μ := by
  let M : C_c(X, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => L f.toContinuousMap
      map_add' := fun f g => map_add L f.toContinuousMap g.toContinuousMap
      map_smul' := fun r f => map_smul L r f.toContinuousMap }
  let H := PositiveLinearMap.mk₀ M (fun f hf => h f.toContinuousMap hf)
  refine ⟨RealRMK.rieszMeasure H, inferInstance, fun f => ?_⟩
  exact (RealRMK.integral_rieszMeasure H ⟨f,HasCompactSupport.of_compactSpace _⟩).symm

namespace SmoothShifts

variable (P : SmoothShifts n) {s w : C(Sphere n, ℝ)}
variable (m : Measure (Sphere n)) [IsFiniteMeasure m]
variable (hl : P.LinearHeights) (h : P.LineVariation m) (hd : Dense P.smooth)

include hl h hd

theorem residual_measure (hε : 0 ≤ ε) (hs : s ∈ P.closedClass ε) :
    ∃ μ : Measure (Sphere n), IsFiniteMeasure μ ∧
      ∀ k : C(Sphere n, ℝ), P.correctedVariation m ε s k = ∫ x, k x ∂μ := by
  have hs' : s ∈ P.translated 0 := by
    rw [P.translated_zero]
    exact P.closedClass_anti hε hs
  exact measure_of_positive_linear (P.correctedLinear m hl h hd hs' ε)
    (P.corrected_nonneg m hl h hd hε hs)

theorem residual_mass (hε : 0 ≤ ε) (hs : s ∈ P.closedClass ε) :
    ∃ μ : Measure (Sphere n), IsFiniteMeasure μ ∧
      P.mass m s = ε * heightIntegral m P.z + (∫ x, P.z x ∂μ) ∧
      ∀ k : C(Sphere n, ℝ), P.variation m s k = ε * heightIntegral m k + (∫ x, k x ∂μ) := by
  obtain ⟨μ,hμ,he⟩ := P.residual_measure m hl h hd hε hs
  have he' (k) := sub_eq_iff_eq_add'.mp (he k)
  exact ⟨μ,hμ,he' P.z,he'⟩

end SmoothShifts
end KneserPoulsen
