module

public import KneserPoulsen.CapKernel

/-!
§7.1. A half-space in first-jet variables has the required cap mass.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory WithLp
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open Flat
open scoped RealInnerProductSpace

namespace PointCap

theorem split_axis {a : Space (n+1)} (ha : ‖a‖ = 1) :
    ∃ U : WithLp 2 (ℝ × Space n) ≃ₗᵢ[ℝ] Space (n+1),
      ∀ (t : ℝ) (x : Space n), ⟪a, U (toLp 2 (t,x))⟫ = t := by
  let p : WithLp 2 (ℝ × Space n) := toLp 2 ((1:ℝ), 0)
  let v := frame n p
  have hv : ‖v‖ = ‖a‖ := by
    rw [ha, show v = frame n p from rfl, (frame n).norm_map]
    simp [p, norm_toLp_fst]
  let F := (ℝ ∙ (v - a))ᗮ.reflection
  let U := (frame n).trans F
  have he : U p = a := Submodule.reflection_sub hv
  refine ⟨U, fun t x => ?_⟩
  rw [← he, U.inner_map_map, WithLp.prod_inner_apply]
  simp [p]

theorem split_integral (U : WithLp 2 (ℝ × Space n) ≃ₗᵢ[ℝ] Space (n+1))
    {f : Space (n+1) → ℝ} (hf : Integrable f) :
    (∫ y, f y) = ∫ t, ∫ x : Space n, f (U (toLp 2 (t,x))) := by
  have hm := U.measurePreserving.comp (WithLp.volume_preserving_toLp ℝ (Space n))
  have he : MeasurableEmbedding (U ∘ (toLp 2 : ℝ × Space n → WithLp 2 (ℝ × Space n))) :=
    U.toMeasurableEquiv.measurableEmbedding.comp
      (MeasurableEquiv.toLp 2 (ℝ × Space n)).measurableEmbedding
  have hi := hm.integrable_comp_of_integrable hf
  rw [← hm.integral_comp he f, Measure.volume_eq_prod]
  rw [Measure.volume_eq_prod] at hi
  exact integral_prod _ hi

theorem kernel_marginal (hn : 0 < n) {a : Space (n+1)} (ha : ‖a‖ = 1) :
    ∃ C : ℝ, ∀ S : Set ℝ, MeasurableSet S →
      (∫ y in {y | ⟪a,y⟫ ∈ S}, kernel y) = C * ∫ t in S, capDensity n t := by
  obtain ⟨U,hU⟩ := split_axis ha
  obtain ⟨C,hC⟩ := kernel_slice n
  refine ⟨C, fun S hS => ?_⟩
  have hm : MeasurableSet {y | ⟪a,y⟫ ∈ S} :=
    hS.preimage (continuous_const.inner continuous_id).measurable
  rw [← integral_indicator hm, split_integral U ((kernel_integrable hn).indicator hm),
    ← integral_indicator hS, ← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  dsimp only
  by_cases ht : t ∈ S
  · rw [indicator_of_mem ht, ← hC]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    dsimp only
    rw [indicator_of_mem (show U (toLp 2 (t,x)) ∈ {y | ⟪a,y⟫ ∈ S} by
      change ⟪a,U (toLp 2 (t,x))⟫ ∈ S
      rwa [hU]), kernel_eq, U.norm_map, WithLp.prod_norm_sq_eq_of_L2]
    simp [add_assoc]
  · rw [indicator_of_notMem ht, mul_zero]
    exact integral_eq_zero_of_ae (Eventually.of_forall fun x => indicator_of_notMem
      (show U (toLp 2 (t,x)) ∉ {y | ⟪a,y⟫ ∈ S} by
        change ⟪a,U (toLp 2 (t,x))⟫ ∉ S
        rwa [hU]) _)

theorem kernel_halfspace (hn : 0 < n) {a : Space (n+1)} (ha : ‖a‖ = 1) (s : ℝ) :
    (∫ y in {y | s < ⟪a,y⟫}, kernel y) = capFraction n s := by
  obtain ⟨C,hC⟩ := kernel_marginal hn ha
  have he := hC univ MeasurableSet.univ
  simp only [mem_univ, ofPred_true, setIntegral_univ, kernel_total hn] at he
  change (∫ y in {y | ⟪a,y⟫ ∈ Ioi s}, kernel y) = _
  rw [hC _ measurableSet_Ioi, capFraction, eq_div_iff (capDensity_mass_pos hn).ne',
    mul_right_comm, ← he, one_mul]

end PointCap
end KneserPoulsen
