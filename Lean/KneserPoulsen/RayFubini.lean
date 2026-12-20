module

public import KneserPoulsen.RayBound
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Interchanging position and ray integration

Only the scalar density must be measurable as a function of position.
No measurability of the choice of frame is required. Values at negative
times do not enter the result.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology ContDiff Matrix.Norms.L2Operator

namespace KneserPoulsen

open Garding Matrix

variable {n : ℕ} {γ ε d t : ℝ}

namespace Ray

open MeasureTheory

variable {Y : Type*} [MeasurableSpace Y] {K : Set (Data n)} {q : Y → Data n}

theorem integrable_sphere_ray (hn : 0 < n) (hK : IsCompact K)
    (hv : ∀ z ∈ K, z.2.2.2.1 ≠ 0) (hq : ∀ p, q p ∈ K)
    (hm : ∀ t : ℝ, 0 ≤ t → Measurable (fun p => integrand (q p) t))
    (μ : Measure Y) [IsFiniteMeasure μ] :
    Integrable (fun z : ℝ × Y => integrand (q z.2) z.1) ((volume.restrict (Ioi 0)).prod μ) := by
  let f := fun (t : ℝ) (p : Y) => integrand (q p) (max t 0)
  have hf : Measurable (Function.uncurry f) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun p => (continuous_integrand (q p)).comp (continuous_id.max continuous_const))
      (fun t => hm _ (le_max_right t 0))
  have ht : ∀ᵐ z : ℝ × Y ∂(volume.restrict (Ioi 0)).prod μ, 0 < z.1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
  obtain ⟨g, hg, hb⟩ := uniform_majorant hn hK hv
  refine (hg.integrable.comp_fst μ).mono' (hf.aestronglyMeasurable.congr ?_) ?_
  · filter_upwards [ht] with z hz
    change integrand (q z.2) (max z.1 0) = _
    rw [max_eq_left hz.le]
  · filter_upwards [ht] with z hz
    exact hb _ (hq z.2) _ hz

theorem sphere_ray_swap (hn : 0 < n) (hK : IsCompact K)
    (hv : ∀ z ∈ K, z.2.2.2.1 ≠ 0) (hq : ∀ p, q p ∈ K)
    (hm : ∀ t : ℝ, 0 ≤ t → Measurable (fun p => integrand (q p) t))
    (μ : Measure Y) [IsFiniteMeasure μ] :
    IntegrableOn (fun t => ∫ p, integrand (q p) t ∂μ) (Ioi 0) volume ∧
    Integrable (fun p => ∫ t in Ioi (0 : ℝ), integrand (q p) t) μ ∧
    (∫ t in Ioi (0 : ℝ), ∫ p, integrand (q p) t ∂μ) =
      ∫ p, (∫ t in Ioi (0 : ℝ), integrand (q p) t) ∂μ := by
  have h := integrable_sphere_ray hn hK hv hq hm μ
  exact ⟨h.integral_prod_left, h.integral_prod_right,
    integral_integral_swap (f := fun t p => integrand (q p) t) h⟩

omit [MeasurableSpace Y] in
theorem compact_data {M δ : ℝ} (hδ : 0 < δ)
    (hm : ∀ p, ‖q p‖ ≤ M) (hd : ∀ p, δ ≤ ‖(q p).2.2.2.1‖) :
    ∃ K : Set (Data n), IsCompact K ∧ (∀ z ∈ K, z.2.2.2.1 ≠ 0) ∧ ∀ p, q p ∈ K := by
  have hc : Continuous (fun z : Data n => ‖z.2.2.2.1‖) := continuous_snd.snd.snd.fst.norm
  exact ⟨Metric.closedBall 0 M ∩ {z : Data n | δ ≤ ‖z.2.2.2.1‖},
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const hc),
    fun _ hz => norm_pos_iff.mp (hδ.trans_le hz.2),
    fun p => ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact hm p, hd p⟩⟩

end Ray
end KneserPoulsen
