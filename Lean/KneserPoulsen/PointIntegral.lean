module

public import KneserPoulsen.PointJacobian

/-!
§7.1. Integrating the limiting density and applying Fatou's lemma.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory NormedSpace
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open Flat
open scoped RealInnerProductSpace

namespace PointCap

open Radial
open scoped ENNReal

open StrictSupport Hyperbolic

variable {u : Space (n+1) → ℝ} {p θ : Space (n+1)} {s : C(Sphere n, ℝ)}

open InnerProductSpace
variable {F G : Space (n+1) → ℝ}

theorem affine_integral (T : Space (n+1) →L[ℝ] Space (n+1)) (hT : 0 < T.det)
    (b : Space (n+1)) {f : Space (n+1) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ v, ENNReal.ofReal T.det * f (b + T v)) = ∫⁻ y, f y := by
  have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (Space (n+1)))
    (f := T.toLinearMap) hT.ne'
  change Measure.map T volume = ENNReal.ofReal |T.det⁻¹| • volume at h
  have hm : Measurable (fun v => f (b+v)) := hf.comp (measurable_const.add measurable_id)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_map hm T.continuous.measurable,
    h, lintegral_smul_measure, smul_eq_mul, abs_of_pos (inv_pos.mpr hT),
    ENNReal.ofReal_inv_of_pos hT, ENNReal.mul_inv_cancel_left
      (ENNReal.ofReal_pos.mpr hT).ne' ENNReal.ofReal_ne_top,
    lintegral_add_left_eq_self]

theorem limitIntegral (hu : StrictSupport u) (hn : 0 < n) (hh : ‖θ‖ = 1)
    (hf : SmoothOne F) (hg : SmoothOne G) (hp : 0 < G θ / r u θ) :
    (∫⁻ v in {v | 0 < ⟪θ,v⟫}, ENNReal.ofReal
      ((volumeFactor u θ n * (G θ / r u θ) * curvature u θ n) * kernel (limitJet u θ F G v))) =
      ENNReal.ofReal (capFraction n (F θ / r u θ)) := by
  have hx := norm_pos_iff.mp (zero_lt_one.trans_eq hh.symm)
  let S : Set (Space (n+1)) := {y | F θ / r u θ < ⟪axis u θ,y⟫}
  have hS : MeasurableSet S := measurableSet_lt measurable_const
    (continuous_const.inner continuous_id).measurable
  have hT : 0 < (limitLinear u θ G).det := by
    rw [limitLinear_det hu hh hg]
    exact mul_pos (mul_pos (hu.volumeFactor_pos hx n) hp) (hu.curvature_positive hh n)
  have hk : Measurable (kernel (n := n)) :=
    measurable_const.div ((jetLength_continuous _).measurable.pow_const _)
  have he := affine_integral _ hT (boostLinear (N u θ) (gradient F θ))
    ((hk.ennreal_ofReal).indicator hS)
  rw [lintegral_indicator hS, ← ofReal_integral_eq_lintegral_ofReal
    (kernel_integrable hn).integrableOn (Eventually.of_forall (kernel_nonneg hn))] at he
  rw [← kernel_halfspace hn (hu.axis_unit hx), ← he]
  rw [← lintegral_indicator (show MeasurableSet {v | 0 < ⟪θ,v⟫} from
    measurableSet_lt measurable_const (continuous_const.inner continuous_id).measurable)]
  apply lintegral_congr
  intro v
  have hi : limitJet u θ F G v ∈ S ↔ 0 < ⟪θ,v⟫ := by
    change F θ / r u θ < ⟪axis u θ,limitJet u θ F G v⟫ ↔ _
    rw [limitJet_component hu hx hf hg, lt_add_iff_pos_right, mul_pos_iff_of_pos_right hp]
  change _ = ENNReal.ofReal (limitLinear u θ G).det *
    S.indicator (fun y => ENNReal.ofReal (kernel y)) (limitJet u θ F G v)
  rw [← limitLinear_det hu hh hg]
  by_cases hv : 0 < ⟪θ,v⟫
  · rw [indicator_of_mem (show v ∈ {v | 0 < ⟪θ,v⟫} from hv), indicator_of_mem (hi.mpr hv),
      ENNReal.ofReal_mul hT.le]
  · rw [indicator_of_notMem (show v ∉ {v | 0 < ⟪θ,v⟫} from hv),
      indicator_of_notMem (mt hi.mp hv), mul_zero]

theorem fatou_subset {S : Set (Space (n+1))} (hS : MeasurableSet S)
    {f : ℕ → Space (n+1) → ℝ≥0∞} {g : Space (n+1) → ℝ≥0∞} {C : ℝ≥0∞}
    (hf : ∀ k, Measurable (f k)) (hc : ∀ k, (∫⁻ v, f k v) ≤ C)
    (hg : ∀ v ∈ S, Tendsto (fun k => f k v) atTop (𝓝 (g v))) :
    (∫⁻ v in S, g v) ≤ C := by
  rw [← lintegral_indicator hS]
  refine le_trans (lintegral_mono ?_) ((lintegral_liminf_le (u := atTop) hf).trans
    (liminf_le_of_frequently_le (Frequently.of_forall hc)))
  intro v
  dsimp only
  by_cases hv : v ∈ S
  · rw [indicator_of_mem hv, (hg v hv).liminf_eq]
  · rw [indicator_of_notMem hv]
    exact bot_le

end PointCap
end KneserPoulsen
