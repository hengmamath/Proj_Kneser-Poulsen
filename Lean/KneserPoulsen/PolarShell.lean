module

public import KneserPoulsen.KernelHalfspace

/-!
§7.1. Polar coordinates for a nonnegative integrand on the exterior of a ball

The radial coordinate records the forward translation parameter. This
places the whole calculation in the (n+1)-dimensional ambient space.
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

theorem lintegral_polar {f : Sphere n × ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y : Space (n+1), f (direction y, ‖y‖)) =
      ∫⁻ x, ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (r^n) * f (x,r) ∂volume ∂area n := by
  let g := fun z : Sphere n × Ioi (0:ℝ) => f (z.1,z.2.val)
  have hg : Measurable g :=
    hf.comp (measurable_fst.prodMk (measurable_subtypeVal.comp measurable_snd))
  have h := (volume : Measure (Space (n+1))).measurePreserving_homeomorphUnitSphereProd
  rw [finrank_euclideanSpace_fin, Nat.succ_sub_one] at h
  have he (y : ({0}ᶜ : Set (Space (n+1)))) :
      g (homeomorphUnitSphereProd _ y) = f (direction y.val, ‖y.val‖) := by
    have hy : y.val ≠ 0 := y.property
    have hd : (homeomorphUnitSphereProd _ y).1 = direction y.val := by
      apply Subtype.ext
      rw [direction_val hy, homeomorphUnitSphereProd_apply_fst_coe]
      rfl
    unfold g
    rw [hd, homeomorphUnitSphereProd_apply_snd_coe]
  have ha := h.lintegral_comp hg
  simp_rw [he] at ha
  rw [lintegral_subtype_comap (measurableSet_singleton _).compl
      (fun y => f (direction y, ‖y‖)), restrict_compl_singleton, lintegral_prod _ hg.aemeasurable] at ha
  refine ha.trans (lintegral_congr fun x => ?_)
  have hm : Measurable (fun r : Ioi (0:ℝ) => g (x,r)) :=
    hg.comp (measurable_const.prodMk measurable_id)
  rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _
    ((measurable_subtypeVal.pow_const _).ennreal_ofReal) hm]
  exact lintegral_subtype_comap measurableSet_Ioi (fun r => ENNReal.ofReal (r^n) * f (x,r))

theorem exterior_integral {f : Sphere n × ℝ → ℝ} (hf : Measurable f)
    {a : ℝ} (ha : 0 < a) :
    (∫⁻ y : Space (n+1), if a < ‖y‖ then
      ENNReal.ofReal (f (direction y, ‖y‖-a) / ‖y‖^n) else 0) =
      ∫⁻ x, ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (f (x,t)) ∂volume ∂area n := by
  let F := fun z : Sphere n × ℝ => if a < z.2 then
    ENNReal.ofReal (f (z.1,z.2-a) / z.2^n) else 0
  have hF : Measurable F := by
    unfold F
    exact Measurable.ite (measurableSet_lt measurable_const measurable_snd)
      ((hf.comp (measurable_fst.prodMk (measurable_snd.sub measurable_const))).div
        (measurable_snd.pow_const _)).ennreal_ofReal measurable_const
  refine (lintegral_polar hF).trans (lintegral_congr fun x => ?_)
  let G := fun t : ℝ => ENNReal.ofReal (f (x,t))
  have he (r : ℝ) : ENNReal.ofReal (r^n) * F (x,r) = (Ioi a).indicator (fun r => G (r-a)) r := by
    by_cases h : a < r
    · have hr := ha.trans h
      simp only [F, G, h, ite_true, indicator_of_mem (mem_Ioi.mpr h)]
      rw [← ENNReal.ofReal_mul (pow_pos hr _).le, mul_div_cancel₀ _ (pow_pos hr _).ne']
    · simp [F, h]
  simp_rw [he]
  rw [← lintegral_indicator measurableSet_Ioi, indicator_indicator, inter_eq_right.mpr
    (Ioi_subset_Ioi ha.le), ← lintegral_add_right_eq_self _ a]
  rw [← lintegral_indicator measurableSet_Ioi]
  apply lintegral_congr
  intro r
  simp [indicator, G]

end PointCap
end KneserPoulsen
