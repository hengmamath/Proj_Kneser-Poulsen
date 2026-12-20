module

public import KneserPoulsen.RadialExtension

/-!
# A weighted version of the sector-volume identity

The volume inside the open unit ball, with the origin removed, pushes
forward to spherical area divided by the ambient dimension. The arbitrary
value of the direction at zero never enters the calculation.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory NormedSpace Metric
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace ENNReal

namespace Radial

open Flat

variable {x : Space (n+1)} {s : Set (Sphere n)}

open scoped Classical in
def direction (x : Space (n+1)) : Sphere n :=
  if h : x = 0 then
    ⟨EuclideanSpace.single (0 : Fin (n+1)) (1:ℝ), mem_sphere_zero_iff_norm.mpr (by simp)⟩
  else ⟨NormedSpace.normalize x, mem_sphere_zero_iff_norm.mpr (norm_normalize h)⟩

theorem direction_val (hx : x ≠ 0) : (direction x).val = NormedSpace.normalize x := by
  simp [direction, hx]

theorem direction_measurable : Measurable (direction (n := n)) := by
  apply measurable_of_measurable_on_compl_singleton (0 : Space (n+1))
  have he : (fun x : {x : Space (n+1) | x ≠ 0} => (direction x.val).val) =
      fun x => ‖x.val‖⁻¹ • x.val := funext fun x => direction_val x.property
  apply (MeasurableEmbedding.subtypeVal
    (show MeasurableSet (Sphere n) from isClosed_sphere.measurableSet)).measurable_comp_iff.mp
  change Measurable (fun x : {x : Space (n+1) | x ≠ 0} => (direction x.val).val)
  rw [he]
  exact measurable_subtypeVal.norm.inv.smul measurable_subtypeVal

theorem mem_sector_iff :
    x ∈ sector s ↔ ‖x‖ ∈ Ioo (0 : ℝ) 1 ∧ direction x ∈ s := by
  rw [mem_sector]
  refine and_congr_right fun hx => ?_
  rw [← direction_val (norm_pos_iff.mp hx.1)]
  exact Subtype.val_injective.mem_set_image

theorem sector_inter (s t : Set (Sphere n)) :
    sector (t ∩ s) = direction ⁻¹' t ∩ sector s := by
  ext x
  simp only [mem_sector_iff, mem_inter_iff, mem_preimage]
  tauto

theorem area_sector (hs : MeasurableSet s) :
    (area n).restrict s =
      ((n+1 : ℕ) : ℝ≥0∞) • (volume.restrict (sector s)).map direction := by
  ext t ht
  rw [Measure.restrict_apply ht, area, Measure.toSphere_apply' _ (ht.inter hs),
    finrank_euclideanSpace_fin, smul_apply,
    Measure.map_apply direction_measurable ht, Measure.restrict_apply (direction_measurable ht),
    smul_eq_mul, ← sector_inter]
  rfl

theorem weighted_sector (hs : MeasurableSet s) {J : Sphere n → ℝ≥0∞} (hJ : Measurable J) :
    (∫⁻ p in s, J p ∂area n) =
      ((n+1 : ℕ) : ℝ≥0∞) * ∫⁻ x in sector s, J (direction x) := by
  rw [area_sector hs, lintegral_smul_measure, smul_eq_mul, lintegral_map hJ direction_measurable]

end Radial
end KneserPoulsen
