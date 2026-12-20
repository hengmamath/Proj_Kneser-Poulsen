module

public import KneserPoulsen.WeightedSectors

/-!
# Surface change of variables via a norm-preserving homogeneous extension

This proof handles every measurable set on the target sphere. The
ambient change of variables only uses derivatives away from zero.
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

namespace Extension

variable {f : Space (n+1) → Space (n+1)} (h : Extension f)

def sphereMap (h : Extension f) (p : Sphere n) : Sphere n :=
  ⟨f p.val, mem_sphere_zero_iff_norm.mpr ((h.norm p.val).trans (norm_eq_of_mem_sphere p))⟩

def jacobian (f : Space (n+1) → Space (n+1)) (p : Sphere n) :=
  |(fderiv ℝ f p.val).det|

theorem sphereMap_continuous (h : Extension f) : Continuous h.sphereMap :=
  Continuous.subtype_mk (continuous_iff_continuousAt.mpr fun p =>
    (h.diff (ne_zero_of_mem_unit_sphere p)).continuousAt.comp continuous_subtypeVal.continuousAt) _

theorem jacobian_continuous (h : Extension f) : Continuous (jacobian f) := by
  apply Continuous.abs
  apply ContinuousLinearMap.continuous_det.comp
  rw [continuous_iff_continuousAt]
  intro p
  exact ((h.smooth _ (ne_zero_of_mem_unit_sphere p)).fderiv_right (m := 1)
    (by simp)).continuousAt.comp continuous_subtypeVal.continuousAt

theorem map_direction (h : Extension f) (hx : x ≠ 0) :
    h.sphereMap (direction x) = direction (f x) := by
  apply Subtype.ext
  change f (direction x).val = _
  rw [direction_val hx, direction_val (h.ne hx), NormedSpace.normalize, NormedSpace.normalize,
    h.homogeneous _ (inv_pos.mpr (norm_pos_iff.mpr hx)), h.norm]

theorem preimage_sector (h : Extension f) (s : Set (Sphere n)) :
    sector (h.sphereMap ⁻¹' s) = f ⁻¹' sector s := by
  ext x
  simp only [mem_preimage, mem_sector_iff, h.norm]
  refine and_congr_right fun hx => ?_
  rw [h.map_direction (norm_pos_iff.mp hx.1)]

theorem jacobian_direction (h : Extension f) (hx : x ≠ 0) :
    jacobian f (direction x) = |(fderiv ℝ f x).det| := by
  rw [jacobian, direction_val hx, NormedSpace.normalize,
    h.differential hx (inv_pos.mpr (norm_pos_iff.mpr hx))]

theorem image_sector (h : Extension f) (hf : Function.Surjective f) (s : Set (Sphere n)) :
    f '' sector (h.sphereMap ⁻¹' s) = sector s := by
  rw [h.preimage_sector, image_preimage_eq _ hf]

theorem area_map (h : Extension f) (hf : Function.Bijective f) :
    Measure.map h.sphereMap ((area n).withDensity fun p => ENNReal.ofReal (jacobian f p)) =
      area n := by
  ext s hs
  have h₀ := h.sphereMap_continuous.measurable
  have hm := sector_measurable (h₀ hs)
  have hn : ∀ x ∈ sector (h.sphereMap ⁻¹' s), x ≠ 0 :=
    fun x hx => norm_pos_iff.mp (mem_sector_iff.mp hx).1.1
  have he : EqOn (fun x => ENNReal.ofReal (jacobian f (direction x)))
      (fun x => ENNReal.ofReal |(fderiv ℝ f x).det|) (sector (h.sphereMap ⁻¹' s)) :=
    fun x hx => congrArg ENNReal.ofReal (h.jacobian_direction (hn x hx))
  rw [Measure.map_apply h₀ hs, withDensity_apply _ (h₀ hs),
    weighted_sector (h₀ hs) h.jacobian_continuous.measurable.ennreal_ofReal,
    setLIntegral_congr_fun hm he,
    lintegral_abs_det_fderiv_eq_addHaar_image volume hm
      (fun x hx => (h.diff (hn _ hx)).hasFDerivAt.hasFDerivWithinAt) hf.1.injOn,
    h.image_sector hf.2, area, Measure.toSphere_apply' _ hs, finrank_euclideanSpace_fin]
  rfl

end Extension
end Radial
end KneserPoulsen
