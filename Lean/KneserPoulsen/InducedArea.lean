module

public import KneserPoulsen.GeometricJacobian

/-!
§3.4. Weighted change of variables and local areas

All measures use the same Euclidean sphere as in Theorem B. The
pullback formula holds on every measurable subset of the source.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace MeasureTheory
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

open Hyperbolic Radial Flat

namespace StrictSupport

variable {u : Space (n+1) → ℝ} {p θ : Space (n+1)}

def dVg (u : Space (n+1) → ℝ) : Measure (Sphere n) :=
  (area n).withDensity fun θ => ENNReal.ofReal (volumeFactor u θ.val n)

variable (hu : StrictSupport u)

include hu

theorem volume_continuous :
    Continuous (fun θ : Sphere n => volumeFactor u θ.val n) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hx := ne_zero_of_mem_unit_sphere x
  exact (((hu.sqrtR_smooth hx).continuousAt.div ((hu.r_smooth hx).continuousAt.pow (n+1))
    (pow_ne_zero _ (hu.r_pos hx).ne'))).comp continuous_subtypeVal.continuousAt

theorem volume_finite : IsFiniteMeasure (dVg u) := by
  have hi := hu.volume_continuous.integrable_of_hasCompactSupport (μ := area n)
    (HasCompactSupport.of_compactSpace _)
  apply isFiniteMeasure_withDensity
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun θ =>
    (hu.volumeFactor_pos (ne_zero_of_mem_unit_sphere θ) _).le)]
  exact ENNReal.ofReal_ne_top

variable (hp : ‖p‖ < 1) (hg : Separated u p) (w : Space (n+1))

include hp hg

theorem areaDensity_continuous : Continuous (areaDensity u p w) := by
  have hc := (hu.Ω_extension hg w).jacobian_continuous
  have he : areaDensity u p w = fun θ =>
      Extension.jacobian (Ω u p w) θ / volumeFactor u θ.val n := by
    funext θ
    rw [hu.jacobian hp hg, mul_div_cancel_left₀ _ (hu.volumeFactor_pos
      (ne_zero_of_mem_unit_sphere θ) _).ne']
  rw [he]
  exact hc.div hu.volume_continuous (fun θ =>
    (hu.volumeFactor_pos (ne_zero_of_mem_unit_sphere θ) _).ne')

theorem Ω_area_map (hn : 0 < n) :
    Measure.map (hu.Ω_extension hg w).sphereMap
      ((dVg u).withDensity fun θ => ENNReal.ofReal (areaDensity u p w θ)) = area n := by
  rw [dVg, ← withDensity_mul _ hu.volume_continuous.measurable.ennreal_ofReal
    (hu.areaDensity_continuous hp hg w).measurable.ennreal_ofReal]
  have he : (fun θ : Sphere n => ENNReal.ofReal (volumeFactor u θ.val n)) *
      (fun θ => ENNReal.ofReal (areaDensity u p w θ)) =
      fun θ => ENNReal.ofReal (Extension.jacobian (Ω u p w) θ) := by
    funext θ
    rw [Pi.mul_apply, hu.jacobian hp hg, ENNReal.ofReal_mul
      (hu.volumeFactor_pos (ne_zero_of_mem_unit_sphere θ) _).le]
  rw [he]
  exact (hu.Ω_extension hg w).area_map (hu.Ω_bijective hg w hn)

theorem areaDensity_integral (hn : 0 < n) {s : Set (Sphere n)} (hs : MeasurableSet s) :
    (∫ θ in s, areaDensity u p w θ ∂dVg u) =
      (area n).real ((hu.Ω_extension hg w).sphereMap '' s) := by
  have hc := (hu.Ω_extension hg w).sphereMap_continuous
  have hi := ((hu.Ω_extension hg w).sphere_bijective (hu.Ω_bijective hg w hn)).injective
  have hm := (hc.measurableEmbedding hi).measurableSet_image.mpr hs
  have h := congrArg (fun m : Measure (Sphere n) => m ((hu.Ω_extension hg w).sphereMap '' s))
    (hu.Ω_area_map hp hg w hn)
  rw [Measure.map_apply hc.measurable hm, Set.preimage_image_eq _ hi, withDensity_apply _ hs] at h
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun θ => (hu.areaDensity_pos hp hg w θ).le)
    (hu.areaDensity_continuous hp hg w).aestronglyMeasurable, h, measureReal_def]

theorem areaDensity_total (hn : 0 < n) :
    (∫ θ, areaDensity u p w θ / (area n).real univ ∂dVg u) = 1 := by
  have h := hu.areaDensity_integral hp hg w hn MeasurableSet.univ
  rw [setIntegral_univ, image_univ, range_eq_univ.mpr
    ((hu.Ω_extension hg w).sphere_bijective (hu.Ω_bijective hg w hn)).surjective] at h
  rw [integral_div, h, div_self (area_univ_pos n).ne']

end StrictSupport
end KneserPoulsen
