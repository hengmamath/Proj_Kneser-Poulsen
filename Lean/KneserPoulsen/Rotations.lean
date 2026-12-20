module

public import KneserPoulsen.Sectors
public import KneserPoulsen.CapFraction
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# §9. Orthogonal transformations and spherical area

Orthogonal changes of the spatial coordinates preserve round measure
by their action on the solid sectors. Reflections suffice for transitivity.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Metric
open scoped RealInnerProductSpace

namespace KneserPoulsen

abbrev SpatialIsometry (n : ℕ) :=
  EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))

variable {n : ℕ}

theorem sphere_inhabited (n : ℕ) : Nonempty (Sphere n) :=
  (NormedSpace.sphere_nonempty.mpr zero_le_one).coe_sort

def onSphere (R : SpatialIsometry n) : Sphere n ≃ᵢ Sphere n where
  toFun x := ⟨R x.val, mem_sphere_zero_iff_norm.mpr (by simp)⟩
  invFun x := ⟨R.symm x.val, mem_sphere_zero_iff_norm.mpr (by simp)⟩
  left_inv x := Subtype.ext (R.symm_apply_apply x.val)
  right_inv x := Subtype.ext (R.apply_symm_apply x.val)
  isometry_toFun := Isometry.of_dist_eq fun x y => R.dist_map x.val y.val

theorem onSphere_transitive (x y : Sphere n) : ∃ R : SpatialIsometry n, onSphere R x = y :=
  ⟨_, Subtype.ext (Submodule.reflection_sub ((norm_eq_of_mem_sphere x).trans
    (norm_eq_of_mem_sphere y).symm))⟩

theorem sector_preimage (R : SpatialIsometry n) (s : Set (Sphere n)) :
    Flat.sector (onSphere R ⁻¹' s) = R ⁻¹' Flat.sector s := by
  ext v
  constructor
  · rintro ⟨t, ht, _, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨t, ht, _, ⟨onSphere R x, hx, rfl⟩, (R.map_smul t x.val).symm⟩
  · intro hv
    obtain ⟨t, ht, _, ⟨x, hx, rfl⟩, he⟩ := hv
    refine ⟨t, ht, _, ⟨(onSphere R).symm x, ?_, rfl⟩, ?_⟩
    · rw [mem_preimage, IsometryEquiv.apply_symm_apply]
      exact hx
    · apply R.injective
      rw [map_smul]
      change t • R (R.symm x.val) = R v
      rwa [R.apply_symm_apply]

theorem area_preserving (R : SpatialIsometry n) :
    MeasurePreserving (onSphere R) (area n) (area n) := by
  have hm : Measurable (onSphere R) := (onSphere R).toHomeomorph.measurable
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, area, Measure.toSphere_apply' _ (hm hs),
    Measure.toSphere_apply' _ hs]
  congr 1
  change volume (Flat.sector (onSphere R ⁻¹' s)) = volume (Flat.sector s)
  rw [sector_preimage, R.measurePreserving.measure_preimage
    (Flat.sector_measurable hs).nullMeasurableSet]

theorem integral_onSphere (R : SpatialIsometry n) (f : Sphere n → ℝ) :
    (∫ x, f (onSphere R x) ∂area n) = ∫ x, f x ∂area n :=
  (area_preserving R).integral_comp (onSphere R).toHomeomorph.measurableEmbedding f

def sphereMean (f : Sphere n → ℝ) : ℝ :=
  (∫ x, f x ∂area n) / (area n).real univ

theorem integrable_sphere {f : Sphere n → ℝ} (hf : Continuous f) : Integrable f (area n) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

theorem sphereMean_le_some {f : Sphere n → ℝ} (hf : Continuous f) :
    ∃ x, sphereMean f ≤ f x := by
  have := sphere_inhabited n
  obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hf.continuousOn
  refine ⟨x, (div_le_iff₀ (area_univ_pos n)).mpr ?_⟩
  have h := integral_mono (integrable_sphere hf) (integrable_const (f x))
    (fun y => hx (mem_univ y))
  rwa [integral_const, smul_eq_mul, mul_comm] at h

variable {ι : Type} [Fintype ι] [Nonempty ι]

def rotationAverage (f : Sphere n → ℝ) (R : ι → SpatialIsometry n) (x : Sphere n) : ℝ :=
  (∑ i, f (onSphere (R i) x)) / (Fintype.card ι : ℝ)

omit [Nonempty ι] in
theorem continuous_rotationAverage {f : Sphere n → ℝ} (hf : Continuous f)
    (R : ι → SpatialIsometry n) : Continuous (rotationAverage f R) :=
  (continuous_finsetSum _ fun i _ => hf.comp (onSphere (R i)).continuous).div_const _

theorem sphereMean_rotationAverage {f : Sphere n → ℝ} (hf : Continuous f)
    (R : ι → SpatialIsometry n) : sphereMean (rotationAverage f R) = sphereMean f := by
  have hc : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  unfold sphereMean rotationAverage
  rw [integral_div, integral_finsetSum (f := fun i x => f (onSphere (R i) x)) _ (fun i _ => integrable_sphere
    (hf.comp (onSphere (R i)).continuous))]
  simp only [integral_onSphere, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_div_cancel_left₀ _ hc]

end KneserPoulsen
