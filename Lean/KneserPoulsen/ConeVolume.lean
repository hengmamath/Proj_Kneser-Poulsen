module

public import KneserPoulsen.Sectors
import Mathlib.Tactic.Positivity

/-! # §11.2. Limit cones and their volumes -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Pointwise ENNReal

namespace KneserPoulsen.Flat

variable {n : ℕ}

/-- A cone of height one. Its section at height t is the dilation of the base by t. -/
def cone (s : Set (Space n)) : Set (ℝ × Space n) :=
  {z | z.1 ∈ Ioo (0 : ℝ) 1 ∧ z.1⁻¹ • z.2 ∈ s}

theorem cone_measurable {s : Set (Space n)} (hs : MeasurableSet s) : MeasurableSet (cone s) :=
  (measurableSet_Ioo.preimage measurable_fst).inter
    (hs.preimage (measurable_fst.inv.smul measurable_snd))

private theorem section_volume (s : Set (Space n)) (t : ℝ) :
    volume (Prod.mk t ⁻¹' cone s) =
      (Ioo (0 : ℝ) 1).indicator (fun u => ENNReal.ofReal (u ^ n) * volume s) t := by
  by_cases ht : t ∈ Ioo (0 : ℝ) 1
  · have h : Prod.mk t ⁻¹' cone s = t • s := by
      ext x
      simp only [mem_preimage, cone, mem_ofPred_eq, ht, true_and,
        mem_smul_set_iff_inv_smul_mem₀ ht.1.ne']
    rw [indicator_of_mem ht, h, Measure.addHaar_smul_of_nonneg _ ht.1.le, finrank_euclideanSpace_fin]
  · have h : Prod.mk t ⁻¹' cone s = ∅ := by
      exact eq_empty_of_forall_notMem fun _ hx => ht hx.1
    rw [indicator_of_notMem ht, h, measure_empty]

private theorem integral_height_pow (n : ℕ) :
    (∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ n)) =
      ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
  have h := Measure.volumeIoiPow_apply_Iio n ⟨1, mem_Ioi.mpr one_pos⟩
  rw [Measure.volumeIoiPow, withDensity_apply _ measurableSet_Iio,
    setLIntegral_subtype measurableSet_Ioi _ (fun t : ℝ => ENNReal.ofReal (t ^ n)),
    image_subtype_val_Ioi_Iio] at h
  simpa only [one_pow] using h

theorem cone_volume {s : Set (Space n)} (hs : MeasurableSet s) :
    volume (cone s) = ENNReal.ofReal (1 / ((n : ℝ) + 1)) * volume s := by
  rw [Measure.volume_eq_prod, Measure.prod_apply (cone_measurable hs)]
  simp_rw [section_volume]
  rw [lintegral_indicator measurableSet_Ioo, lintegral_mul_const _ (by fun_prop), integral_height_pow]

theorem cone_volume_le_iff {s t : Set (Space n)} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    volume (cone s) ≤ volume (cone t) ↔ volume s ≤ volume t := by
  rw [cone_volume hs, cone_volume ht]
  exact ENNReal.mul_le_mul_iff_right (by positivity) ENNReal.ofReal_ne_top

end KneserPoulsen.Flat
