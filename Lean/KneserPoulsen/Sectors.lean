module

public import KneserPoulsen.Chart
import Mathlib.Tactic.Positivity

/-!
# Sector volumes in the shrinking chart

The solid sector of a measurable set of directions has volume equal to its
surface area divided by the ambient dimension. Pulling back by scaling the n
horizontal coordinates changes every such volume by the same positive factor.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Metric NormedSpace WithLp
open scoped Pointwise ENNReal

namespace KneserPoulsen.Flat

variable {n : ℕ}

def sector (s : Set (Sphere n)) : Set (Space (n+1)) :=
  Ioo (0 : ℝ) 1 • (Subtype.val '' s)

theorem mem_sector {s : Set (Sphere n)} {v : Space (n+1)} :
    v ∈ sector s ↔ ‖v‖ ∈ Ioo (0 : ℝ) 1 ∧ NormedSpace.normalize v ∈ Subtype.val '' s := by
  constructor
  · rintro ⟨t, ht, _, ⟨x, hx, rfl⟩, rfl⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht.1, norm_eq_of_mem_sphere, mul_one,
      normalize_smul_of_pos ht.1, normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere x)]
    exact ⟨ht, mem_image_of_mem _ hx⟩
  · rintro ⟨hv, hd⟩
    exact ⟨_, hv, _, hd, norm_smul_normalize v⟩

theorem sector_measurable {s : Set (Sphere n)} (hs : MeasurableSet s) :
    MeasurableSet (sector s) := by
  have hn : Measurable (NormedSpace.normalize : Space (n+1) → Space (n+1)) :=
    measurable_id.norm.inv.smul measurable_id
  have hi := (MeasurableEmbedding.subtypeVal
    (show MeasurableSet (Sphere n) from isClosed_sphere.measurableSet)).measurableSet_image' hs
  have heq : sector s = (fun v => ‖v‖) ⁻¹' Ioo (0 : ℝ) 1 ∩
      NormedSpace.normalize ⁻¹' (Subtype.val '' s) := Set.ext fun _ => mem_sector
  rw [heq]
  exact (measurableSet_Ioo.preimage measurable_id.norm).inter (hi.preimage hn)

def pulledSector (ε : ℝ) (s : Set (Sphere n)) : Set (ℝ × Space n) :=
  (fun z => lift ε z.1 z.2) ⁻¹' sector s

theorem pulledSector_measurable (ε : ℝ) {s : Set (Sphere n)} (hs : MeasurableSet s) :
    MeasurableSet (pulledSector ε s) :=
  (sector_measurable hs).preimage (lift_continuous ε).measurable

private theorem volume_scale_preimage {ε : ℝ} (hε : 0 < ε)
    {A : Set (ℝ × Space n)} (hA : MeasurableSet A) :
    volume ((fun z : ℝ × Space n => (z.1, ε • z.2)) ⁻¹' A) =
      ENNReal.ofReal |(ε ^ n)⁻¹| * volume A := by
  have hm : Measurable (fun z : ℝ × Space n => (z.1, ε • z.2)) :=
    (continuous_fst.prodMk (continuous_snd.const_smul ε)).measurable
  rw [Measure.volume_eq_prod, Measure.prod_apply (hA.preimage hm), Measure.prod_apply hA,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro t
  have h := (volume : Measure (Space n)).addHaar_preimage_smul hε.ne' (Prod.mk t ⁻¹' A)
  rw [finrank_euclideanSpace_fin] at h
  exact h

theorem volume_pulledSector {ε : ℝ} (hε : 0 < ε) {s : Set (Sphere n)} (hs : MeasurableSet s) :
    volume (pulledSector ε s) = ENNReal.ofReal |(ε ^ n)⁻¹| * volume (sector s) := by
  have hm := (frame n).measurePreserving.comp (volume_preserving_toLp ℝ (Space n))
  have hs' := sector_measurable hs
  have h := volume_scale_preimage hε (hs'.preimage hm.measurable)
  rw [hm.measure_preimage hs'.nullMeasurableSet] at h
  exact h

theorem pulledSector_le {ε : ℝ} (hε : 0 < ε) {s t : Set (Sphere n)}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hle : area n s ≤ area n t) :
    volume (pulledSector ε s) ≤ volume (pulledSector ε t) := by
  have heq (u : Set (Sphere n)) (hu : MeasurableSet u) :
      area n u = ((n + 1 : ℕ) : ℝ≥0∞) * volume (sector u) := by
    rw [area, Measure.toSphere_apply' _ hu, finrank_euclideanSpace_fin]
    rfl
  rw [heq _ hs, heq _ ht] at hle
  rw [volume_pulledSector hε hs, volume_pulledSector hε ht]
  have hn : ((n + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by simp
  exact mul_le_mul_right ((ENNReal.mul_le_mul_iff_right hn
    (ENNReal.natCast_ne_top _)).mp hle) _

end KneserPoulsen.Flat
