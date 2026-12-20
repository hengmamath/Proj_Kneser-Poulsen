module

public import KneserPoulsen.CorrectedLine

/-!
§6.3. Detection of a positive limit by almost everywhere subsequences.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped ENNReal

theorem positive_limit_integral {m : Measure (Sphere n)} [m.IsOpenPosMeasure]
    {s w : C(Sphere n, ℝ)} (hne : s ≠ w) {F : ℕ → Sphere n → ℝ} {a : ℝ}
    (hi : ∀ i, Integrable (F i) m) (hn : ∀ i x, 0 ≤ F i x)
    (ht : Tendsto (fun i => ∫ x, F i x ∂m) atTop (𝓝 a))
    (h : ∀ x, ∀ b : ℕ → ℕ, StrictMono b →
      Tendsto (fun i => F (b i) x) atTop (𝓝 0) → s x = w x) :
    0 < a := by
  have hp : 0 ≤ a := ge_of_tendsto ht (Eventually.of_forall fun i => integral_nonneg (hn i))
  refine lt_of_le_of_ne hp fun he => ?_
  subst a
  have ht' : TendstoInMeasure m F atTop 0 := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
    have he := (ENNReal.continuous_ofReal.tendsto _).comp ht
    rw [ENNReal.ofReal_zero] at he
    refine he.congr' (Eventually.of_forall fun i => ?_)
    simp only [sub_zero,Function.comp_apply]
    rw [ofReal_integral_eq_lintegral_ofReal (hi i) (Eventually.of_forall (hn i)),
      eLpNorm_one_eq_lintegral_eNorm (hi i).aestronglyMeasurable]
    exact lintegral_congr fun x => (Real.eNorm_eq_ofReal (hn i x)).symm
  obtain ⟨b,hb,he⟩ := ht'.exists_seq_tendsto_ae
  exact hne (ContinuousMap.coe_injective (Measure.eq_of_ae_eq
    (he.mono fun x hx => h x b hb hx) s.continuous w.continuous))

open Flat

theorem StrictSupport.volume_full {u : Space (n+1) → ℝ} (hu : StrictSupport u) :
    (StrictSupport.dVg u).IsOpenPosMeasure := by
  have : (area n).IsOpenPosMeasure := by unfold area; infer_instance
  have ha : area n ≪ StrictSupport.dVg u :=
    withDensity_absolutelyContinuous' (ENNReal.continuous_ofReal.comp hu.volume_continuous).aemeasurable
      (Eventually.of_forall fun x => (ENNReal.ofReal_pos.mpr
        (hu.volumeFactor_pos (ne_zero_of_mem_unit_sphere x) n)).ne')
  exact ⟨fun U hU hne hz => (hU.measure_pos (area n) hne).ne' (ha hz)⟩

end KneserPoulsen
