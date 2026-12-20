module

public import KneserPoulsen.RayTail

/-!
# Passing finite ray integrals to the closure of a shift-stable set

A convergent sequence and its limit form a compact set. Joint continuity
on its product with a finite time interval is sufficient for domination.
The cost identity passes to the closure before any differentiation.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology ContDiff Matrix.Norms.L2Operator

namespace KneserPoulsen

open Garding Matrix

variable {n : ℕ} {γ ε d t : ℝ}

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : Set E} {B mass : E → ℝ} {s z : E} {a : ℝ}

theorem along_shift (hshift : ∀ s ∈ A, ∀ r : ℝ, 0 ≤ r → s + r • z ∈ A)
    (hc : ContinuousOn mass A) (hs : s ∈ A) :
    ContinuousOn (fun r : ℝ => mass (s + r • z)) (Ici 0) :=
  hc.comp (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
    (fun _ hr => hshift s hs _ hr)

theorem tendsto_ray_integral (hshift : ∀ s ∈ A, ∀ r : ℝ, 0 ≤ r → s + r • z ∈ A)
    (hc : ContinuousOn mass A) (hs : s ∈ A) {u : ℕ → E} (hu : ∀ i, u i ∈ A)
    (hl : Tendsto u atTop (𝓝 s)) (ha : 0 ≤ a) :
    Tendsto (fun i => ∫ r in (0 : ℝ)..a, mass (u i + r • z)) atTop
      (𝓝 (∫ r in (0 : ℝ)..a, mass (s + r • z))) := by
  have hsub : insert s (range u) ⊆ A := insert_subset hs (range_subset_iff.mpr hu)
  have hm : ContinuousOn (fun p : E × ℝ => mass (p.1 + p.2 • z))
      (insert s (range u) ×ˢ Icc 0 a) :=
    hc.comp (continuous_fst.add (continuous_snd.smul continuous_const)).continuousOn
      (fun p hp => hshift _ (hsub hp.1) p.2 hp.2.1)
  obtain ⟨M, hM⟩ := (hl.isCompact_insert_range.prod isCompact_Icc).exists_bound_of_continuousOn hm
  simp_rw [intervalIntegral.integral_of_le ha]
  apply tendsto_integral_of_dominated_convergence (fun _ => M)
  · intro i
    exact ((along_shift hshift hc (hu i)).mono (show Ioc 0 a ⊆ Ici 0 from
      fun _ h => h.1.le)).aestronglyMeasurable
      measurableSet_Ioc
  · exact integrable_const _
  · intro i
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact hM (u i, r) ⟨mem_insert_of_mem _ (mem_range_self i), hr.1.le, hr.2⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact (hc _ (hshift _ hs r hr.1.le)).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hl.add tendsto_const_nhds,
        Eventually.of_forall fun i => hshift _ (hu i) r hr.1.le⟩)

theorem drop_of_closure (hshift : ∀ s ∈ closure A, ∀ r : ℝ, 0 ≤ r → s + r • z ∈ closure A)
    (hc : ContinuousOn mass (closure A)) (hB : ContinuousOn B (closure A))
    (hd : ∀ s ∈ A, ∀ a : ℝ, 0 ≤ a →
      B s - B (s + a • z) = ∫ r in (0 : ℝ)..a, mass (s + r • z))
    (hs : s ∈ closure A) (ha : 0 ≤ a) :
    B s - B (s + a • z) = ∫ r in (0 : ℝ)..a, mass (s + r • z) := by
  obtain ⟨u, hu, hl⟩ := mem_closure_iff_seq_limit.mp hs
  have hu' i := subset_closure (hu i)
  have hi := tendsto_ray_integral hshift hc hs hu' hl ha
  have h₁ := (hB s hs).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hl, Eventually.of_forall hu'⟩)
  have h₂ := (hB _ (hshift _ hs a ha)).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hl.add tendsto_const_nhds,
      Eventually.of_forall fun i => hshift _ (hu' i) a ha⟩)
  exact tendsto_nhds_unique ((h₁.sub h₂).congr' (Eventually.of_forall fun i => hd _ (hu i) a ha)) hi

/-- Use one backward translation to place zero in the interior of the
admissible integration interval. No derivative at a nonsmooth limit is assumed. -/
theorem derivative_of_closure
    (hshift : ∀ s ∈ closure A, ∀ r : ℝ, 0 ≤ r → s + r • z ∈ closure A)
    (hc : ContinuousOn (fun s => mass (s-z)) (closure A))
    (hB : ContinuousOn (fun s => B (s-z)) (closure A))
    (hd : ∀ s ∈ A, ∀ a : ℝ, 0 ≤ a →
      B (s-z) - B (s + a • z - z) = ∫ r in (0 : ℝ)..a, mass (s + r • z - z))
    (hs : s ∈ closure A) :
    HasDerivAt (fun t : ℝ => B (s + t • z)) (-mass s) 0 := by
  let f := fun r : ℝ => mass (s + r • z - z)
  have hf : ContinuousOn f (Ici 0) := along_shift hshift hc hs
  have hi : IntervalIntegrable f volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact hf.mono Icc_subset_Ici_self
  have hmeas : StronglyMeasurableAtFilter f (𝓝 1) volume :=
    ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi (hf.mono Ioi_subset_Ici_self) 1 one_pos
  have hp := intervalIntegral.integral_hasDerivAt_right hi hmeas
    (hf.continuousAt (Ici_mem_nhds one_pos))
  have hu : HasDerivAt (fun t : ℝ => t + 1) 1 0 := (hasDerivAt_id' _).add_const _
  have he : HasDerivAt (fun t : ℝ => B (s-z) - ∫ r in (0 : ℝ)..t+1, f r) (-mass s) 0 := by
    have hp' : HasDerivAt (fun a : ℝ => ∫ r in (0 : ℝ)..a, f r) (mass s) (0+1) := by
      simpa only [f, zero_add, one_smul, add_sub_cancel_right] using hp
    simpa only [Function.comp_def, mul_one] using (hp'.comp 0 hu).const_sub (B (s-z))
  apply he.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with t ht
  have hh := drop_of_closure hshift hc hB hd hs (show 0 ≤ t+1 by linarith)
  rw [add_smul, one_smul, ← add_assoc, add_sub_cancel_right] at hh
  dsimp only [f]
  rw [← hh, sub_sub_cancel]

end KneserPoulsen
