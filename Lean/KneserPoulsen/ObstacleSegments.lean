module

public import KneserPoulsen.RelaxedPath
public import KneserPoulsen.MainTheorems
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# §6.2. Right increments and the segments between two greatest heights

A continuous function increasing somewhere immediately to the right of
each nonterminal point after every positive linear tilt is nondecreasing.
This argument avoids differentiability in the relaxation parameter.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology

namespace KneserPoulsen

theorem compare_of_right_increments {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hc : ContinuousOn f (Icc a b))
    (h : ∀ t ∈ Ico a b, ∀ ε : ℝ, 0 < ε → ∃ u ∈ Ioc t b, f t - f u < ε * (u - t)) :
    f a ≤ f b := by
  rcases hab.eq_or_lt with h' | h'
  · rw [h']
  by_contra! hneg
  let ε := (f a - f b) / 2 / (b - a)
  have hp : 0 < ε := div_pos (half_pos (sub_pos.mpr hneg)) (sub_pos.mpr h')
  have he : ε * (b - a) = (f a - f b) / 2 := div_mul_cancel₀ _ (sub_pos.mpr h').ne'
  have hcont : ContinuousOn (fun t => f t + ε * t) (Icc a b) :=
    hc.add (continuous_const.mul continuous_id).continuousOn
  obtain ⟨t, ht, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hcont
  have htb : t < b := by
    refine ht.2.lt_of_ne fun heq => ?_
    have hle : f a + ε * a ≤ f t + ε * t := hm (left_mem_Icc.mpr hab)
    rw [heq] at hle
    linarith
  obtain ⟨u, hu, hlt⟩ := h t ⟨ht.1, htb⟩ ε hp
  have hle : f u + ε * u ≤ f t + ε * t := hm ⟨ht.1.trans hu.1.le, hu.2⟩
  linarith

theorem integral_unit_le {f : ℝ → ℝ} {c : ℝ} (hc : ContinuousOn f (Icc 0 1))
    (hb : ∀ r ∈ Icc (0 : ℝ) 1, f r ≤ c) :
    (∫ r in Icc (0 : ℝ) 1, f r) ≤ c := by
  have h := setIntegral_mono_on (μ := volume) hc.integrableOn_Icc
    (g := fun _ => c) continuousOn_const.integrableOn_Icc measurableSet_Icc hb
  simpa [setIntegral_const, Real.volume_real_Icc] using h

namespace RelaxedPath

variable {X : Type} [TopologicalSpace X] [CompactSpace X]
  {k v : C(X, ℝ)} (P : RelaxedPath k v)

def blend (t u r : ℝ) : C(X, ℝ) := (1 - r) • P.h t + r • P.h u

def domain : Set (ℝ × C(X, ℝ)) :=
  {p | p.1 ∈ Icc P.a P.b ∧ p.2 ∈ P.A p.1 ∧ p.2 ∈ Icc k v}

theorem mem_domain {t} (ht : t ∈ Icc P.a P.b) : (t, P.h t) ∈ P.domain :=
  ⟨ht, (P.greatest ht).1.1, P.lower ht, P.upper ht⟩

variable {t u r : ℝ}

theorem blend_between (ht : t ∈ Icc P.a P.b) (hu : u ∈ Icc P.a P.b)
    (htu : t ≤ u) (hr : r ∈ Icc (0 : ℝ) 1) :
    P.blend t u r ∈ Icc (P.h t) (P.h u) := by
  have hle (x : X) : P.h t x ≤ P.h u x := P.path_mono ht hu htu x
  constructor
  · intro x
    change P.h t x ≤ (1 - r) * P.h t x + r * P.h u x
    linarith [mul_le_mul_of_nonneg_left (hle x) hr.1]
  · intro x
    change (1 - r) * P.h t x + r * P.h u x ≤ P.h u x
    linarith [mul_le_mul_of_nonneg_left (hle x) (sub_nonneg.mpr hr.2)]

theorem blend_mem (ht : t ∈ Icc P.a P.b) (hu : u ∈ Icc P.a P.b)
    (htu : t ≤ u) (hr : r ∈ Icc (0 : ℝ) 1) :
    (u, P.blend t u r) ∈ P.domain := by
  have h := P.blend_between ht hu htu hr
  refine ⟨hu, ?_, (P.lower ht).trans h.1, h.2.trans (P.upper hu)⟩
  have hc := P.convex (x := (P.h t, u)) (y := (P.h u, u))
    (P.monotone htu (P.greatest ht).1.1) (P.greatest hu).1.1
    (sub_nonneg.mpr hr.2) hr.1 (sub_add_cancel _ _)
  change _ ∈ P.A ((1 - r) * u + r * u) at hc
  rwa [← add_mul, sub_add_cancel, one_mul] at hc

theorem blend_dist (ht : t ∈ Icc P.a P.b) (hu : u ∈ Icc P.a P.b)
    (htu : t ≤ u) (hr : r ∈ Icc (0 : ℝ) 1) :
    dist (P.blend t u r) (P.h t) ≤ dist (P.h u) (P.h t) := by
  have h := P.blend_between ht hu htu hr
  refine (ContinuousMap.dist_le dist_nonneg).mpr fun x => ?_
  have h₁ : P.h t x ≤ P.blend t u r x := h.1 x
  have h₂ : P.blend t u r x ≤ P.h u x := h.2 x
  apply le_trans _ (ContinuousMap.dist_apply_le_dist x)
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h₁),
    abs_of_nonneg (sub_nonneg.mpr (h₁.trans h₂))]
  linarith

/-- Uniformity in the segment parameter follows directly from continuity
in both time and height, using the uniform metric for the latter. -/
theorem uniform_on_blend (ht : t ∈ Ico P.a P.b) {f : ℝ × C(X, ℝ) → ℝ}
    (hc : ContinuousWithinAt f P.domain (t, P.h t)) {c : ℝ} (hlt : f (t, P.h t) < c) :
    ∀ᶠ u in 𝓝[>] t, ∀ r ∈ Icc (0 : ℝ) 1, f (u, P.blend t u r) < c := by
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (hc.tendsto.eventually (gt_mem_nhds hlt)))
  have ht' : t ∈ Icc P.a P.b := ⟨ht.1, ht.2.le⟩
  have hlim : Tendsto (fun u => (u, P.h u)) (𝓝[>] t) (𝓝 (t, P.h t)) := by
    have h := (continuousOn_id.prodMk P.lipschitz.continuousOn) t ht'
    exact h.tendsto.mono_left (nhdsWithin_le_of_mem (mem_of_superset (Icc_mem_nhdsGT ht.2) (Icc_subset_Icc ht.1 le_rfl)))
  filter_upwards [Ioc_mem_nhdsGT ht.2, hlim.eventually (ball_mem_nhds _ hδ)] with u hu hdist
  intro r hr
  have hu' : u ∈ Icc P.a P.b := ⟨ht.1.trans hu.1.le, hu.2⟩
  apply hd _ (P.blend_mem ht' hu' hu.1.le hr)
  rw [mem_ball]
  rw [Prod.dist_eq] at hdist ⊢
  exact lt_of_le_of_lt (max_le_max le_rfl (P.blend_dist ht' hu' hu.1.le hr)) hdist

end RelaxedPath
end KneserPoulsen
