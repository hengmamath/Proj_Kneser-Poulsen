module

public import KneserPoulsen.SmallShift
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# §8.3. Strict minimality below a boundary height

Fix a short segment first, using the derivative on the larger relaxation.
All sufficiently close starting heights then enter the interior by the end
of that segment. It suffices to take any boundary crossing.
-/

public section
open Set Filter
open scoped Topology

namespace KneserPoulsen

variable {X : Type} [TopologicalSpace X] [CompactSpace X]
  {C R T : Set C(X, ℝ)} {B D : C(X, ℝ) → ℝ} {s z : C(X, ℝ)}

omit [CompactSpace X] in
theorem hasDerivAt_shift {v : C(X, ℝ)} {t d : ℝ}
    (h : HasDerivAt (fun r : ℝ => B (v + t • z + r • z)) d 0) :
    HasDerivAt (fun r : ℝ => B (v + r • z)) d t := by
  have ht : HasDerivAt (fun r : ℝ => B (v + t • z + r • z)) d (t - t) := by
    rwa [sub_self]
  apply (ht.comp_sub_const t t).congr_of_eventuallyEq
  exact Eventually.of_forall fun r => by
    dsimp only
    rw [add_assoc, ← add_smul, add_sub_cancel]

/-- The sets R and T stand for relaxation a and 2a. The order hypothesis
is imposed only on the unrelaxed heights. -/
theorem strict_local_minimum (hC : IsCompact C) (hs : s ∈ boundaryHeights C)
    (hmin : IsMinOn B (boundaryHeights C) s) (hz : ∀ θ, 0 < z θ)
    (horder : ∀ k ∈ C, ∀ w ∈ C, (∀ θ, k θ ≤ w θ) → k ≠ w → B w < B k)
    (hrelax : ∀ᶠ p : C(X, ℝ) × ℝ in 𝓝 s ×ˢ 𝓝[≥] 0, p.1 ∈ R → p.1 + p.2 • z ∈ T)
    (hproj : ∀ v ∈ T, v ∈ frontier (obstacles C) → ProjectedBelow C B v (B v))
    (hd : ∀ v ∈ T, HasDerivAt (fun r : ℝ => B (v + r • z)) (D v) 0)
    (hcont : ContinuousWithinAt D T s) (hneg : D s < 0) :
    ∀ᶠ v in 𝓝 s, v ∈ R → (∀ θ, v θ ≤ s θ) → v ≠ s → B s < B v := by
  have hneg' := eventually_nhdsWithin_iff.mp (hcont.tendsto.eventually (gt_mem_nhds hneg))
  have ht : Tendsto (fun p : C(X, ℝ) × ℝ => p.1 + p.2 • z)
      (𝓝 s ×ˢ 𝓝[≥] 0) (𝓝 s) := by
    have h := (tendsto_fst (g := 𝓝[≥] (0 : ℝ)) (f := 𝓝 s)).add
      ((tendsto_snd.mono_right nhdsWithin_le_nhds).smul_const z)
    simpa using h
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_prod_iff.mp (hrelax.and (ht.eventually hneg'))
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp hV
  have hin := (opposite_shifts hs hz hδ).1
  have hc : Continuous (fun v : C(X, ℝ) => v + δ • z) := by fun_prop
  filter_upwards [hU, (hc.tendsto s).eventually (isOpen_interior.mem_nhds hin)] with v hv hend
  intro hr hle hne
  have hs' : v ∉ interior (obstacles C) := by
    intro hi
    obtain ⟨k, hk, hkv⟩ := interior_obstacles_iff.mp hi
    exact (boundaryHeights_iff.mp hs).2 ⟨k, hk, fun θ => (hkv θ).trans_le (hle θ)⟩
  obtain ⟨t, htc, hfront⟩ := boundary_on_segment (isClosed_obstacles hC) hs' hδ hend
  have hseg (r : ℝ) (hr' : r ∈ Icc (0 : ℝ) δ) :
      v + r • z ∈ T ∧ D (v + r • z) < 0 := by
    have hp := hUV (show (v, r) ∈ U ×ˢ V from ⟨hv, hsub hr'⟩)
    exact ⟨hp.1 hr, hp.2 (hp.1 hr)⟩
  have hp := hproj _ (hseg _ htc).1 hfront
  rcases htc.1.eq_or_lt with he | htpos
  · rw [← he, zero_smul, add_zero] at hp
    exact strict_boundary_minimum hs.1 hp hle hne horder
  have hd' (r : ℝ) (hr' : r ∈ Icc (0 : ℝ) δ) :
      HasDerivAt (fun b : ℝ => B (v + b • z)) (D (v + r • z)) r :=
    hasDerivAt_shift (hd _ (hseg r hr').1)
  have ha : StrictAntiOn (fun r : ℝ => B (v + r • z)) (Icc 0 δ) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun r hr' => (hd' r hr').continuousAt.continuousWithinAt) ?_
    intro r hr'
    rw [(hd' r (interior_subset hr')).deriv]
    exact (hseg _ (interior_subset hr')).2
  have hlt := ha (left_mem_Icc.mpr hδ.le) htc htpos
  dsimp only at hlt
  rw [zero_smul, add_zero] at hlt
  exact (boundary_minimum_le hmin hfront hp).trans_lt hlt

end KneserPoulsen
