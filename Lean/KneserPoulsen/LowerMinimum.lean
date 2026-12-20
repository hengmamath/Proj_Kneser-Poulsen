module

public import KneserPoulsen.StrictMinimum
import Mathlib.Tactic.Linarith

/-!
# §8.3. A lower obstacle and freedom to perturb

Compactness on a fixed closed ball isolates the strict minimum. The
projection to a tighter relaxation may touch its lower barrier. This
barrier is only used to estimate distance, never as a condition imposed
on the downward variations.
-/

public section
open Set Filter Metric
open scoped Topology

namespace KneserPoulsen

theorem isolate_strict_minimum {Y : Type} [TopologicalSpace Y] {B : Y → ℝ} {S U : Set Y} {s : Y}
    (hS : IsCompact S) (hB : ContinuousOn B S) (hU : IsOpen U) (hs : s ∈ U)
    (hmin : ∀ v ∈ S, v ≠ s → B s < B v) :
    ∃ b : ℝ, B s < b ∧ ∀ v ∈ S, B v < b → v ∈ U := by
  by_cases h : (S \ U).Nonempty
  · obtain ⟨w, hw, hw'⟩ := (hS.diff hU).exists_isMinOn h (hB.mono sdiff_subset)
    refine ⟨B w, hmin w hw.1 (fun he => hw.2 (he.symm ▸ hs)), ?_⟩
    intro v hv hv'
    exact by_contra (fun hn => (not_lt_of_ge (hw' (show v ∈ S \ U from ⟨hv, hn⟩))) hv')
  exact ⟨B s + 1, lt_add_one _, fun v hv _ => by_contra (fun hn => h ⟨v, hv, hn⟩)⟩

variable {X : Type} [TopologicalSpace X] [CompactSpace X]
  {R L : Set C(X, ℝ)} {B : C(X, ℝ) → ℝ} {s z : C(X, ℝ)}

omit [CompactSpace X] in
theorem isClosed_heights_below (u : C(X, ℝ)) : IsClosed {v : C(X, ℝ) | ∀ θ, v θ ≤ u θ} := by
  rw [ofPred_forall]
  exact isClosed_iInter fun θ => isClosed_le (continuous_eval_const θ) continuous_const

theorem exists_lower_minimum (hs : s ∈ R) (hz : ∀ θ, 0 < z θ)
    (hcompact : ∀ ρ : ℝ, 0 < ρ → IsCompact (R ∩ closedBall s ρ)) (hB : ContinuousOn B R)
    (hstrict : ∀ᶠ v in 𝓝 s, v ∈ R → (∀ θ, v θ ≤ s θ) → v ≠ s → B s < B v)
    (hlower : ∀ᶠ τ : ℝ in 𝓝[>] 0, s - τ • z ∈ R)
    (hproj : ∀ᶠ v in 𝓝 s, v ∈ R → (∀ θ, v θ ≤ s θ) →
      ∃ w ∈ L, (∀ θ, s θ - dist v s ≤ w θ) ∧ (∀ θ, w θ ≤ v θ) ∧ B w ≤ B v) :
    ∃ w ∈ L, (∀ θ, w θ < s θ) ∧ ∀ ψ : C(X, ℝ), (∀ θ, 0 ≤ ψ θ) →
      ∀ᶠ σ : ℝ in 𝓝[>] 0, w - σ • ψ ∈ R → B w ≤ B (w - σ • ψ) := by
  obtain ⟨ρ, hρ, hr⟩ := nhds_basis_closedBall.mem_iff.mp (hstrict.and hproj)
  let S := (R ∩ closedBall s ρ) ∩ {v : C(X, ℝ) | ∀ θ, v θ ≤ s θ}
  have hS : IsCompact S := (hcompact ρ hρ).inter_right (isClosed_heights_below s)
  have hc : ContinuousOn B S := hB.mono (fun _ hv => hv.1.1)
  obtain ⟨b, hb, hnear⟩ := isolate_strict_minimum hS hc isOpen_ball (mem_ball_self hρ)
    (fun v hv => (hr hv.1.2).1 hv.1.1 hv.2)
  have hτ : Tendsto (fun τ : ℝ => s - τ • z) (𝓝[>] 0) (𝓝 s) := by
    have ht : Continuous (fun τ : ℝ => s - τ • z) := by fun_prop
    simpa using (ht.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hcost := (hB _ hs).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hτ, hlower⟩)
  obtain ⟨τ, ht, hlow, hball, hcost'⟩ := ((show ∀ᶠ τ : ℝ in 𝓝[>] 0, 0 < τ from self_mem_nhdsWithin).and
    (hlower.and ((hτ.eventually (closedBall_mem_nhds _ hρ)).and
      (hcost.eventually (gt_mem_nhds hb))))).exists
  have ht' : (0 : ℝ) < τ := ht
  have hlt (θ : X) : (s - τ • z) θ < s θ := sub_lt_self _ (mul_pos ht' (hz θ))
  have hmem : s - τ • z ∈ S := ⟨⟨hlow, hball⟩, fun θ => (hlt θ).le⟩
  obtain ⟨v, hv, hmin⟩ := (hS.inter_right (isClosed_heights_below (s - τ • z))).exists_isMinOn
    ⟨_, hmem, fun _ => le_rfl⟩ (hc.mono inter_subset_left)
  have hv' : dist v s < ρ :=
    hnear v hv.1 ((hmin ⟨hmem, fun _ => le_rfl⟩).trans_lt hcost')
  obtain ⟨w, hw, hsw, hwv, hbw⟩ := (hr hv.1.1.2).2 hv.1.1.1 hv.1.2
  have hws (θ : X) : w θ < s θ := ((hwv θ).trans (hv.2 θ)).trans_lt (hlt θ)
  have hdist : dist w s ≤ dist v s := by
    refine (ContinuousMap.dist_le dist_nonneg).mpr fun θ => ?_
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (hws θ))]
    linarith [hsw θ]
  refine ⟨w, hw, hws, fun ψ hψ => ?_⟩
  have hw' : w ∈ ball s ρ := hdist.trans_lt hv'
  have hσ : Tendsto (fun σ : ℝ => w - σ • ψ) (𝓝[>] 0) (𝓝 w) := by
    have htσ : Continuous (fun σ : ℝ => w - σ • ψ) := by fun_prop
    simpa using (htσ.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  filter_upwards [self_mem_nhdsWithin, hσ.eventually (isOpen_ball.mem_nhds hw')] with σ hσ' hd
  intro hmem'
  have hle (θ : X) : (w - σ • ψ) θ ≤ w θ :=
    sub_le_self _ (mul_nonneg (le_of_lt hσ') (hψ θ))
  exact hbw.trans (hmin ⟨⟨⟨hmem', ball_subset_closedBall hd⟩, fun θ =>
    (hle θ).trans (hws θ).le⟩, fun θ => (hle θ).trans ((hwv θ).trans (hv.2 θ))⟩)

end KneserPoulsen
