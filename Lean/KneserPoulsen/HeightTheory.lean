module

public import KneserPoulsen.CriticalVariation
public import KneserPoulsen.SoftComparison
import Mathlib.Tactic.Linarith

/-!
# §8.4 to §9.1. Constructing the strictly lower competitor

Only a sequence of positive density bounds is needed for a single fixed
geometry. Its index is independent of the outer index of the lift.
-/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology

namespace KneserPoulsen

/-- Analytic inputs before using the boundary threshold. The approximation
property follows from uniform approximation by a height with a strictly
positive minimum density. The shift projection is needed only on the boundary. -/
structure HeightTheory (n : ℕ) extends ThresholdData n where
  dimension : 0 < n
  convex : Convex ℝ A
  bounded_compact : ∀ r : ℝ, 0 < r → IsCompact (A ∩ Metric.closedBall 0 r)
  variation : ∀ k, ∀ s ∈ boundaryHeights (C k),
    IsMinOn (toThresholdData.Bε k) (boundaryHeights (C k)) s → toThresholdData.Variation k s
  approximate : ∀ s ∈ A, ∀ r : ℝ, 0 < r →
    ∃ t : C(Sphere n, ℝ), dist t s < r ∧ ∀ᶠ k in atTop, t ∈ C k
  shift_input : ∀ s ∈ A, ∀ᶠ k in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
    s + t • z ∈ frontier (obstacles (C k)) →
    BoundaryInput (C k) (toThresholdData.Bε k) z (s + t • z)

variable {n : ℕ}

namespace HeightTheory

variable (P : HeightTheory n)

theorem critical (k : ℕ) (s : C(Sphere n, ℝ)) (hs : s ∈ boundaryHeights (P.C k))
    (hm : IsMinOn (P.Bε k) (boundaryHeights (P.C k)) s) :
    P.Critical k s :=
  P.critical_of_variation hs hm (P.variation k s hs hm)

theorem shifted_interior {s : C(Sphere n, ℝ)} (hs : s ∈ P.A) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k in atTop, s + δ • P.z ∈ interior (obstacles (P.C k)) := by
  have := sphere_inhabited n
  obtain ⟨θ, _, hθ⟩ := isCompact_univ.exists_isMinOn univ_nonempty P.z.continuous.continuousOn
  obtain ⟨t, ht, hmem⟩ := P.approximate s hs _ (mul_pos hδ (P.positive θ))
  filter_upwards [hmem] with k hk
  refine interior_obstacles_iff.mpr ⟨t, hk, ?_⟩
  intro ω
  have hclose := (ContinuousMap.dist_apply_le_dist (f := t) (g := s) ω).trans_lt ht
  rw [Real.dist_eq] at hclose
  change t ω < s ω + δ * P.z ω
  linarith [(abs_lt.mp hclose).2, mul_le_mul_of_nonneg_left (hθ (mem_univ ω)) hδ.le]

/-- Strict lowering inside the zero-density admissible class. The final
approximation step can then be used to obtain a smooth strict height. -/
theorem below {s : C(Sphere n, ℝ)} (hs : s ∈ P.A) (hb : P.B s < 1) :
    ∃ t ∈ P.A, ∀ θ, t θ < s θ := by
  have hr : Tendsto (fun t : ℝ => s + t • P.z) (𝓝[≥] 0) (𝓝[P.A] s) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun t : ℝ => s + t • P.z) := by fun_prop
      simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ici 0))
    · exact Eventually.mono self_mem_nhdsWithin (fun t ht => P.shifts.shift _ hs t ht)
  have hlim := shifted_cost_limit P.density_zero P.J.continuous
    (s := s) (z := P.z) (B := P.B) ((P.continuous _ hs).tendsto.comp hr)
  refine below_of_threshold (Bε := P.Bε) (z := P.z) P.compact P.subset hb
    (fun δ hδ => P.shifted_interior hs hδ) hlim ?_ (P.threshold P.dimension P.critical)
  filter_upwards [tendsto_fst.eventually (P.shift_input s hs),
    tendsto_snd.eventually (Icc_mem_nhdsGE zero_lt_one)] with p hk ht
  intro hv
  exact (hk _ ht hv).project (P.compact _) ((P.continuous.mono (P.subset _)).add
    (continuous_const.mul P.J.continuous).continuousOn) hv

/-- This record supplies the height hypotheses used at moving obstacles.
Its strict-lowering field is the just-proved theorem. -/
def toHeights : AdmissibleHeights n where
  admissible := P.A
  B := P.B
  convex := P.convex
  compact := P.upper_bound.compact_below P.bounded_compact
  continuous := P.continuous
  below := fun _ => P.below
  single_cap := P.single_cap

theorem uniform_gap {s w : C(Sphere n, ℝ)} (h : ∀ θ, w θ < s θ) :
    ∃ r : ℝ, 0 < r ∧ ∀ θ, w θ + r ≤ s θ := by
  have := sphere_inhabited n
  obtain ⟨θ, _, hθ⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (s - w).continuous.continuousOn
  refine ⟨s θ - w θ, sub_pos.mpr (h θ), fun x => ?_⟩
  have hx : s θ - w θ ≤ s x - w x := hθ (mem_univ x)
  linarith

/-- A strictly lower height can be chosen with a positive density bound. -/
theorem positive_below {s : C(Sphere n, ℝ)} (hs : s ∈ P.A) (hb : P.B s < 1) :
    ∃ i, ∃ k ∈ P.C i, ∀ θ, k θ < s θ := by
  obtain ⟨w, hw, hws⟩ := P.below hs hb
  obtain ⟨r, hr, hgap⟩ := uniform_gap hws
  obtain ⟨k, hkw, hc⟩ := P.approximate w hw r hr
  obtain ⟨i, hi⟩ := hc.exists
  refine ⟨i, k, hi, fun θ => ?_⟩
  have h := (ContinuousMap.dist_apply_le_dist (f := k) (g := w) θ).trans_lt hkw
  rw [Real.dist_eq] at h
  linarith [hgap θ, (abs_lt.mp h).2]

open Hyperbolic

/-- Local graph data for the trial obstacles and the variation identities.
The strict lower competitor, contact and value attainment are consequences. -/
def ObserverInputs (a : C(Sphere n, ℝ))
    (Q : C(Sphere n, EuclideanSpace ℝ (Fin (n + 1)))) (α β δ : ℝ) : Prop :=
  let X := obstacleHeight a Q
  ∀ v, ∀ s ∈ P.toHeights.feasible (X v), P.B s < 1 →
    (∀ i, ∀ k ∈ P.C i, (∀ θ, k θ < s θ) →
      ∀ᶠ z in 𝓝 (v, (1 : ℝ)), ∀ r ∈ Ioo (0:ℝ) 1,
        (1-r) • k + r • P.z ≤ trialHeight X v s z.1 z.2 →
          ProjectionData P.A P.B ((1-r) • k + r • P.z) (trialHeight X v s z.1 z.2)) ∧
    ObserverVariations P.toHeights a Q α β δ v s

theorem trial_conditions {a : C(Sphere n, ℝ)}
    {Q : C(Sphere n, EuclideanSpace ℝ (Fin (n + 1)))} {α β δ : ℝ}
    (h : P.ObserverInputs a Q α β δ) : TrialConditions P.toHeights a Q α β δ := by
  let X := obstacleHeight a Q
  have hc : Continuous X :=
    ContinuousMap.continuous_of_continuous_uncurry X (continuous_obstacle a.continuous Q.continuous)
  intro v hv
  obtain ⟨s, hs, he⟩ := P.toHeights.value_attained (X v).continuous hv
  have hb : P.B s < 1 := he.trans_lt hv
  obtain ⟨hproj, hvar⟩ := h _ s hs hb
  refine ⟨s, hs, he, ?_, hvar⟩
  obtain ⟨i, k, hk, hks⟩ := P.positive_below hs.1 hb
  obtain ⟨r, hr, hgap⟩ := uniform_gap hks
  have ht : Tendsto (fun z => trialHeight X v s z.1 z.2) (𝓝 (v, (1 : ℝ))) (𝓝 s) := by
    have ht' : Continuous (fun z : EuclideanSpace ℝ (Fin (n + 1)) × ℝ =>
        trialHeight X v s z.1 z.2) := by unfold trialHeight; fun_prop
    simpa only [trialHeight_self] using ht'.tendsto (v, (1 : ℝ))
  obtain ⟨b,hb',hm⟩ := mix_below_raised (le_refl k) P.z (half_pos hr)
  filter_upwards [ht.eventually (Metric.ball_mem_nhds _ (half_pos hr)), hproj i k hk hks] with z hz hz'
  have hle : (1-b) • k + b • P.z ≤ trialHeight X v s z.1 z.2 := by
    apply hm.trans
    intro θ
    change k θ + r/2 * 1 ≤ trialHeight X v s z.1 z.2 θ
    have hd := (ContinuousMap.dist_apply_le_dist
      (f := trialHeight X v s z.1 z.2) (g := s) θ).trans_lt hz
    rw [Real.dist_eq] at hd
    linarith [(abs_lt.mp hd).1, hgap θ]
  obtain ⟨w, hw, _, hw', hwB⟩ := (hz' b hb' hle).project
  exact ⟨w, hw, hw', hwB⟩

end HeightTheory

/-- The remaining inputs with §8.4 explicitly discharged. Each lifted
geometry has its own height theory and its own positive-density sequence. -/
def AnalyticInputs (n : ℕ) : Prop :=
  ∀ (f : Sphere n → Sphere n), SmoothOnSphere f → ∀ hf : LipschitzWith 1 f,
  ∀ (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (hu : RegularSupport u), SupportGap n u →
  ∃ old new : ℕ → Sphere n → ℝ, Lift.LocalCost (fun θ => u θ.val) old new ∧
    ∃ α β : ℝ, α < β ∧ β < 1 ∧ ∀ᶠ k in atTop, ∃ P : HeightTheory n,
      Lift.height hu k ∈ P.A ∧ P.B (Lift.height hu k) = Lift.cost new k ∧
      P.ObserverInputs (Lift.height hu k)
        (Lift.center hf.continuous (Lift.height hu k)) α β (Lift.δ k)

theorem variationalInputs_of_analyticInputs (h : AnalyticInputs n) : VariationalInputs n := by
  intro f hf hl u hu hg
  obtain ⟨old, new, hcost, α, β, hα, hβ, hdata⟩ := h f hf hl u hu hg
  refine ⟨old, new, hcost, α, β, hα, hβ, ?_⟩
  filter_upwards [hdata] with k hk
  obtain ⟨P, ha, hB, ht⟩ := hk
  exact ⟨P.toHeights, ha, hB, P.trial_conditions ht⟩

theorem both_of_analyticInputs (h : ∀ n : ℕ, 2 ≤ n → AnalyticInputs n) :
    TheoremA ∧ TheoremB :=
  both_of_variationalInputs fun n hn => variationalInputs_of_analyticInputs (h n hn)

end KneserPoulsen
