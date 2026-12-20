module

public import KneserPoulsen.ObstacleValue
public import KneserPoulsen.LaplaceBound
import Mathlib.Tactic.Linarith

/-!
# §9.1–2. Moving the obstacle and keeping its gap

An admissible projection below a trial height gives two inequalities.
Varying the gap parameter alone yields a local minimum on both sides of
zero. Along a moving observer use the ratio of time coordinates to obtain
a local upper support. No admissibility of the trial height itself is used.
-/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace

namespace KneserPoulsen.Hyperbolic

variable {n : ℕ}

/-- The continuous height cut out by the caps as seen by the observer. -/
def obstacleHeight (a : C(Sphere n, ℝ)) (Q : C(Sphere n, EuclideanSpace ℝ (Fin (n + 1))))
    (v : EuclideanSpace ℝ (Fin (n + 1))) : C(Sphere n, ℝ) :=
  ⟨obstacle a Q v, ((continuous_const (y := κ v)).mul a.continuous).sub
    ((continuous_const (y := v)).inner Q.continuous)⟩

def trialHeight (X : EuclideanSpace ℝ (Fin (n + 1)) → C(Sphere n, ℝ))
    (v : EuclideanSpace ℝ (Fin (n + 1))) (s : C(Sphere n, ℝ))
    (x : EuclideanSpace ℝ (Fin (n + 1))) (c : ℝ) : C(Sphere n, ℝ) :=
  X x - c • (X v - s)

/-- The conclusion of projection needed for a given trial height. -/
def Projectable (P : AdmissibleHeights n) (t : C(Sphere n, ℝ)) : Prop :=
  ∃ k ∈ P.admissible, (∀ θ, k θ ≤ t θ) ∧ P.B k ≤ P.B t

variable {P : AdmissibleHeights n}
  {X : EuclideanSpace ℝ (Fin (n + 1)) → C(Sphere n, ℝ)}
  {v : EuclideanSpace ℝ (Fin (n + 1))} {s : C(Sphere n, ℝ)}

theorem trialHeight_self : trialHeight X v s v 1 = s := by
  rw [trialHeight, one_smul, sub_sub_cancel]

theorem trialHeight_vertical (t : ℝ) :
    trialHeight X v s v (1 + t) = s - t • (X v - s) := by
  rw [trialHeight, add_smul, one_smul, ← sub_sub, sub_sub_cancel]

theorem value_le_trial (hs : s ∈ P.feasible (X v))
    (hproj : ∀ᶠ z in 𝓝 (v, (1 : ℝ)), Projectable P (trialHeight X v s z.1 z.2)) :
    ∀ᶠ z in 𝓝 (v, (1 : ℝ)), P.value (X z.1) ≤ P.B (trialHeight X v s z.1 z.2) := by
  have hc : ∀ᶠ z in 𝓝 (v, (1 : ℝ)), 0 ≤ z.2 :=
    continuous_snd.continuousAt.eventually (le_mem_nhds zero_lt_one)
  filter_upwards [hproj, hc] with z hz hz'
  obtain ⟨k, hk, hkt, hcost⟩ := hz
  refine (P.value_le (X z.1).continuous (s := k) ⟨hk, ?_⟩).trans hcost
  intro θ
  refine (hkt θ).trans ?_
  change X z.1 θ - z.2 * (X v θ - s θ) ≤ X z.1 θ
  exact sub_le_self _ (mul_nonneg hz' (sub_nonneg.mpr (hs.2 θ)))

theorem vertical_minimum (hs : s ∈ P.feasible (X v)) (he : P.B s = P.value (X v))
    (hproj : ∀ᶠ z in 𝓝 (v, (1 : ℝ)), Projectable P (trialHeight X v s z.1 z.2)) :
    IsLocalMin (fun t : ℝ => P.B (s - t • (X v - s))) 0 := by
  have ht : Tendsto (fun t : ℝ => (v, 1 + t)) (𝓝 0) (𝓝 (v, (1 : ℝ))) := by
    simpa only [add_zero] using
      (show Continuous (fun t : ℝ => (v, 1 + t)) by fun_prop).tendsto 0
  filter_upwards [ht.eventually (value_le_trial hs hproj)] with t ht'
  change P.B (s - (0 : ℝ) • (X v - s)) ≤ P.B (s - t • (X v - s))
  rw [zero_smul, sub_zero, he, ← trialHeight_vertical]
  exact ht'

theorem trial_touches (hs : s ∈ P.feasible (X v)) (he : P.B s = P.value (X v))
    (hproj : ∀ᶠ z in 𝓝 (v, (1 : ℝ)), Projectable P (trialHeight X v s z.1 z.2))
    (e : EuclideanSpace ℝ (Fin (n + 1))) {d : ℝ}
    (hd : SecondAtZero (fun t => P.B (trialHeight X v s (geodesic v e t)
      (κ (geodesic v e t) / κ v))) d) :
    Touches (fun t => P.value (X (geodesic v e t))) d := by
  have ht : Tendsto (fun t => (geodesic v e t, κ (geodesic v e t) / κ v)) (𝓝 0)
      (𝓝 (v, (1 : ℝ))) := by
    have hg := continuous_geodesic v e
    have h := (hg.prodMk ((continuous_κ.comp hg).div_const (κ v))).tendsto 0
    rw [Function.comp_apply, geodesic_zero, div_self (κ_pos v).ne'] at h
    exact h
  refine ⟨_, ?_, ht.eventually (value_le_trial hs hproj), hd⟩
  simp only [geodesic_zero, div_self (κ_pos v).ne', trialHeight_self, he]

/-- The two curves in the Hessian identity use a single height and obstacle. -/
def ObserverVariations (P : AdmissibleHeights n) (a : C(Sphere n, ℝ))
    (Q : C(Sphere n, EuclideanSpace ℝ (Fin (n + 1)))) (α β δ : ℝ)
    (v : EuclideanSpace ℝ (Fin (n + 1))) (s : C(Sphere n, ℝ)) : Prop :=
  let X := obstacleHeight a Q
    ∀ e : OrthonormalBasis (Fin (n + 1)) ℝ (EuclideanSpace ℝ (Fin (n + 1))),
      ∃ d : Fin (n + 1) → ℝ,
        (∀ i, SecondAtZero (fun t => P.B (trialHeight X v s (geodesic v (e i) t)
          (κ (geodesic v (e i) t) / κ v))) (d i)) ∧
        ∃ T : Trial v a Q α β δ (P.B s) (∑ i, d i),
          T.s = s ∧ T.trial = (fun t => P.B (s - t • (X v - s)))

def TrialConditions (P : AdmissibleHeights n) (a : C(Sphere n, ℝ))
    (Q : C(Sphere n, EuclideanSpace ℝ (Fin (n + 1)))) (α β δ : ℝ) : Prop :=
  let X := obstacleHeight a Q
  ∀ v, P.value (X v) < 1 → ∃ s ∈ P.feasible (X v), P.B s = P.value (X v) ∧
    (∀ᶠ z in 𝓝 (v, (1 : ℝ)), Projectable P (trialHeight X v s z.1 z.2)) ∧
    ObserverVariations P a Q α β δ v s

theorem upperTrace_of_trial {a : C(Sphere n, ℝ)}
    {Q : C(Sphere n, EuclideanSpace ℝ (Fin (n + 1)))} {α β δ ρ : ℝ}
    (ht : TrialConditions P a Q α β δ) (hv : ‖v‖ ≤ Real.sinh ρ)
    (hq : ∀ θ, ‖Q θ‖ ^ 2 = 1 + a θ ^ 2) (hα : α < 1) (hδ : 0 ≤ δ)
    (hallow : δ ≤ (β - α) / (Real.exp ρ * Real.cosh ρ)) :
    UpperTrace (fun x => P.value (obstacleHeight a Q x)) v (laplaceConstant n α ρ * δ) := by
  rcases (P.value_le_one (obstacleHeight a Q v).continuous).lt_or_eq with h | h
  · obtain ⟨s, hs, he, hproj, hvar⟩ := ht v h
    intro e
    obtain ⟨d, hd, T, _, htrial⟩ := hvar e
    have hm : IsLocalMin T.trial 0 := by
      rw [htrial]
      exact vertical_minimum hs he hproj
    exact ⟨d, T.trace_le hm hv hq (he.trans_le h.le) hα hδ hallow,
      fun i => trial_touches hs he hproj _ (hd i)⟩
  · apply upperTrace_of_ceiling _ (mul_nonneg (laplaceConstant_pos n hα ρ).le hδ)
    intro x
    exact (P.value_le_one (obstacleHeight a Q x).continuous).trans_eq h.symm

end KneserPoulsen.Hyperbolic
