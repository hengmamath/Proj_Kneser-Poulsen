module

public import KneserPoulsen.Hyperbolic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# §9. Local upper supports and the sign at an interior minimum

The support condition is stated along the geodesics of every boosted
orthonormal frame. A common smooth upper support yields these one-variable
supports by restriction. The weaker directional condition is sufficient.
-/

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped RealInnerProductSpace Topology

namespace KneserPoulsen.Hyperbolic

variable {n : ℕ}

/-- Along a single geodesic an upper support touches at time zero
and has the indicated second derivative there. -/
def Touches (f : ℝ → ℝ) (d : ℝ) : Prop :=
  ∃ g : ℝ → ℝ, g 0 = f 0 ∧ (∀ᶠ t in 𝓝 (0 : ℝ), f t ≤ g t) ∧ SecondAtZero g d

/-- A bound on the trace of the Hessian of local upper supports. -/
def UpperTrace (F : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (v : EuclideanSpace ℝ (Fin (n + 1))) (C : ℝ) : Prop :=
  ∀ e : OrthonormalBasis (Fin (n + 1)) ℝ (EuclideanSpace ℝ (Fin (n + 1))),
    ∃ d : Fin (n + 1) → ℝ, (∑ i, d i) ≤ C ∧
      ∀ i, Touches (fun t => F (geodesic v (e i) t)) (d i)

theorem Touches.div_const {f : ℝ → ℝ} {d c : ℝ} (h : Touches f d) (hc : 0 ≤ c) :
    Touches (fun t => f t / c) (d / c) := by
  obtain ⟨g, he, hb, hd⟩ := h
  exact ⟨fun t => g t / c, by simp only [he],
    hb.mono fun _ h => div_le_div_of_nonneg_right h hc, hd.div_const c⟩

theorem Touches.sum {ι : Type} [Fintype ι] {f : ι → ℝ → ℝ} {d : ι → ℝ}
    (h : ∀ i, Touches (f i) (d i)) :
    Touches (fun t => ∑ i, f i t) (∑ i, d i) := by
  unfold Touches at h
  choose g he hb hd using h
  refine ⟨fun t => ∑ i, g i t, Finset.sum_congr rfl fun i _ => he i, ?_, SecondAtZero.sum hd⟩
  have ha : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, f i t ≤ g i t := eventually_all.mpr hb
  exact ha.mono fun _ h => Finset.sum_le_sum fun i _ => h i

variable {F : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
  {v : EuclideanSpace ℝ (Fin (n + 1))} {C : ℝ}

theorem upperTrace_of_ceiling (h : ∀ x, F x ≤ F v) (hC : 0 ≤ C) : UpperTrace F v C := by
  intro e
  refine ⟨fun _ => 0, by simpa, ?_⟩
  intro i
  exact ⟨fun _ => F v, by simp only [geodesic_zero], Eventually.of_forall fun _ => h _,
    SecondAtZero.const _⟩

theorem UpperTrace.rotate (R : SpatialIsometry n) (h : UpperTrace F (R v) C) :
    UpperTrace (fun x => F (R x)) v C := by
  intro e
  obtain ⟨d, hd, ht⟩ := h (e.map R)
  refine ⟨d, hd, fun i => ?_⟩
  simpa only [map_geodesic, OrthonormalBasis.map_apply] using ht i

theorem upperTrace_average {ι : Type} [Fintype ι] [Nonempty ι]
    (R : ι → SpatialIsometry n) (h : ∀ i, UpperTrace F (R i v) C) :
    UpperTrace (fun x => (∑ i, F (R i x)) / (Fintype.card ι : ℝ)) v C := by
  intro e
  choose d hd ht using fun i => (h i).rotate (R i) e
  refine ⟨fun j => (∑ i, d i j) / (Fintype.card ι : ℝ), ?_, ?_⟩
  · rw [← Finset.sum_div, Finset.sum_comm, div_le_iff₀ (by positivity)]
    calc
      _ ≤ ∑ _i : ι, C := Finset.sum_le_sum fun i _ => hd i
      _ = _ := by simp [mul_comm]
  · intro j
    exact (Touches.sum (f := fun i t => F (R i (geodesic v (e j) t)))
      (d := fun i => d i j) (fun i => ht i j)).div_const (Nat.cast_nonneg _)

theorem lower_bound_at_minimum {c : ℝ} (h : UpperTrace F v C)
    (hm : IsLocalMin (fun x => F x - c * κ x) v) :
    ((n : ℝ) + 1) * (c * κ v) ≤ C := by
  let e := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  obtain ⟨d, hd, ht⟩ := h e
  have hb (i : Fin (n + 1)) : c * κ v ≤ d i := by
    obtain ⟨g, he, hg, hg'⟩ := ht i
    simp only [geodesic_zero] at he
    have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), F v - c * κ v ≤
        F (geodesic v (e i) t) - c * κ (geodesic v (e i) t) := by
      have htend : Tendsto (geodesic v (e i)) (𝓝 0) (𝓝 v) := by
        simpa only [geodesic_zero] using (continuous_geodesic v (e i)).tendsto 0
      exact htend.eventually hm
    have hsecond := hg'.sub ((SecondAtZero.hyperbolic (κ v) ⟪v, e i⟫).const_mul c)
    apply sub_nonneg.mp
    apply hsecond.nonneg
    filter_upwards [hg, hnear, geodesic_time v (e.norm_eq_one i)] with t h₁ h₂ h₃
    rw [he, Real.sinh_zero, Real.cosh_zero, mul_one, mul_zero, add_zero, ← h₃]
    exact h₂.trans (sub_le_sub h₁ le_rfl)
  refine le_trans ?_ hd
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one] using
    (Finset.sum_le_sum (s := Finset.univ) (f := fun _ => c * κ v) fun i _ => hb i)

end KneserPoulsen.Hyperbolic
