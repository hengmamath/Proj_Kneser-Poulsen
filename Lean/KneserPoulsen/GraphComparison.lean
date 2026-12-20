module

public import KneserPoulsen.OffContact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# §6.2. Obstacle comparison from the graph measures

The graph measure is the nonnegative shifted measure with the chart
cutoffs included. Its mass on a fixed measurable set is continuous. This
is stronger than weak convergence against continuous tests on the base.
Uniformity over every connecting segment is proved below.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology NNReal

namespace KneserPoulsen

variable {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
  {k v : C(X, ℝ)} {Y : Type} [MeasurableSpace Y]

/-- The action pairs a height increment with the unshifted signed
variation measure. The inequality against the positive graph measure
encodes the second sign on the graph. -/
structure GraphVariation (P : RelaxedPath k v) (B : C(X, ℝ) → ℝ)
    (Y : Type) [MeasurableSpace Y] extends ContactMap P Y where
  graph : ℝ × C(X, ℝ) → Measure Y
  finite : ∀ p ∈ P.domain, IsFiniteMeasure (graph p)
  density : GraphDensity toContactMap graph
  local_data : density.PointData
  action : C(X, ℝ) → C(X, ℝ) → ℝ
  dominates : ∀ p ∈ P.domain, ∀ ψ : C(X, ℝ), (∀ x, 0 ≤ ψ x) →
    action p.2 ψ ≤ ∫ y, ψ (point p.2 y) ∂graph p
  continuous : ContinuousOn B (P.A P.b ∩ Icc k v)
  line : ∀ t ∈ Icc P.a P.b, ∀ u ∈ Icc P.a P.b, t < u →
    let f := fun r => action (P.blend t u r) (P.h u - P.h t)
    ContinuousOn f (Icc 0 1) ∧ B (P.h u) - B (P.h t) = -(∫ r in Icc (0 : ℝ) 1, f r)

namespace GraphVariation

variable {P : RelaxedPath k v} {B : C(X, ℝ) → ℝ} (Q : GraphVariation P B Y)
  {t u r : ℝ}

variable [BorelSpace X]

theorem off_contact (t : ℝ) (ht : t ∈ Icc P.a P.b) :
    Q.graph (t, P.h t) (Q.free t) = 0 :=
  Q.density.off_contact Q.local_data ht (Q.finite _ (P.mem_domain ht))

theorem contact_ae (ht : t ∈ Icc P.a P.b) :
    ∀ᵐ y ∂Q.graph (t, P.h t), P.h t (Q.point (P.h t) y) = v (Q.point (P.h t) y) :=
  ae_iff.mpr (Q.off_contact _ ht)

theorem increment_le (ht : t ∈ Icc P.a P.b) (hu : u ∈ Icc P.a P.b) (htu : t ≤ u)
    (hr : r ∈ Icc (0 : ℝ) 1) :
    Q.action (P.blend t u r) (P.h u - P.h t) ≤
      (Q.graph (u, P.blend t u r)).real (Q.free t) * P.speed * (u - t) := by
  have he := P.blend_mem ht hu htu hr
  have := Q.finite _ he
  have hpos (x : X) : 0 ≤ (P.h u - P.h t) x := sub_nonneg.mpr (P.path_mono ht hu htu x)
  apply (Q.dominates _ he _ hpos).trans
  rw [mul_assoc, ← smul_eq_mul, ← integral_indicator_const _ (Q.measurable_free ht)]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => hpos _)
    ((integrable_const _).indicator (Q.measurable_free ht)) (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ Q.free t
  · rw [indicator_of_mem hy]
    exact P.time_bound ht hu htu _
  · rw [indicator_of_notMem hy]
    exact (Q.zero_increment ht hu htu hr hy).le

theorem uniform_increment (ht : t ∈ Ico P.a P.b) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ u in 𝓝[>] t, ∀ r ∈ Icc (0 : ℝ) 1,
      Q.action (P.blend t u r) (P.h u - P.h t) ≤ ε * (u - t) := by
  have ht' : t ∈ Icc P.a P.b := Ico_subset_Icc_self ht
  have hc := (Q.density.setwise _ (Q.measurable_free ht') _ (P.mem_domain ht')).mul_const (P.speed : ℝ)
  have hl : (Q.graph (t, P.h t)).real (Q.free t) * P.speed < ε := by
    rw [Measure.real_def, Q.off_contact t ht', ENNReal.toReal_zero, zero_mul]
    exact hε
  filter_upwards [P.uniform_on_blend ht hc hl, Ioc_mem_nhdsGT ht.2] with u hu hu'
  intro r hr
  exact (Q.increment_le ht' ⟨ht.1.trans hu'.1.le, hu'.2⟩ hu'.1.le hr).trans
    (mul_le_mul_of_nonneg_right (hu r hr).le (sub_nonneg.mpr hu'.1.le))

include Q in
theorem cost_le : B (P.h P.a) ≤ B (P.h P.b) := by
  have hc : ContinuousOn (fun t => B (P.h t)) (Icc P.a P.b) :=
    Q.continuous.comp P.lipschitz.continuousOn fun t ht =>
      ⟨P.monotone ht.2 (P.greatest ht).1.1, P.lower ht, P.upper ht⟩
  apply compare_of_right_increments P.range hc
  intro t ht ε hε
  obtain ⟨u, hu, h⟩ := ((show ∀ᶠ u in 𝓝[>] t, u ∈ Ioc t P.b from Ioc_mem_nhdsGT ht.2).and
    (Q.uniform_increment ht (half_pos hε))).exists
  obtain ⟨hcont, he⟩ := Q.line _ (Ico_subset_Icc_self ht) _
    ⟨ht.1.trans hu.1.le, hu.2⟩ hu.1
  refine ⟨u, hu, ?_⟩
  have hlt := mul_lt_mul_of_pos_right (half_lt_self hε) (sub_pos.mpr hu.1)
  linarith [integral_unit_le hcont h]

include Q in
theorem projection (hv : v ∈ P.A P.b) :
    ∃ w ∈ P.A P.a, k ≤ w ∧ w ≤ v ∧ B w ≤ B v := by
  have ht := left_mem_Icc.mpr P.range
  exact ⟨_, (P.greatest ht).1.1, P.lower ht, P.upper ht,
    Q.cost_le.trans_eq (congrArg B (P.endpoint hv))⟩

end GraphVariation
end KneserPoulsen
