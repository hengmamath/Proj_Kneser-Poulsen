module

public import KneserPoulsen.WeakWeights
public import KneserPoulsen.ContactMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# §6.2. Restoring the chart cutoffs

Use a fixed bounded graph domain in each chart and their finite disjoint
union as Y. The cutoff at y is evaluated at the current minimizing point.
The convergence hypothesis only refers to fixed integrable tests.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology

namespace KneserPoulsen

variable {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
  {k v : C(X, ℝ)} {Y : Type} [MeasurableSpace Y] {P : RelaxedPath k v}

theorem MinimumMap.continuous_point (Q : MinimumMap P Y) (y : Y) :
    ContinuousOn (fun p => Q.point p.2 y) P.domain := by
  intro p hp
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hc := Q.positive
  refine ⟨Q.c * ε ^ 2, by positivity, fun q hq hd => ?_⟩
  have hl := (Q.dist_sq_le hq hp y).trans_lt
    ((show dist q.2 p.2 ≤ dist q p by rw [Prod.dist_eq]; exact le_max_right _ _).trans_lt hd)
  exact lt_of_not_ge fun he => hl.not_ge
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le he 2) hc.le)

def MinimumMap.toContactMap (Q : MinimumMap P Y) : ContactMap P Y where
  point := Q.point
  measurable := fun p _ => Q.measurable p.2
  continuous_point := Q.continuous_point
  fixed_at_contact := fun hp hq hle _ he => Q.fixed_at_contact hp hq hle he

/-- A local density representation for the positive shifted measures.
The essential bound is common to the family. Its null set may vary. -/
structure GraphDensity (Q : ContactMap P Y) (graph : ℝ × C(X, ℝ) → Measure Y) where
  m : Measure Y
  finite : IsFiniteMeasure m
  cutoff : Y → X → ℝ
  continuous : ∀ y, Continuous (cutoff y)
  small : ∀ y x, ‖cutoff y x‖ ≤ 1
  measurable : ∀ p ∈ P.domain, AEStronglyMeasurable (fun y => cutoff y (Q.point p.2 y)) m
  density : ℝ × C(X, ℝ) → Y → ℝ
  bound : ℝ
  measurable_density : ∀ p ∈ P.domain, AEStronglyMeasurable (density p) m
  bounded : ∀ p ∈ P.domain, ∀ᵐ y ∂m, ‖density p y‖ ≤ bound
  weak : ∀ ψ : Y → ℝ, Integrable ψ m → ContinuousOn (fun p => ∫ y, ψ y * density p y ∂m) P.domain
  represents : ∀ p ∈ P.domain, ∀ U : Set Y, MeasurableSet U →
    (graph p).real U =
      ∫ y, U.indicator (fun z => cutoff z (Q.point p.2 z)) y * density p y ∂m

namespace GraphDensity

variable {Q : ContactMap P Y} {graph : ℝ × C(X, ℝ) → Measure Y}

theorem setwise (G : GraphDensity Q graph) (U : Set Y) (hU : MeasurableSet U) :
    ContinuousOn (fun p => (graph p).real U) P.domain := by
  have := G.finite
  let w := fun p : ℝ × C(X, ℝ) => U.indicator (fun z => G.cutoff z (Q.point p.2 z))
  have hw (p) (hp : p ∈ P.domain) : AEStronglyMeasurable (w p) G.m :=
    (G.measurable p hp).indicator hU
  have hb (p) (_ : p ∈ P.domain) : ∀ᵐ y ∂G.m, ‖w p y‖ ≤ 1 := by
    refine Eventually.of_forall fun y => ?_
    by_cases hy : y ∈ U
    · rw [show w p y = _ from indicator_of_mem hy _]
      exact G.small _ _
    · simp [w, hy]
  have hc : ∀ᵐ y ∂G.m, ContinuousOn (fun p => w p y) P.domain := by
    refine Eventually.of_forall fun y => ?_
    by_cases hy : y ∈ U
    · simp only [w, indicator_of_mem hy]
      exact (G.continuous y).comp_continuousOn (Q.continuous_point y)
    · simp only [w, indicator_of_notMem hy]
      exact continuousOn_const
  exact (continuousOn_weighted_integral G.measurable_density G.bounded G.weak hw hb hc).congr
    (fun p hp => G.represents p hp _ hU)

end GraphDensity
end KneserPoulsen
