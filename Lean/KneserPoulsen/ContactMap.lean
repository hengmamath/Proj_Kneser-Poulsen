module

public import KneserPoulsen.ObstacleSegments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# §§5–6. Stability of minimizers in the graph coordinate

The objective is divided by the positive coefficient of the height. A
uniform quadratic lower bound in the chart then gives one in the base
metric with a possibly different positive constant. The base term can
depend on the graph parameter. It cancels when comparing two minimizers.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Metric

namespace KneserPoulsen

variable {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
  {k v : C(X, ℝ)} {Y : Type} [MeasurableSpace Y]

/-- The index y can include a chart label. The admissible region of
minimization stays fixed as the height varies. -/
structure MinimumMap (P : RelaxedPath k v) (Y : Type) [MeasurableSpace Y] where
  point : C(X, ℝ) → Y → X
  measurable : ∀ w, Measurable (point w)
  region : Y → Set X
  base : Y → X → ℝ
  c : ℝ
  positive : 0 < c
  mem : ∀ w, ∀ y, point w y ∈ region y
  minimum : ∀ p ∈ P.domain, ∀ y, ∀ x ∈ region y,
    let q := point p.2 y
    base y q + p.2 q + c * dist q x ^ 2 ≤ base y x + p.2 x

namespace MinimumMap

variable {P : RelaxedPath k v} (Q : MinimumMap P Y)

theorem two_minima {p q} (hp : p ∈ P.domain) (hq : q ∈ P.domain) (y : Y) :
    2 * Q.c * dist (Q.point p.2 y) (Q.point q.2 y) ^ 2 ≤
      (q.2 (Q.point p.2 y) - p.2 (Q.point p.2 y)) -
        (q.2 (Q.point q.2 y) - p.2 (Q.point q.2 y)) := by
  have h₁ := Q.minimum p hp y _ (Q.mem q.2 y)
  have h₂ := Q.minimum q hq y _ (Q.mem p.2 y)
  dsimp only at h₁ h₂
  rw [dist_comm] at h₂
  linarith

theorem dist_sq_le {p q} (hp : p ∈ P.domain) (hq : q ∈ P.domain) (y : Y) :
    Q.c * dist (Q.point p.2 y) (Q.point q.2 y) ^ 2 ≤ dist p.2 q.2 := by
  have h (x) := ContinuousMap.dist_apply_le_dist (f := q.2) (g := p.2) x
  have hu (x) : |q.2 x - p.2 x| ≤ dist p.2 q.2 := by
    rw [← Real.dist_eq, dist_comm p.2]
    exact h x
  linarith [Q.two_minima hp hq y, (abs_le.mp (hu (Q.point p.2 y))).2,
    (abs_le.mp (hu (Q.point q.2 y))).1]

theorem fixed_at_contact {p q} (hp : p ∈ P.domain) (hq : q ∈ P.domain) (hle : p.2 ≤ q.2)
    {y : Y} (he : p.2 (Q.point p.2 y) = v (Q.point p.2 y)) :
    Q.point q.2 y = Q.point p.2 y := by
  have h₁ : q.2 (Q.point p.2 y) ≤ v (Q.point p.2 y) := hq.2.2.2 _
  have h₂ : p.2 (Q.point q.2 y) ≤ q.2 (Q.point q.2 y) := hle _
  by_contra h
  have hpos := mul_pos (mul_pos (show (0 : ℝ) < 2 by norm_num) Q.positive)
    (pow_pos (dist_pos.mpr (Ne.symm h)) 2)
  linarith [Q.two_minima hp hq y]

end MinimumMap

/-- Only continuity and the fixing of a point at contact enter the comparison.
This accommodates both a fixed minimization chart and a homogeneous lift
whose minimizing radius also depends on the height. -/
structure ContactMap (P : RelaxedPath k v) (Y : Type) [MeasurableSpace Y] where
  point : C(X, ℝ) → Y → X
  measurable : ∀ p ∈ P.domain, Measurable (point p.2)
  continuous_point : ∀ y, ContinuousOn (fun p => point p.2 y) P.domain
  fixed_at_contact : ∀ {p q}, p ∈ P.domain → q ∈ P.domain → p.2 ≤ q.2 →
    ∀ {y : Y}, p.2 (point p.2 y) = v (point p.2 y) → point q.2 y = point p.2 y

namespace ContactMap

variable {P : RelaxedPath k v} (Q : ContactMap P Y)

/-- This set depends only on the old greatest height. -/
def free (t : ℝ) : Set Y :=
  {y | P.h t (Q.point (P.h t) y) ≠ v (Q.point (P.h t) y)}

theorem measurable_free [BorelSpace X] {t : ℝ} (ht : t ∈ Icc P.a P.b) : MeasurableSet (Q.free t) := by
  exact (measurableSet_eq_fun
    ((P.h t).continuous.measurable.comp (Q.measurable _ (P.mem_domain ht)))
    (v.continuous.measurable.comp (Q.measurable _ (P.mem_domain ht)))).compl

theorem zero_increment {t u r : ℝ} (ht : t ∈ Icc P.a P.b) (hu : u ∈ Icc P.a P.b)
    (htu : t ≤ u) (hr : r ∈ Icc (0 : ℝ) 1) {y} (hy : y ∉ Q.free t) :
    (P.h u - P.h t) (Q.point (P.blend t u r) y) = 0 := by
  have he : P.h t (Q.point (P.h t) y) = v (Q.point (P.h t) y) := by
    exact not_not.mp hy
  have hfix := Q.fixed_at_contact (P.mem_domain ht) (P.blend_mem ht hu htu hr)
    (P.blend_between ht hu htu hr).1 he
  change Q.point (P.blend t u r) y = Q.point (P.h t) y at hfix
  rw [hfix]
  exact sub_eq_zero.mpr (le_antisymm ((P.upper hu _).trans_eq he.symm) (P.path_mono ht hu htu _))

end ContactMap
end KneserPoulsen
