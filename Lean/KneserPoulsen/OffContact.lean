module

public import KneserPoulsen.GraphDensity
public import KneserPoulsen.GraphPoint

/-!
# §6.2. Vanishing of the shifted measure off the contact set

The almost-everywhere inputs concern the graph parameter measure. The
conclusion concerns the full measure after multiplication by the cutoff.
The minimizing point map need not preserve null sets.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter

namespace KneserPoulsen.GraphDensity

variable {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
  {k v : C(X, ℝ)} {Y : Type} [MeasurableSpace Y] {P : RelaxedPath k v}
  {Q : ContactMap P Y} {graph : ℝ × C(X, ℝ) → Measure Y} (G : GraphDensity Q graph)

/-- Vanishing is required only where the cutoff is active. -/
def PointData : Prop :=
  ∀ t ∈ Icc P.a P.b, ∀ᵐ y ∂G.m, G.cutoff y (Q.point (P.h t) y) ≠ 0 →
    y ∈ Q.free t → G.density (t, P.h t) y = 0

/-- A quadratic test in a chart gives the required vanishing.
A test in the homogeneous lift gives the same conclusion directly. -/
theorem pointData_of_charts (h :
  ∀ t ∈ Icc P.a P.b, ∀ᵐ y ∂G.m, G.cutoff y (Q.point (P.h t) y) ≠ 0 →
    Nonempty (GraphPoint (P.A t) (P.h t) (Q.point (P.h t) y) t (G.density (t, P.h t) y))) : G.PointData := by
  intro t ht
  filter_upwards [h t ht] with y hy hz hfree
  obtain ⟨D⟩ := hy hz
  exact D.zero_of_free (P.greatest ht) hfree

theorem off_contact [BorelSpace X] (h : G.PointData) {t : ℝ} (ht : t ∈ Icc P.a P.b)
    (hf : IsFiniteMeasure (graph (t, P.h t))) :
    graph (t, P.h t) (Q.free t) = 0 := by
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  rw [G.represents _ (P.mem_domain ht) _ (Q.measurable_free ht)]
  apply integral_eq_zero_of_ae
  filter_upwards [h _ ht] with y hy
  by_cases hfree : y ∈ Q.free t
  · rw [indicator_of_mem hfree]
    by_cases hz : G.cutoff y (Q.point (P.h t) y) = 0
    · rw [hz, zero_mul]
      rfl
    rw [hy hz hfree, mul_zero]
    rfl
  · rw [indicator_of_notMem hfree, zero_mul]
    rfl

end KneserPoulsen.GraphDensity
