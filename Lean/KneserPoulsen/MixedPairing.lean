module

public import KneserPoulsen.UniformLinearization

/-!
# Differentiating the one-form over the sphere

The smooth height line gives the pointwise derivative. The parameter
interval for dominated differentiation is a closed neighborhood of the
base point. No branch inequality is used.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology ContDiff Matrix.Norms.L2Operator

namespace KneserPoulsen

open Garding Matrix

variable {n : ℕ} {γ ε d t : ℝ}

open MeasureTheory

namespace SmoothShifts

variable (P : SmoothShifts n) (m : Measure (Sphere n)) [IsFiniteMeasure m]
    {s k w v : C(Sphere n, ℝ)}

def mixed (s k w : C(Sphere n, ℝ)) : ℝ :=
  ∫ p, w p * P.linearization s k p ∂m

theorem oneForm_deriv (h : P.LinearHeights) (hs : s ∈ P.smooth) (hk : k ∈ P.smooth)
    (w : C(Sphere n, ℝ)) (x : ℝ) :
    Integrable (fun p => w p * P.linearization (s+x • k) k p) m ∧
    HasDerivAt (fun r : ℝ => P.oneForm m (s + r • k) w) (P.mixed m (s + x • k) k w) x := by
  have hc (r : ℝ) := w.continuous.mul (P.continuous_density _ (h.line _ hs _ hk r))
  obtain ⟨M,hM⟩ := P.uniform_linearization h hs hk hk hk w (isCompact_closedBall x 1)
    (isCompact_singleton (x := (0:ℝ)))
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r p => w p * jetDensity (P.frame p) (P.γ p) (P.jet (s+r • k) p))
    (F' := fun r p => w p * P.linearization (s+r • k) k p)
    (bound := fun _ => M) (Metric.closedBall_mem_nhds x zero_lt_one)
    (Eventually.of_forall fun r => (hc r).aestronglyMeasurable)
    ((hc x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (w.continuous.aestronglyMeasurable.mul
      (P.linearization_measurable m h (h.line _ hs _ hk x) hk))
    ?_ (integrable_const _) (Eventually.of_forall fun p r _ => (P.density_deriv h hs hk p r).const_mul _)
  exact Eventually.of_forall fun p r hr => by
    simpa only [zero_smul, add_zero] using hM r hr 0 rfl p

theorem continuous_mixed (h : P.LinearHeights) (hs : s ∈ P.smooth) (hk : k ∈ P.smooth)
    (hw : w ∈ P.smooth) (hv : v ∈ P.smooth) (l : C(Sphere n, ℝ)) :
    Continuous (fun x : ℝ × ℝ => P.mixed m (s + x.1 • k + x.2 • w) v l) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨M,hM⟩ := P.uniform_linearization h hs hk hw hv l (isCompact_closedBall x.1 1)
    (isCompact_closedBall x.2 1)
  unfold ContinuousAt mixed
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => M)
    (Eventually.of_forall fun r => l.continuous.aestronglyMeasurable.mul
      (P.linearization_measurable m h (h.line _ (h.line _ hs _ hk _) _ hw _) hv))
    ?_ (integrable_const _) (Eventually.of_forall fun p =>
      (P.plane_continuous h hs hk hw v l p).continuousAt)
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
      (Metric.closedBall_mem_nhds x.1 zero_lt_one),
    continuous_snd.continuousAt.preimage_mem_nhds
      (Metric.closedBall_mem_nhds x.2 zero_lt_one)] with y hy hz
  exact Eventually.of_forall (hM _ hy _ hz)

end SmoothShifts
end KneserPoulsen
