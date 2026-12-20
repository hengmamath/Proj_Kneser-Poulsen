module

public import KneserPoulsen.Threshold
public import KneserPoulsen.CriticalMass

/-!
# §8.3. From the first variation to stationarity and the trace

The integral identities are imposed before knowing the value of the
residual. The vanishing of the first derivative and the substitutions in
the unshifted mass and in the signed trace are consequences.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace KneserPoulsen.ThresholdData

variable {n : ℕ} (P : ThresholdData n)

/-- Inputs from the relaxation, the first variation, and Lemma 8.2.
The parameter derivatives refer to the same family G as the cost. -/
def Variation (k : ℕ) (s : C(Sphere n, ℝ)) : Prop :=
  ∃ Q : Relaxations (P.C k) (P.Bε k) s P.z (P.ε k),
    P.mass s = P.ε k * P.J P.z + (∫ θ, P.z θ ∂Q.residual) ∧
    ∃ G : EuclideanSpace ℝ (Fin (n + 3)) → C(Sphere n, ℝ),
      Continuous G ∧ DifferentiableAt ℝ G 0 ∧ G 0 = s ∧
      (∀ r : ℝ, G (r • P.e₀) = s + r • P.z) ∧ (∀ᶠ x in 𝓝 0, G x ∈ Q.T) ∧
      let F := fun x => -P.Bε k (G x)
      let M := fderiv ℝ (fderiv ℝ F) 0
      ContDiffAt ℝ 2 F 0 ∧
      (∀ v, fderiv ℝ F 0 v = ∫ θ, (fderiv ℝ G 0 v) θ ∂Q.residual) ∧
      -M P.e₀ P.e₀ + (∑ i, M (P.e i) (P.e i)) =
        -((n : ℝ) + 1) * (P.ε k * P.J s + ∫ θ, s θ ∂Q.residual) ∧
      ∀ t : ℝ, 0 < t →
        RowBound M P.e₀ P.e (P.c t * P.mass (s + t • P.z) - P.D t * P.mass s)

theorem critical_of_variation {k : ℕ} {s : C(Sphere n, ℝ)}
    (hs : s ∈ boundaryHeights (P.C k)) (hm : IsMinOn (P.Bε k) (boundaryHeights (P.C k)) s)
    (h : P.Variation k s) : P.Critical k s := by
  obtain ⟨Q, hmass, G, hG, _, h₀, he, ht, hF, hd, htrace, hrow⟩ := h
  have hz := Q.critical_mass (P.compact k) hs hm P.positive
  refine ⟨?_, G, hG, h₀, he, ?_, hF, ?_, ?_, hrow⟩
  · simpa [hz] using hmass
  · filter_upwards [ht] with x hx
    exact Q.edge (P.compact k) _ hx
  · apply ContinuousLinearMap.ext
    intro v
    simpa [hz] using hd v
  · simpa [hz] using htrace

end KneserPoulsen.ThresholdData
