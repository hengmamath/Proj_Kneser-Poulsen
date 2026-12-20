module

public import KneserPoulsen.ObstacleProjection
public import KneserPoulsen.FirstVariation
import Mathlib.Tactic.Linarith

/-!
# §8.3. Vanishing of the entire residual measure

The input separates the analytic assertions about the three relaxation
levels from the argument at a boundary minimum. In particular the measure
of a lower variation is allowed to be signed, with both parts finite.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology

namespace KneserPoulsen

variable {n : ℕ}

/-- L, R and T are the classes at relaxation a/2, a and 2a. The set
margin consists of admissible lower barriers with strictly positive
margin at a/2. The input for comparison allows contact with the barrier.
The first variation at the initial height has a nonnegative residual. -/
structure Relaxations (C : Set C(Sphere n, ℝ)) (B : C(Sphere n, ℝ) → ℝ)
    (s z : C(Sphere n, ℝ)) (ε : ℝ) where
  L : Set C(Sphere n, ℝ)
  R : Set C(Sphere n, ℝ)
  T : Set C(Sphere n, ℝ)
  margin : Set C(Sphere n, ℝ)
  original : C ⊆ R
  compact : ∀ ρ : ℝ, 0 < ρ → IsCompact (R ∩ closedBall s ρ)
  continuous : ContinuousOn B R
  order : ∀ k ∈ C, ∀ w ∈ C, (∀ θ, k θ ≤ w θ) → k ≠ w → B w < B k
  shift : ∀ᶠ p : C(Sphere n, ℝ) × ℝ in 𝓝 s ×ˢ 𝓝[≥] 0, p.1 ∈ R → p.1 + p.2 • z ∈ T
  boundary : ∀ v ∈ T, v ∈ frontier (obstacles C) → BoundaryInput C B z v
  D : C(Sphere n, ℝ) → ℝ
  derivative : ∀ v ∈ T, HasDerivAt (fun r : ℝ => B (v + r • z)) (D v) 0
  continuous_D : ContinuousWithinAt D T s
  residual : Measure (Sphere n)
  finite : IsFiniteMeasure residual
  variation : D s = -(∫ θ, z θ ∂residual)
  lower : ∀ᶠ τ : ℝ in 𝓝[>] 0, s - τ • z ∈ R
  barrier : ∀ᶠ r : ℝ in 𝓝[≥] 0, s - r • (1 : C(Sphere n, ℝ)) ∈ margin
  compare : ∀ v ∈ R, ∀ k ∈ margin, (∀ θ, k θ ≤ v θ) → ProjectionData L B k v
  perturb : ∀ w ∈ L, ∀ ψ, SmoothTest ψ → ∀ᶠ σ : ℝ in 𝓝[>] 0, w - σ • ψ ∈ R
  m : Measure (Sphere n)
  finite_m : IsFiniteMeasure m
  density : C(Sphere n, ℝ) → Sphere n → ℝ
  lower_variation : ∀ w ∈ L, ∃ μ ν : Measure (Sphere n),
    IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧
    (∀ ψ, SmoothTest ψ → HasDerivAt (fun σ : ℝ => B (w - σ • ψ))
      ((∫ θ, ψ θ ∂μ) - ∫ θ, ψ θ ∂ν) 0) ∧
    ∀ᵐ θ ∂m, density w θ - ε = (μ.rnDeriv m θ).toReal - (ν.rnDeriv m θ).toReal
  rollback : ∀ w ∈ L, (∀ᵐ θ ∂m, ε ≤ density w θ) → w ∈ C

namespace Relaxations

variable {C : Set C(Sphere n, ℝ)} {B : C(Sphere n, ℝ) → ℝ} {s z : C(Sphere n, ℝ)}
  {ε : ℝ} (P : Relaxations C B s z ε)

theorem edge (hC : IsCompact C) (v) (hv : v ∈ P.T) (h : v ∈ frontier (obstacles C)) :
    ProjectedBelow C B v (B v) :=
  (P.boundary v hv h).project hC (P.continuous.mono P.original) h

theorem tighter_projection :
    ∀ᶠ v in 𝓝 s, v ∈ P.R → (∀ θ, v θ ≤ s θ) →
      ∃ w ∈ P.L, (∀ θ, s θ - dist v s ≤ w θ) ∧ (∀ θ, w θ ≤ v θ) ∧ B w ≤ B v := by
  have ht : Tendsto (fun v => dist v s) (𝓝 s) (𝓝[≥] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun _ => dist_nonneg⟩
    simpa using (continuous_id.dist (continuous_const (y := s))).tendsto s
  filter_upwards [ht.eventually P.barrier] with v hv
  intro hr _
  have hle (θ) : (s - dist v s • (1 : C(Sphere n, ℝ))) θ ≤ v θ := by
    have h := ContinuousMap.dist_apply_le_dist (f := v) (g := s) θ
    rw [Real.dist_eq] at h
    change s θ - dist v s * 1 ≤ v θ
    linarith [(abs_le.mp h).1]
  obtain ⟨w, hw, hsw, hwv, hb⟩ := (P.compare _ hr _ hv hle).project
  refine ⟨w, hw, ?_, hwv, hb⟩
  intro θ
  simpa using hsw θ

theorem original_of_minimum {w : C(Sphere n, ℝ)} (hw : w ∈ P.L)
    (hmin : ∀ ψ : C(Sphere n, ℝ), (∀ θ, 0 ≤ ψ θ) →
      ∀ᶠ σ : ℝ in 𝓝[>] 0, w - σ • ψ ∈ P.R → B w ≤ B (w - σ • ψ)) :
    w ∈ C := by
  obtain ⟨μ, ν, hμ, hν, hd, hid⟩ := P.lower_variation _ hw
  have := P.finite_m
  apply P.rollback _ hw
  refine density_of_minimum ?_ hd hid
  intro ψ hψ
  filter_upwards [hmin ψ hψ.1, P.perturb _ hw ψ hψ] with σ h h'
  exact h h'

/-- Even a purely singular positive residual would strictly decrease the
corrected cost in direction z. A second minimum would then give an original
height strictly below the boundary height everywhere. -/
theorem critical_mass (hC : IsCompact C) (hs : s ∈ boundaryHeights C)
    (hmin : IsMinOn B (boundaryHeights C) s) (hz : ∀ θ, 0 < z θ) :
    P.residual = 0 := by
  by_contra hm
  have := P.finite
  have hneg : P.D s < 0 := by
    rw [P.variation]
    exact neg_neg_of_pos (positive_integral_of_nonzero hm hz)
  have hstrict := strict_local_minimum hC hs hmin hz P.order P.shift (P.edge hC)
    P.derivative P.continuous_D hneg
  obtain ⟨w, hw, hlt, hvar⟩ := exists_lower_minimum (P.original hs.1) hz P.compact
    P.continuous hstrict P.lower P.tighter_projection
  exact (boundaryHeights_iff.mp hs).2 ⟨w, P.original_of_minimum hw hvar, hlt⟩

end Relaxations
end KneserPoulsen
