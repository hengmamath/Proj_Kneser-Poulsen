module

public import Mathlib.Analysis.Normed.Group.BallSphere
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The two targets of §1

These declarations *state* the targets. A completed proof must inhabit the proposition
without additional hypotheses. The index type is finite and nonempty. In particular the
centers need not be distinct, and the radii need not be equal or strictly positive.
-/

@[expose] public section
noncomputable section
open MeasureTheory Metric
open scoped RealInnerProductSpace

namespace KneserPoulsen

/-- The unit n-sphere in real Euclidean (n+1)-space. -/
abbrev Sphere (n : ℕ) := sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

/-- Surface area obtained by polar decomposition of Euclidean volume. -/
def area (n : ℕ) : Measure (Sphere n) :=
  (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere

instance (n : ℕ) : IsFiniteMeasure (area n) := by unfold area; infer_instance

def openCap {n : ℕ} (p : Sphere n) (h : ℝ) : Set (Sphere n) :=
  {ω | h < ⟪p.val, ω.val⟫}

def closedCap {n : ℕ} (p : Sphere n) (h : ℝ) : Set (Sphere n) :=
  {ω | h ≤ ⟪p.val, ω.val⟫}

/-- Theorem A, equation (1.1). Both inequalities concern the same closed balls. -/
def TheoremA : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (ι : Type) [Fintype ι] [Nonempty ι]
    (p q : ι → EuclideanSpace ℝ (Fin n)) (r : ι → ℝ),
    (∀ i, 0 ≤ r i) → (∀ i j, dist (q i) (q j) ≤ dist (p i) (p j)) →
    volume (⋃ i, closedBall (q i) (r i)) ≤ volume (⋃ i, closedBall (p i) (r i)) ∧
    volume (⋂ i, closedBall (p i) (r i)) ≤ volume (⋂ i, closedBall (q i) (r i))

/-- Theorem B. Each threshold is an arbitrary real number, including ±1. -/
def TheoremB : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (ι : Type) [Fintype ι] [Nonempty ι]
    (p q : ι → Sphere n) (h : ι → ℝ),
    (∀ i j, ⟪(p i).val, (p j).val⟫ ≤ ⟪(q i).val, (q j).val⟫) →
    area n (⋃ i, openCap (q i) (h i)) ≤ area n (⋃ i, openCap (p i) (h i)) ∧
    area n (⋂ i, openCap (p i) (h i)) ≤ area n (⋂ i, openCap (q i) (h i)) ∧
    area n (⋃ i, closedCap (q i) (h i)) ≤ area n (⋃ i, closedCap (p i) (h i)) ∧
    area n (⋂ i, closedCap (p i) (h i)) ≤ area n (⋂ i, closedCap (q i) (h i))

end KneserPoulsen
