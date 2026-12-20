module

public import KneserPoulsen.ModelThreshold

/-!
§§8–10. Reduction with the specified uniform closures and extended functionals.

The boundary and observer conditions enter as hypotheses here. The construction
in ObstacleReduction supplies both from the obstacle estimates.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open Flat StrictSupport

structure ThresholdData.BoundaryConditions (P : ThresholdData n) : Prop where
  variation : ∀ k, ∀ s ∈ boundaryHeights (P.C k),
    IsMinOn (P.Bε k) (boundaryHeights (P.C k)) s → P.Variation k s
  shift_input : ∀ s ∈ P.A, ∀ᶠ k in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
    s + t • P.z ∈ frontier (obstacles (P.C k)) →
    BoundaryInput (P.C k) (P.Bε k) P.z (s + t • P.z)

namespace StrictSupport

variable {u : Space (n+1) → ℝ} {p : Space (n+1)}
variable (hu : StrictSupport u) (hp : ‖p‖ < 1) (hg : Separated u p) (hn : 2 ≤ n)
  {s : C(Sphere n, ℝ)}


variable {c D : ℝ → ℝ} {hc : ∀ t, 0 < t → 0 < c t}

def heightTheory (h : (hu.thresholdData hp hg hn c D hc).BoundaryConditions) :
    HeightTheory n where
  toThresholdData := hu.thresholdData hp hg hn c D hc
  dimension := by omega
  convex := (hu.model hp hg hn).closedClass_convex
    ((hu.model hp hg hn).affine_of_linear (hu.model_linear hp hg hn)) (le_refl 0)
  bounded_compact := fun r _ => hu.bounded_compact hp hg hn r
  variation := h.variation
  approximate := fun _ hs => (hu.model hp hg hn).approximate hs
  shift_input := h.shift_input

theorem below (h : (hu.thresholdData hp hg hn c D hc).BoundaryConditions)
    (hs : s ∈ closure (hu.model hp hg hn).admissible)
    (hb : (hu.model hp hg hn).B (dVg u) s < 1) :
    ∃ i, ∃ k ∈ (hu.model hp hg hn).closedClass ((hu.model hp hg hn).level i),
      ∀ θ, k θ < s θ :=
  (hu.heightTheory hp hg hn h).positive_below hs hb

end StrictSupport

def ModelInputs (n : ℕ) : Prop :=
  ∀ (hn : 2 ≤ n) (u : Space (n+1) → ℝ) (hu : StrictSupport u)
    (p : Space (n+1)) (hp : ‖p‖ < 1) (hg : Separated u p),
    ∃ (c D : ℝ → ℝ) (hc : ∀ t, 0 < t → 0 < c t)
      (h : (hu.thresholdData hp hg hn c D hc).BoundaryConditions),
      ∀ (α β δ : ℝ), IsGreatest {t : ℝ | (equalEigenvalues n n 1).IsRoot t} α →
        α < β → β < 1 → 0 ≤ δ → ∀ (a : C(Sphere n, ℝ)) (Q : C(Sphere n, Space (n+1))),
          hu.ObserverGeometry p a Q β δ →
            (hu.heightTheory hp hg hn h).ObserverInputs a Q α β δ

theorem fixedGeometry_of_model (h : ModelInputs n) : FixedGeometryInputs n := by
  intro hn u hu p hp hg
  let := hu.volume_finite
  obtain ⟨c,D,hc,hd,ho⟩ := h hn u hu p hp hg
  refine ⟨hu.heightTheory hp hg hn hd, subset_closure, ?_, ho⟩
  intro s hs
  exact (hu.model hp hg hn).B_smooth (dVg u) (hu.model_linear hp hg hn)
    (hu.lineVariation hp hg hn) hs.1

theorem both_of_model (h : ∀ n : ℕ, 2 ≤ n → ModelInputs n) : TheoremA ∧ TheoremB :=
  both_of_fixedGeometry fun n hn => fixedGeometry_of_model (h n hn)

end KneserPoulsen
