module

public import KneserPoulsen.ContinuousGraphFrame

/-!
Descent to the sphere and weak continuity for the derivative variable.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace Matrix MeasureTheory
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

open Hyperbolic Radial Flat

namespace StrictSupport

variable {u : Space (n+1) → ℝ} {p θ : Space (n+1)}

open scoped Matrix.Norms.L2Operator
open Garding
open scoped NNReal

variable (hu : StrictSupport u) {δ ε : ℝ}

def graphCore (hu : StrictSupport u) (δ ε : ℝ) (x : Sphere n) (a : ℝ)
    (q : Space (n+1)) (t : ℝ) (A : Space (n+1) →L[ℝ] Space (n+1)) :=
  (hu.basisAt x).graphValue (EuclideanSpace.basisFun (Fin (n+1)) ℝ) a q δ t ε A

include hu

theorem graphCore_frame (x : Sphere n) (D : Frame u x.val) (a : ℝ)
    (q : Space (n+1)) (t : ℝ) (A : Space (n+1) →L[ℝ] Space (n+1)) :
    hu.graphCore δ ε x a q t A =
      D.graphValue (EuclideanSpace.basisFun (Fin (n+1)) ℝ) a q δ t ε A :=
  D.graphValue_change _ (hu.basisAt x) hu (norm_eq_of_mem_sphere x) a q δ t ε A

theorem graphCore_stable (K : ℝ≥0) (x : Sphere n) (a : ℝ) (q : Space (n+1)) (t : ℝ) :
    WeakJacobian.Stable volume K (hu.graphCore δ ε x a q t) :=
  GraphPolynomial.stable_density volume K (EuclideanSpace.basisFun (Fin (n+1)) ℝ).toBasis

theorem graphCore_continuous (hδ : 0 < δ) :
    Continuous (fun y : Sphere n × ℝ × Space (n+1) × ℝ × (Space (n+1) →L[ℝ] Space (n+1)) =>
      hu.graphCore δ ε y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2) := by
  apply (FrameSpace.quotient hu).continuous_lift_prod_left
  simp only
  simp_rw [show ∀ (y : FrameSpace u) a q t A, hu.graphCore δ ε y.x a q t A =
      y.D.graphValue (EuclideanSpace.basisFun (Fin (n+1)) ℝ) a q δ t ε A from
    fun y a q t A => hu.graphCore_frame y.x y.D a q t A]
  exact FrameSpace.continuous_graphValue hu _ hδ continuous_fst continuous_snd.fst
    continuous_snd.snd.fst continuous_snd.snd.snd.fst continuous_snd.snd.snd.snd

theorem continuousOn_graphCore {X : Type} [TopologicalSpace X] {S : Set X}
    {x : X → Sphere n} {a t : X → ℝ} {q : X → Space (n+1)}
    {A : X → Space (n+1) →L[ℝ] Space (n+1)} (hδ : 0 < δ)
    (hx : ContinuousOn x S) (ha : ContinuousOn a S) (hq : ContinuousOn q S)
    (ht : ContinuousOn t S) (hA : ContinuousOn A S) :
    ContinuousOn (fun y => hu.graphCore δ ε (x y) (a y) (q y) (t y) (A y)) S :=
  by
    have h := (hu.graphCore_continuous (ε := ε) hδ).comp_continuousOn
      (hx.prodMk (ha.prodMk (hq.prodMk (ht.prodMk hA))))
    simp only [Function.comp_def] at h
    exact h

end StrictSupport
end KneserPoulsen
