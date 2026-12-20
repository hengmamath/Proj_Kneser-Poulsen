module

public import KneserPoulsen.GraphOrder

/-!
A simultaneous sign condition on the entire half line of Hessian shifts.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace MeasureTheory Metric 
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

open Hyperbolic Radial Flat

namespace StrictSupport

variable {u : Space (n+1) → ℝ} {p θ : Space (n+1)}

variable {hu : StrictSupport u} {hp : ‖p‖ < 1} {hg : Separated u p} {hn : 2 ≤ n}
    {ε b t d : ℝ} {s k w : C(Sphere n,ℝ)}

namespace GraphFamily

variable (G : GraphFamily hu hp hg hn ε b)

variable {x y z : Space (n+1)}

variable {A B : Space (n+1) →L[ℝ] Space (n+1)}
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

open Annulus WeakJacobian
open scoped NNReal ENNReal

theorem continuous_integrand {X : Type} [TopologicalSpace X]
    {a : X → ℝ} {M : X → Space (n+1) →L[ℝ] Space (n+1)}
    (s : C(Sphere n,ℝ)) (y : Space (n+1)) (ha : Continuous a) (hm : Continuous M) :
    Continuous (fun z => G.integrand (a z) s y (M z)) := by
  rw [← continuousOn_univ]
  exact continuousOn_const.mul (hu.continuousOn_graphCore G.pos continuousOn_const
    continuousOn_const continuousOn_const ha.continuousOn hm.continuousOn)

theorem continuous_shift (s : C(Sphere n,ℝ)) (y : Space (n+1)) :
    Continuous (fun t => G.density t s y) :=
  G.continuous_integrand _ _ continuous_id continuous_const

theorem sign (ht : t ≤ b) (hs : s ∈ G.domain t) :
    ∀ᵐ y ∂base n, 0 ≤ G.density t s y ∧ ∀ d, t ≤ d → G.density t s y ≤ G.density d s y := by
  let := (show Nonempty (Ici t) from ⟨t,le_rfl⟩)
  let f := TopologicalSpace.denseSeq (Ici t)
  have h : ∀ᵐ y ∂base n, ∀ i, G.density t s y ≤ G.density (f i).val s y :=
    ae_all_iff.mpr fun i => G.higher ht hs (f i).property
  filter_upwards [G.nonnegative ht hs,h] with y hy he
  refine ⟨hy,fun d hd => ?_⟩
  exact (TopologicalSpace.denseRange_denseSeq (Ici t)).induction_on
    (p := fun z => G.density t s y ≤ G.density z.val s y) ⟨d,hd⟩
      (isClosed_le continuous_const ((G.continuous_shift s y).comp continuous_subtypeVal)) he

end GraphFamily
end StrictSupport
end KneserPoulsen
