module

public import KneserPoulsen.AnnularJets
public import KneserPoulsen.SliceInvariant

/-!
§5. The almost-everywhere lower tests and their frame constraints at a fixed relaxation.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace MeasureTheory
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

open Hyperbolic Radial Flat

namespace StrictSupport

variable {u : Space (n+1) → ℝ} {p θ : Space (n+1)}

open Garding

/-- The data used for smoothing on the annulus. No measurable selection
of a Hessian from this statement is required. -/
structure AnnularControl (u : Space (n+1) → ℝ) (s : C(Sphere n,ℝ)) (ε t K : ℝ) : Prop where
  lower : LowerBound (liftTwo u s) K
  almost : ∀ᵐ x ∂(volume : Measure (Space (n+1))), ‖x‖ ∈ Ioo (1:ℝ) 2 →
    ∃ (q : Space (n+1)) (Z : Space (n+1) →L[ℝ] Space (n+1)),
      ‖q‖ ≤ K * ‖x‖ ∧ LowerTests (liftTwo u s) x q Z ∧ Z x = q ∧
      (∀ v w, ⟪Z v,w⟫ = ⟪Z w,v⟫) ∧
      ∀ D : Frame u (direction x).val,
        relaxJet (D.sliceJet (liftTwo u s x / ‖x‖^2) (‖x‖⁻¹ • q) Z) t ∈
          admissibleJets D.frame (massConstant n * D.second.det) ε

variable {hu : StrictSupport u} {hp : ‖p‖ < 1} {hg : Separated u p} {hn : 2 ≤ n}
    {ε b t d : ℝ} {s k w : C(Sphere n,ℝ)}

namespace GraphFamily

variable (G : GraphFamily hu hp hg hn ε b)

variable {x y z : Space (n+1)}

variable {A B : Space (n+1) →L[ℝ] Space (n+1)}
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

variable {μ ν : Measure (Sphere n)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem lower_tests (hs : s ∈ G.domain b) (ha : HasFDerivAt (G.P s) A y)
    (hi : ∀ v, A (B v) = v) (hi' : ∀ v, B (A v) = v) :
    LowerTests (liftTwo u s) (G.P s y) (G.δ⁻¹ • (y - G.P s y)) (Frame.inverseHessian G.δ B) := by
  obtain ⟨T,ht,ht'⟩ := tendsto_shift_inverse hi hi'
  refine ⟨fun t => Frame.inverseHessian G.δ (T t),
    tendsto_const_nhds.smul (ht.sub tendsto_const_nhds),?_⟩
  filter_upwards [ht',self_mem_nhdsWithin] with t h h'
  exact G.test_below hs ha h' h

theorem annular_control (hr : (hu.model hp hg hn).Rollback b) (hb : 0 ≤ b) (hε : 0 < ε)
    (hs : s ∈ G.domain b)
    (he : let := hu.volume_finite
      ∀ ψ : C(Sphere n,ℝ), (hu.model hp hg hn).correctedVariation (dVg u) ε s ψ =
        (∫ θ, ψ θ ∂μ) - ∫ θ, ψ θ ∂ν)
    (hd : ∀ᵐ θ ∂dVg u, (ν.rnDeriv (dVg u) θ).toReal ≤ (μ.rnDeriv (dVg u) θ).toReal) :
    AnnularControl u s ε 0 (3/G.δ) := by
  refine ⟨(G.proximal hs).lower_bound (G.surjective hs),?_⟩
  filter_upwards [G.annular_jets hr hb hε hs he hd] with x hx hr'
  obtain ⟨y,A,B,rfl,ha,hi,hi',hadm⟩ := hx hr'
  have hZ := G.inverse_hessian_symmetric (inverse_symm ((G.proximal hs).symmetric ha) hi)
  refine ⟨_,_,(G.proximal hs).slope_bound y,G.lower_tests hs ha hi hi',?_,hZ,?_⟩
  · have he' := (G.homogeneous hs).euler ha.differentiableAt
    rw [ha.fderiv] at he'
    change G.δ⁻¹ • (B (G.P s y) - G.P s y) = _
    rw [show B (G.P s y) = y from (congrArg B he'.symm).trans (hi' y)]
    rfl
  intro D
  have hρ := zero_lt_one.trans hr'.1
  have hv := hu.liftTwo_unit hρ s (G.point s y)
  rw [G.radial] at hv
  rw [hv,mul_div_cancel_left₀ _ (pow_ne_zero _ hρ.ne')]
  exact Frame.slice_change hu (G.point s y) (hu.basisAt _) D hZ
    ((hu.model hp hg hn).factor _) (by rw [relaxJet_zero]; exact hadm)

end GraphFamily
end StrictSupport
end KneserPoulsen
