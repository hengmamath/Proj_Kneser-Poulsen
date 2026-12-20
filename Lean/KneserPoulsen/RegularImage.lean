module

public import KneserPoulsen.RegularSign

/-!
Almost every point in the open annulus has a regular preimage satisfying the graph tests.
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

theorem surjective (hs : s ∈ G.domain b) : Function.Surjective (G.P s) := by
  intro x
  obtain ⟨f,hf,ht⟩ := mem_closure_iff_seq_limit.mp hs
  let v := fun i => TwoBound.forward (liftTwo u (f i)) G.δ x
  have hb (i) : v i ∈ closedBall 0 (2 * ‖x‖) := by
    rw [mem_closedBall,dist_zero_right]
    exact ((G.two (hf i)).strong_forward G.pos G.small x).2.1
  obtain ⟨y,_,a,ha,hy⟩ := (isCompact_closedBall _ _).tendsto_subseq hb
  have hm : Tendsto (fun i => f (a i)) atTop (𝓝[G.domain b] s) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht.comp ha.tendsto_atTop,
      Eventually.of_forall fun i => subset_closure (hf (a i))⟩
  have hp' : Tendsto (fun i => G.P (f (a i)) y) atTop (𝓝 (G.P s y)) :=
    (G.continuous_P y s hs).tendsto.comp hm
  refine ⟨y,tendsto_nhds_unique hp' (tendsto_iff_dist_tendsto_zero.mpr ?_)⟩
  have h := (tendsto_iff_dist_tendsto_zero.mp hy).const_mul (2:ℝ)
  rw [mul_zero] at h
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) h
  have h₁ := (G.lipschitz (subset_closure (hf (a i)))).dist_le_mul (v (a i)) y
  have h₂ : G.P (f (a i)) (v (a i)) = x := (G.two (hf (a i))).left_inverse G.pos G.small x
  rw [h₂,dist_comm x,NNReal.coe_ofNat] at h₁
  exact h₁

theorem regular_image (hs : s ∈ G.domain b) {Q : Space (n+1) → Prop}
    (hQ : ∀ᵐ y ∂base n, Q y) :
    ∀ᵐ x ∂(volume : Measure (Space (n+1))), ‖x‖ ∈ Ioo (1:ℝ) 2 →
      ∃ y, G.P s y = x ∧ DifferentiableAt ℝ (G.P s) y ∧
        (fderiv ℝ (G.P s) y).det ≠ 0 ∧ Q y := by
  let R := {y | DifferentiableAt ℝ (G.P s) y ∧ (y ∈ shell n → Q y)}
  have hR : R ∈ ae (volume : Measure (Space (n+1))) :=
    ((G.lipschitz hs).ae_differentiableAt).and
      ((ae_restrict_iff' (compact_shell n).measurableSet).mp hQ)
  let D := {y | DifferentiableAt ℝ (G.P s) y ∧ (fderiv ℝ (G.P s) y).det = 0}
  have hD : volume (G.P s '' D) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f' := fderiv ℝ (G.P s)) (fun _ h => h.1.hasFDerivAt.hasFDerivWithinAt) (fun _ h => h.2)
  filter_upwards [full_image volume (G.lipschitz hs) (G.surjective hs) hR,
    mem_ae_iff.mpr (show volume (G.P s '' D)ᶜᶜ = 0 by rw [compl_compl,hD])] with x hx hx' h
  obtain ⟨y,hy,rfl⟩ := hx
  exact ⟨y,rfl,hy.1,fun he => hx' ⟨y,⟨hy.1,he⟩,rfl⟩,
    hy.2 (G.mem_shell hs (G.factor_pos.mpr h))⟩

end GraphFamily
end StrictSupport
end KneserPoulsen
