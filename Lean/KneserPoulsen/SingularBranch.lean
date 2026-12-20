module

public import KneserPoulsen.GraphBranch

/-!
Positive shifted graph density forces strict feasibility of all sufficiently small inverse perturbations.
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

theorem strict_perturbation (hs : s ∈ G.domain b) (ha : HasFDerivAt (G.P s) A y)
    (hpos : 0 < G.density t s y) (hh : ∀ d, t ≤ d → G.density t s y ≤ G.density d s y) :
    let M := hu.model hp hg hn
    ∀ᶠ σ : ℝ in 𝓝[>] 0, ∀ B : Space (n+1) →L[ℝ] Space (n+1),
      (∀ v, A (B v) + σ • B v = v) →
      relaxJet (G.testJet s y B) t ∈ strictJets (M.frame (G.point s y)) (M.γ (G.point s y)) ε := by
  let M := hu.model hp hg hn
  let T := fun σ : ℝ => A + σ • ContinuousLinearMap.id ℝ _
  let F := fun z : ℝ × ℝ => G.integrand z.2 s y (T z.1)
  obtain ⟨a,hta,hlarge⟩ := G.large_test s y t
  have hc : Continuous F := G.continuous_integrand _ _ continuous_snd
    (continuous_const.add (continuous_fst.smul continuous_const))
  have he (d : ℝ) : F (0,d) = G.density d s y := by
    dsimp only [F,T,density]
    rw [ha.fderiv]
    congr 1
    apply ContinuousLinearMap.ext
    intro v
    rw [add_apply,smul_apply,zero_smul,add_zero]
  have hall : ∀ᶠ σ in 𝓝 (0 : ℝ), ∀ d ∈ Icc t a, 0 < F (σ,d) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun d hd => ?_
    have hk : 0 < F (0,d) := (hpos.trans_le (hh d hd.1)).trans_eq (he _).symm
    exact (hc.tendsto (0,d)).eventually (lt_mem_nhds hk)
  have hA := (G.proximal hs).symmetric ha
  have hnn := (G.proximal hs).nonnegative ha
  filter_upwards [hall.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with σ hσ hσ'
  intro B hi
  have hT (v w) : ⟪T σ v,w⟫ = ⟪T σ w,v⟫ := by
    simp only [T,add_apply,smul_apply,ContinuousLinearMap.id_apply,inner_add_left,
      real_inner_smul_left]
    rw [hA v w,real_inner_comm w v]
  have hi' (v) : T σ (B v) = v := hi v
  have hn' (v) : 0 ≤ ⟪T σ v,v⟫ := by
    rw [show T σ v = A v + σ • v from rfl,inner_add_left,real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    exact add_nonneg (hnn v) (mul_nonneg (le_of_lt hσ') (sq_nonneg _))
  have hb := hlarge B (inverse_symm hT hi') (inverse_positive hn' hi')
  refine strict_of_positive_path (M.factor _) G.floor isPreconnected_Icc
    (right_mem_Icc.mpr hta) (left_mem_Icc.mpr hta) hb ?_
  intro d hd
  have hk : 0 < G.integrand d s y (T σ) := hσ d hd
  rw [G.integrand_inverse hT hi'] at hk
  exact sub_pos.mp (pos_of_mul_pos_right (pos_of_mul_pos_right hk (G.factor_nonneg _ _))
    (det_nonnegative hn'))

end GraphFamily
end StrictSupport
end KneserPoulsen
