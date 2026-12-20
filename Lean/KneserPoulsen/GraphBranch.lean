module

public import KneserPoulsen.SliceMonotone

/-!
Uniform entry into the admissible branch for all positive inverse perturbations.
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

def testJet (s : C(Sphere n,ℝ)) (y : Space (n+1)) (B : Space (n+1) →L[ℝ] Space (n+1)) :=
  (hu.basisAt (G.point s y)).sliceJet (r u (G.point s y).val * s (G.point s y)) (G.slope s y)
    (Frame.inverseHessian G.δ B)

def testDensity (s : C(Sphere n,ℝ)) (y : Space (n+1)) (B : Space (n+1) →L[ℝ] Space (n+1))
    (t : ℝ) :=
  let M := hu.model hp hg hn
  jetDensity (M.frame (G.point s y)) (M.γ (G.point s y)) (relaxJet (G.testJet s y B) t)

theorem integrand_inverse (hA : ∀ v w, ⟪A v,w⟫ = ⟪A w,v⟫) (hi : ∀ v, A (B v) = v)
    (s : C(Sphere n,ℝ)) (y : Space (n+1)) (t : ℝ) :
    G.integrand t s y A = G.factor s y * (A.det * (G.testDensity s y B t - ε)) := by
  let D := hu.basisAt (G.point s y)
  rw [integrand,value,hu.graphCore_frame _ D,
    D.graphValue_eq _ hu (norm_eq_of_mem_sphere _) G.pos _ _ _ _ hi (inverse_symm hA hi)]
  rfl

theorem inverse_positive (hnn : ∀ v, 0 ≤ ⟪A v,v⟫) (hi : ∀ v, A (B v) = v) (v) :
    0 ≤ ⟪B v,v⟫ := by
  have he := hnn (B v)
  rw [hi,real_inner_comm] at he
  exact he

theorem inverse_hessian_symmetric (hB : ∀ v w, ⟪B v,w⟫ = ⟪B w,v⟫) (v w) :
    ⟪Frame.inverseHessian G.δ B v,w⟫ = ⟪Frame.inverseHessian G.δ B w,v⟫ := by
  simp only [Frame.inverseHessian,smul_apply,sub_apply,ContinuousLinearMap.id_apply,
    real_inner_smul_left,inner_sub_left]
  rw [hB,real_inner_comm v w]

theorem large_test (s : C(Sphere n,ℝ)) (y : Space (n+1)) (t : ℝ) :
    let M := hu.model hp hg hn
    ∃ a : ℝ, t ≤ a ∧ ∀ B : Space (n+1) →L[ℝ] Space (n+1),
      (∀ v w, ⟪B v,w⟫ = ⟪B w,v⟫) → (∀ v, 0 ≤ ⟪B v,v⟫) →
      relaxJet (G.testJet s y B) a ∈ admissibleJets (M.frame (G.point s y))
        (M.γ (G.point s y)) ε := by
  let M := hu.model hp hg hn
  let D := hu.basisAt (G.point s y)
  have hh := norm_eq_of_mem_sphere (G.point s y)
  have hg := M.factor (G.point s y)
  obtain ⟨a,ha,he⟩ := large_shift hn (D.frame_unit hu hh) hg G.floor (G.testJet s y 0) t
  refine ⟨a,ha,fun B hB hnn => ?_⟩
  apply D.slice_mono hu hh (G.inverse_hessian_symmetric (B := 0) (by simp))
    (G.inverse_hessian_symmetric hB) _ hg G.floor he
  intro v
  simp only [Frame.inverseHessian,smul_apply,sub_apply,zero_apply,ContinuousLinearMap.id_apply,
    real_inner_smul_left,inner_sub_left,inner_zero_left]
  exact mul_le_mul_of_nonneg_left (sub_le_sub (hnn v) le_rfl) (inv_nonneg.mpr G.pos.le)

end GraphFamily
end StrictSupport
end KneserPoulsen
