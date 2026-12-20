module

public import KneserPoulsen.SingularBranch

/-!
At regular points, nonnegativity of the unshifted graph density restores the original branch at positive floor.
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

theorem regular_branch (hr : (hu.model hp hg hn).Rollback b)
    (hb : 0 ≤ b) (he : 0 < ε) (hs : s ∈ G.domain b) (ha : HasFDerivAt (G.P s) A y)
    (ht : A.det ≠ 0) (hi : ∀ v, A (B v) = v) (hf : 0 < G.factor s y)
    (h₀ : 0 ≤ G.density 0 s y) (hpos : 0 ≤ G.density b s y)
    (hh : ∀ d, b ≤ d → G.density b s y ≤ G.density d s y) :
    let M := hu.model hp hg hn
    G.testJet s y B ∈ admissibleJets (M.frame (G.point s y)) (M.γ (G.point s y)) ε := by
  let M := hu.model hp hg hn
  have hA := (G.proximal hs).symmetric ha
  have hnn := (G.proximal hs).nonnegative ha
  have hd := lt_of_le_of_ne (det_nonnegative hnn) ht.symm
  have h (d : ℝ) (hd' : 0 ≤ G.density d s y) : ε ≤ G.testDensity s y B d := by
    rw [density,ha.fderiv,G.integrand_inverse hA hi] at hd'
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right hd' hf) hd)
  have hj := h 0 h₀
  rw [testDensity,relaxJet_zero] at hj
  refine hr _ _ G.floor _ b ⟨hb,le_rfl⟩ ?_ hj
  obtain ⟨a,hba,hlarge⟩ := G.large_test s y b
  have hg := M.factor (G.point s y)
  have ha' := relaxJet_floor hg (hlarge B (inverse_symm hA hi) (inverse_positive hnn hi)) G.floor
  have hst := strict_of_positive_path hg le_rfl isPreconnected_Icc (right_mem_Icc.mpr hba)
    (left_mem_Icc.mpr hba) ha' (fun d h' => he.trans_le (h d (hpos.trans (hh d h'.1))))
  exact (admissibleJets_iff hg).mpr ⟨((strictJets_iff hg le_rfl).mp hst).1,h b hpos⟩

end GraphFamily
end StrictSupport
end KneserPoulsen
