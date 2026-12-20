module

public import KneserPoulsen.StrictInvariant
public import KneserPoulsen.LowerTests
public import KneserPoulsen.SliceFormula

/-!
Admissibility of the slice of any symmetric ambient jet can be tested in any frame.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace Matrix 
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

open Hyperbolic Radial Flat

namespace StrictSupport

variable {u : Space (n+1) → ℝ} {p θ : Space (n+1)}

namespace Frame

variable (D : Frame u θ)

open Garding

variable (D' : Frame u θ) (hu : StrictSupport u) (hh : ‖θ‖ = 1)

include hu hh in
theorem admissible_change {F : Space (n+1) → ℝ} (hf : SmoothOne F) {t ε : ℝ}
    (hγ : 0 < massConstant n * D.second.det)
    (hs : relaxJet (D.jet F) t ∈ admissibleJets D.frame (massConstant n * D.second.det) ε) :
    relaxJet (D'.jet F) t ∈ admissibleJets D'.frame (massConstant n * D'.second.det) ε := by
  rw [D'.second_det hu hh, ← D.second_det hu hh, admissibleJets_iff hγ]
  obtain ⟨ha,hb⟩ := (admissibleJets_iff hγ).mp hs
  have he : jetLength (relaxJet (D'.jet F) t).1 = jetLength (relaxJet (D.jet F) t).1 := by
    change jetLength (D'.first F) = jetLength (D.first F)
    rw [jetLength, D'.first_norm_eq D, jetLength]
  have hU := D.transition_orthogonal D' hu hh
  constructor
  · rw [mem_Γ_iff_no_positive_root le_rfl] at ha ⊢
    intro d hd
    have h := ha d hd
    rw [← matrixPolynomial_conjugate _ hU, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.mul_one, Matrix.smul_mul, mul_eq_one_comm.mp hU] at h
    simpa only [jetPair, he, D.relaxed_conjugate D' hu hh hf] using h
  simpa only [jetDensity, matrixForm, jetPair, he, D.relaxed_conjugate D' hu hh hf,
    matrixPolynomial_conjugate _ hU] using hb

variable {Z : Space (n+1) →L[ℝ] Space (n+1)}

include hu in
theorem slice_test (x : Sphere n) (D : Frame u x.val) (a : ℝ) (q : Space (n+1))
    (hz : ∀ v w, ⟪Z v,w⟫ = ⟪Z w,v⟫) :
    D.jet (extension u (hu.slice (quadraticTest x.val a q Z)
      (fun _ => (quadraticTest_smooth _ _ _ _).contDiffAt))) = D.sliceJet a q Z := by
  have he := slice_jet hu x D zero_lt_one (H := quadraticTest x.val a q Z)
    (fun _ => (quadraticTest_smooth _ _ _ _).contDiffAt)
    (s := hu.slice (quadraticTest x.val a q Z)
      (fun _ => (quadraticTest_smooth _ _ _ _).contDiffAt)) (fun z => by
        change quadraticTest x.val a q Z z.val / _ = _
        simp only [scaleTwo,one_pow,inv_one,one_smul,one_mul])
  simpa only [scaleTwo,one_pow,inv_one,one_mul,one_smul,quadraticTest_at,
    gradient_quadraticTest hz,sub_self,map_zero,add_zero,hessian_quadraticTest hz] using he

include hu in
theorem slice_change (x : Sphere n) (D D' : Frame u x.val) {a ε t : ℝ} {q : Space (n+1)}
    (hz : ∀ v w, ⟪Z v,w⟫ = ⟪Z w,v⟫)
    (hγ : 0 < massConstant n * D.second.det)
    (ha : relaxJet (D.sliceJet a q Z) t ∈ admissibleJets D.frame (massConstant n * D.second.det) ε) :
    relaxJet (D'.sliceJet a q Z) t ∈ admissibleJets D'.frame (massConstant n * D'.second.det) ε := by
  rw [← D.slice_test hu x a q hz] at ha
  rw [← D'.slice_test hu x a q hz]
  exact D.admissible_change D' hu (norm_eq_of_mem_sphere x) (hu.slice_smooth _) hγ ha

end Frame
end StrictSupport
end KneserPoulsen
