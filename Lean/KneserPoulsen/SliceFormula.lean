module

public import KneserPoulsen.AmbientJet

/-!
The ambient formulas agree with the geometric jet, at any positive radius.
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

open scoped Matrix.Norms.L2Operator
open Garding
variable {a ρ t : ℝ} {q : Space (n+1)}
    {Z : Space (n+1) →L[ℝ] Space (n+1)}

variable {H F : Space (n+1) → ℝ} {s : C(Sphere n,ℝ)}
  (hu : StrictSupport u) (hh : ‖θ‖ = 1)
include hu hh

theorem restrict_jet (hd : ContDiffAt ℝ ∞ H θ)
    (hf : SmoothOne (restrictOne H)) :
    D.jet (restrictOne H) = D.sliceJet (H θ) (gradient H θ) (fderiv ℝ (gradient H) θ) := by
  have hn := norm_pos_iff.mp (zero_lt_one.trans_eq hh.symm)
  have he := normalize_eq_self_of_norm_eq_one hh
  have hg := gradient_restrictOne (H := H) hn (by rw [he]; exact hd.differentiableAt (by simp))
  rw [he] at hg
  have hm : D.heightForm (restrictOne H) =
      D.sliceForm (H θ) (gradient H θ) (fderiv ℝ (gradient H) θ) := by
    ext i j
    rw [heightForm,of_apply,hu.W_symmetric hn hf,hu.W_formula hn hf,
      hessian_restrictOne hh hd (D.tangent hh j) (D.tangent hh i),liftTime,hg]
    simp only [sliceForm,offsetMatrix,tangentMatrix,sliceGradient,Matrix.smul_apply,
      Matrix.add_apply,of_apply,ContinuousLinearMap.id_apply,smul_eq_mul]
    ring
  rw [jet,hm,sliceJet,first,hg]
  rfl

omit hh in
theorem slice_jet (x : Sphere n) (D : Frame u x.val) (hρ : 0 < ρ)
    (hd : ∀ x : Sphere n, ContDiffAt ℝ ∞ H (ρ • x.val))
    (he : ∀ x : Sphere n, s x = scaleTwo ρ H x.val / r u x.val) :
    D.jet (extension u s) = D.sliceJet (scaleTwo ρ H x.val)
      (ρ⁻¹ • gradient H (ρ • x.val)) (fderiv ℝ (gradient H) (ρ • x.val)) := by
  have hf : SmoothOne (extension u s) := by
    have hs : s = hu.slice (scaleTwo ρ H) (fun z => smooth_scaleTwo (hd z)) :=
      ContinuousMap.ext he
    rw [hs]
    exact hu.slice_smooth _
  rw [hu.extension_slice he] at hf ⊢
  rw [D.restrict_jet hu (norm_eq_of_mem_sphere x) (smooth_scaleTwo (hd x)) hf,
    hessian_scaleTwo hρ (hd x),gradient_scaleTwo hρ ((hd x).differentiableAt (by simp))]

omit hh in
theorem liftTwo_jet (x : Sphere n) (D : Frame u x.val) (hρ : 0 < ρ) (hs : s ∈ heights u) :
    D.jet (extension u s) = D.sliceJet (r u x.val * s x)
      (ρ⁻¹ • gradient (liftTwo u s) (ρ • x.val))
      (fderiv ℝ (gradient (liftTwo u s)) (ρ • x.val)) := by
  have ha (z : Sphere n) : scaleTwo ρ (liftTwo u s) z.val = r u z.val * s z := by
    rw [scaleTwo,hu.liftTwo_unit hρ, inv_mul_cancel_left₀ (pow_ne_zero _ hρ.ne')]
  rw [← ha]
  exact slice_jet hu x D hρ (fun z => liftTwo_smooth hs
    (smul_ne_zero hρ.ne' (ne_zero_of_mem_unit_sphere z))) (fun z => by
      rw [ha,mul_div_cancel_left₀ _ (hu.r_pos (ne_zero_of_mem_unit_sphere z)).ne'])

end Frame
end StrictSupport
end KneserPoulsen
