module

public import KneserPoulsen.RelaxedParameters
public import KneserPoulsen.SmoothPositive

/-!
The jet of a convex scalar composition is its tangent affine combination plus a positive semidefinite Hessian.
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

open scoped Matrix.Norms.L2Operator
open Garding


variable (hu : StrictSupport u) {s : C(Sphere n, ℝ)} {φ : ℝ → ℝ}

def scalarHeight (hφ : ContDiff ℝ ∞ φ) (s : C(Sphere n, ℝ)) : C(Sphere n, ℝ) :=
  ⟨fun x => φ (s x),hφ.continuous.comp s.continuous⟩

include hu

theorem scalar_extension (hφ : ContDiff ℝ ∞ φ) (hs : s ∈ heights u) :
    extension u (scalarHeight hφ s) = composeHeight u (extension u s) φ := by
  apply hu.extension_unique (hu.compose_smooth hs hφ).homogeneous
  intro y
  change r u y.val * φ (quotient u s y.val) = _
  rw [hu.quotient_unit]
  rfl

theorem scalar_mem (hφ : ContDiff ℝ ∞ φ) (hs : s ∈ heights u) :
    scalarHeight hφ s ∈ heights u := by
  change SmoothOne (extension u _)
  rw [hu.scalar_extension hφ hs]
  exact hu.compose_smooth hs hφ

theorem scalar_first (hφ : ContDiff ℝ ∞ φ) (hs : s ∈ heights u)
    (x : Sphere n) (D : Frame u x.val) :
    D.first (extension u (scalarHeight hφ s)) =
      deriv φ (s x) • D.first (extension u s) +
        (φ (s x)-s x * deriv φ (s x)) • D.first (extension u 1) := by
  have he : extension u s x.val / r u x.val = s x := hu.quotient_unit _ _
  ext i
  rw [hu.scalar_extension hφ hs, extension_one, PiLp.add_apply, PiLp.smul_apply,
    PiLp.smul_apply, D.first_apply, D.first_apply, D.first_apply, ← inner_gradient_left,
    hu.compose_gradient hs hφ (ne_zero_of_mem_unit_sphere x), he, inner_add_left,
    real_inner_smul_left, real_inner_smul_left, inner_gradient_left, inner_gradient_left]
  rfl

theorem scalar_form (hφ : ContDiff ℝ ∞ φ) (hs : s ∈ heights u)
    (x : Sphere n) (D : Frame u x.val) (hpos : 0 ≤ deriv (deriv φ) (s x)) :
    ∃ V : symmetricMatrices n, V.val.PosSemidef ∧
      D.heightForm (extension u (scalarHeight hφ s)) =
        deriv φ (s x) • D.heightForm (extension u s) +
        (φ (s x)-s x * deriv φ (s x)) • D.heightForm (extension u 1) + V.val := by
  let y : Fin n → ℝ := fun i => fderiv ℝ (quotient u s) x.val (D.v i)
  have hp := (posSemidef_vecMulVec_self_star y).smul hpos
  refine ⟨⟨_,Matrix.isHermitian_iff_isSymm.mp hp.isHermitian⟩,hp,?_⟩
  have he : extension u s x.val / r u x.val = s x := hu.quotient_unit _ _
  have hθ := ne_zero_of_mem_unit_sphere x
  rw [hu.scalar_extension hφ hs,extension_one]
  ext i j
  simp only [Frame.heightForm,of_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    hu.W_compose hs hφ hθ,he,hu.W_r hθ,vecMulVec_apply,star_trivial]
  rw [mul_assoc (deriv (deriv φ) (s x))]
  rfl

theorem scalar_jet (hφ : ContDiff ℝ ∞ φ) (hs : s ∈ heights u)
    (x : Sphere n) (D : Frame u x.val) (hpos : 0 ≤ deriv (deriv φ) (s x)) :
    ∃ V : symmetricMatrices n, V.val.PosSemidef ∧
      D.jet (extension u (scalarHeight hφ s)) =
        deriv φ (s x) • D.jet (extension u s) +
        (φ (s x)-s x * deriv φ (s x)) • D.jet (extension u 1) + (0,V) := by
  obtain ⟨V,hV,h⟩ := hu.scalar_form hφ hs x D hpos
  have he := hu.scalar_first hφ hs x D
  refine ⟨V,hV,Prod.ext ?_ ?_⟩
  · rw [Prod.fst_add,show ((0,V) : HeightJet n).1 = 0 from rfl,add_zero]
    exact he
  have hθ := ne_zero_of_mem_unit_sphere x
  rw [← D.hessian_eq hu hθ (hu.scalar_mem hφ hs), ← D.hessian_eq hu hθ hs,
    ← D.hessian_eq hu hθ hu.one_mem] at h
  apply Subtype.ext
  simp only [Prod.snd_add,Prod.smul_snd,Submodule.coe_add,Submodule.coe_smul_of_tower]
  rw [show (D.jet (extension u (scalarHeight hφ s))).1 =
    deriv φ (s x) • (D.jet (extension u s)).1 +
      (φ (s x)-s x * deriv φ (s x)) • (D.jet (extension u 1)).1 from he,
    PiLp.add_apply,PiLp.smul_apply,PiLp.smul_apply,smul_eq_mul,smul_eq_mul] at h
  rw [← add_right_cancel_iff (a :=
    (deriv φ (s x)*(D.jet (extension u s)).1 0 +
    (φ (s x)-s x * deriv φ (s x))*(D.jet (extension u 1)).1 0) •
      (1 : Matrix (Fin n) (Fin n) ℝ))]
  rw [h]
  module

end StrictSupport
end KneserPoulsen
