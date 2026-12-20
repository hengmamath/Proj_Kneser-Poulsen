module

public import KneserPoulsen.ProjectedControl

/-!
A local section through any prescribed frame, built from two orthogonal reflections.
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

namespace FrameSpace

open scoped MatrixOrder Matrix.Norms.L2Operator
open Garding

variable {a t ε ρ : ℝ} {q : Space (n+1)} {Z : Space (n+1) →L[ℝ] Space (n+1)}
  {C M : Matrix (Fin n) (Fin n) ℝ} {V : Fin n → Space (n+1)}

variable (hu : StrictSupport u) (F : FrameSpace u)

def reflector (F : FrameSpace u) (x : Sphere n) :=
  (ℝ ∙ (-axis u F.x.val - axis u x.val))ᗮ.reflection

include hu in
theorem reflector_axis (x : Sphere n) : F.reflector x (-axis u F.x.val) = axis u x.val :=
  Submodule.reflection_sub (by
    rw [norm_neg,hu.axis_unit (ne_zero_of_mem_unit_sphere F.x),
      hu.axis_unit (ne_zero_of_mem_unit_sphere x)])

def nearby (hu : StrictSupport u) (F : FrameSpace u) (x : Sphere n) : FrameSpace u where
  x := x
  D := {
    basis := F.D.basis.map ((F.reflector F.x).symm.trans (F.reflector x))
    first_vector := by
      rw [OrthonormalBasis.map_apply,F.D.first_vector,LinearIsometryEquiv.trans_apply,
        show (F.reflector F.x).symm (axis u F.x.val) = -axis u F.x.val from
          (F.reflector F.x).symm_apply_eq.mpr (F.reflector_axis hu _).symm,
        F.reflector_axis hu x]
  }

include hu

theorem reflector_tendsto (v : Space (n+1)) :
    Tendsto (fun x => F.reflector x v) (𝓝 F.x) (𝓝 (F.reflector F.x v)) := by
  let g := fun x : Sphere n => -axis u F.x.val - axis u x.val
  have h : Continuous g := continuous_const.sub hu.axis_continuous
  have hne : g F.x ≠ 0 := by
    have hn : axis u F.x.val ≠ 0 := norm_pos_iff.mp
      (zero_lt_one.trans_eq (hu.axis_unit (ne_zero_of_mem_unit_sphere _)).symm)
    rw [show g F.x = -((2:ℝ) • axis u F.x.val) by unfold g; module]
    exact neg_ne_zero.mpr (smul_ne_zero (by norm_num) hn)
  have hc : ContinuousAt (fun x => ⟪g x,v⟫ / ‖g x‖^2) F.x :=
    (h.inner continuous_const).continuousAt.div (h.norm.pow 2).continuousAt
      (pow_ne_zero _ (norm_ne_zero_iff.mpr hne))
  simp only [reflector,Submodule.reflection_orthogonal_apply,Submodule.reflection_singleton_apply,
    RCLike.ofReal_real_eq_id,id_eq]
  exact (((hc.smul h.continuousAt).const_smul (2:ℕ)).sub continuousAt_const).neg.tendsto

theorem nearby_tendsto : Tendsto (nearby hu F) (𝓝 F.x) (𝓝 F) := by
  rw [inducing.tendsto_nhds_iff]
  refine tendsto_id.prodMk_nhds (tendsto_pi_nhds.mpr fun i => tendsto_subtype_rng.mpr ?_)
  have he := F.reflector_tendsto hu ((F.reflector F.x).symm (F.D.basis i))
  rw [LinearIsometryEquiv.apply_symm_apply] at he
  exact he

end FrameSpace
end StrictSupport
end KneserPoulsen
