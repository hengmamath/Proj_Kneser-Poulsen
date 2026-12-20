module

public import KneserPoulsen.CenteredSquare

/-!
Tangential derivatives of the center coordinates and the diagonal expansion of the kernel.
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

open Observer

variable {hu : StrictSupport u} {a s : C(Sphere n, ℝ)} {Q : C(Sphere n, Space (n+1))}
  {β δ : ℝ}

namespace ObserverGeometry

variable (ho : hu.ObserverGeometry p a Q β δ)
  (e : OrthonormalBasis (Fin (n+1)) ℝ (Space (n+1)))

include ho

theorem component_mem (y : Space (n+1)) : component Q y ∈ heights u := by
  obtain ⟨G,hG⟩ := ho.center
  refine hu.smooth_restriction (f := fun z => -⟪y,G z⟫)
    (fun x => (contDiffAt_const.inner ℝ (hG x).1).neg) ?_
  exact fun x => by rw [component_apply,(hG x).2.1]

theorem component_derivative {G : Space (n+1) → Space (n+1)}
    (hg : ∀ x : Sphere n, G x.val = Q x) (x : Sphere n)
    (hd : ContDiffAt ℝ ∞ G x.val) {v : Space (n+1)} (hv : ⟪x.val,v⟫ = 0)
    (y : Space (n+1)) :
    fderiv ℝ (quotient u (component Q y)) x.val v = -⟪y,fderiv ℝ G x.val v⟫ := by
  obtain ⟨c,hc,hc'⟩ := Lift.tangent_path x hv
  have h₁ := ((hu.quotient_smooth (ho.component_mem y) (ne_zero_of_mem_unit_sphere x)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hc' (by rw [hc])
  have h₂ := (hd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hc' (by rw [hc])
  have h₃ := ((innerSL ℝ y).hasFDerivAt.comp_hasDerivAt 0 h₂).neg
  apply h₁.unique
  apply h₃.congr_of_eventuallyEq
  exact Eventually.of_forall fun t => by
    simp [Function.comp_apply,hu.quotient_unit,hg,component_apply]

omit ho in
theorem component_product (Q : C(Sphere n, Space (n+1))) (x y : Sphere n) :
    ∑ i, component Q (e i) x * component Q (e i) y = ⟪Q x,Q y⟫ := by
  simp only [component_apply,neg_mul_neg]
  simp_rw [real_inner_comm (Q x) _]
  exact e.sum_inner_mul_inner _ _

omit ho in
def kernel (a : C(Sphere n, ℝ)) (Q : C(Sphere n, Space (n+1))) (x : Sphere n) :=
  -(a x) • a + ∑ i, (component Q (e i) x) • component Q (e i)

theorem kernel_centered (x : Sphere n) :
    kernel e a Q x = 1 + centeredSquare a x - ∑ i, centeredSquare (component Q (e i)) x := by
  ext y
  simp only [kernel,_root_.add_apply,_root_.sum_apply,_root_.sub_apply,_root_.smul_apply,
    _root_.one_apply,smul_eq_mul,centeredSquare,ContinuousMap.coe_mk,halfSquare,sub_sq]
  rw [← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  simp_rw [sq (component Q _ _),mul_assoc (2:ℝ),← Finset.mul_sum,component_product,
    real_inner_self_eq_norm_sq,ho.norm]
  rw [real_inner_comm (Q y)]
  ring

end ObserverGeometry
end StrictSupport
end KneserPoulsen
