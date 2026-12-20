module

public import KneserPoulsen.ObserverKernel

/-!
The kernel at a fixed base point has first jet (1,0) and the prescribed metric second form.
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

variable (hp : ‖p‖ < 1) (hg : Separated u p) (hn : 2 ≤ n)

include hp hg hn in
theorem kernel_mem (x : Sphere n) : kernel e a Q x ∈ heights u := by
  let M := hu.model hp hg hn
  have hl := hu.model_linear hp hg hn
  exact M.add_smooth hl (M.smul_smooth hl ho.smooth _) (M.smooth_sum hl fun i _ =>
    M.smul_smooth hl (ho.component_mem (e i)) _)

include hp hg hn in
theorem kernel_first (x : Sphere n) (D : Frame u x.val) :
    D.first (extension u (kernel e a Q x)) = EuclideanSpace.single 0 1 := by
  let M := hu.model hp hg hn
  have hl := hu.model_linear hp hg hn
  have hθ := ne_zero_of_mem_unit_sphere x
  obtain ⟨L,hL⟩ := M.linear_agree hl (fun k => D.first (extension u k))
    (by intro k hk l hl' t; rw [extension_line]; exact D.first_line hk hl' hθ t)
  rw [← hL _ (ho.kernel_mem e hp hg hn x),ho.kernel_centered,map_sub,map_add,map_sum,
    hL _ hu.one_mem,hu.first_one,hL _ (hu.square_mem ho.smooth x),hu.square_first ho.smooth]
  have he (i) : L (centeredSquare (component Q (e i)) x) = 0 := by
    rw [hL _ (hu.square_mem (ho.component_mem _) _),hu.square_first (ho.component_mem _)]
  simp only [he,Finset.sum_const_zero,add_zero,sub_zero]

include hp hg hn in
theorem kernel_form (x : Sphere n) (v : Space (n+1)) :
    W u (extension u (kernel e a Q x)) x.val v v =
      g u x.val v v + (fderiv ℝ (quotient u a) x.val v)^2 -
        ∑ i, (fderiv ℝ (quotient u (component Q (e i))) x.val v)^2 := by
  let M := hu.model hp hg hn
  have hl := hu.model_linear hp hg hn
  have hθ := ne_zero_of_mem_unit_sphere x
  obtain ⟨L,hL⟩ := M.linear_agree hl (fun k => W u (extension u k) x.val v v)
    (by intro k hk l hl' t; rw [extension_line]; exact W_line hk hl' hθ hu t v v)
  rw [← hL _ (ho.kernel_mem e hp hg hn x),ho.kernel_centered,map_sub,map_add,map_sum,
    hL _ hu.one_mem,extension_one,hu.W_r hθ,hL _ (hu.square_mem ho.smooth x),hu.W_square ho.smooth]
  have he (i) : L (centeredSquare (component Q (e i)) x) =
      (fderiv ℝ (quotient u (component Q (e i))) x.val v)^2 := by
    rw [hL _ (hu.square_mem (ho.component_mem _) _),hu.W_square (ho.component_mem _)]
  simp_rw [he]

include hp hg hn in
theorem kernel_metric (x : Sphere n) {v : Space (n+1)} (hv : ⟪x.val,v⟫ = 0) :
    let M := hu.model hp hg hn
    0 ≤ W u (extension u (kernel e a Q x)) x.val v v +
      (δ*M.ratio x*(1+a x^2))*II u x.val v v := by
  obtain ⟨G,hG⟩ := ho.center
  have hi := (hG x).2.2 v hv
  have he : ∑ i, (fderiv ℝ (quotient u (component Q (e i))) x.val v)^2 =
      ‖fderiv ℝ G x.val v‖^2 := by
    simp_rw [ho.component_derivative (fun y => (hG y).2.1) x (hG x).1 hv,neg_sq,sq]
    rw [← sq ‖fderiv ℝ G x.val v‖,← real_inner_self_eq_norm_sq]
    simpa only [real_inner_comm (fderiv ℝ G x.val v)] using
      e.sum_inner_mul_inner (fderiv ℝ G x.val v) (fderiv ℝ G x.val v)
  intro M
  have hr : M.ratio x = z u (timeAxis p) x.val / L u (timeAxis p) x.val := by
    change z u (timeAxis p) x.val / jetLength ((hu.basisAt x).first
      (extension u (hu.ambientHeight (timeAxis p)))) = _
    rw [hu.extension_ambient,(hu.basisAt x).ambient_length hu (ne_zero_of_mem_unit_sphere x)]
  rw [ho.kernel_form e hp hg hn,he,hr]
  linarith

end ObserverGeometry
end StrictSupport
end KneserPoulsen
