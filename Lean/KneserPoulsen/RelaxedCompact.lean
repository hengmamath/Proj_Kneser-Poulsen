module

public import KneserPoulsen.RelaxedTranslation

/-!
Uniform first derivative estimates and compactness on bounded parts of the relaxed classes.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology ContDiff Matrix.Norms.L2Operator

namespace KneserPoulsen

open Garding Matrix

variable {n : ℕ} {γ ε d t : ℝ}

namespace SmoothShifts

variable (P : SmoothShifts n) {s w : C(Sphere n, ℝ)}

open Metric

theorem relaxed_first (hf : P.RegularFrames) (hb : P.FirstBound)
    (hε : 0 ≤ ε) (t M : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ f ∈ P.relaxedSmooth ε t, ‖f‖ ≤ M → ∀ x, ‖(P.jet f x).1‖ ≤ K := by
  obtain ⟨r,hr,he⟩ := P.relaxed_restore hf hε t
  refine ⟨|M|+2*r*‖P.z‖+1,by positivity,?_⟩
  intro f h hM x
  have h' := hb.bound _ (he f h) x
  rw [P.shift_jet _ h.1 _ hr.le, Prod.fst_add, Prod.smul_fst] at h'
  have he' := (norm_add_le f (r • P.z))
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr] at he'
  have hk := norm_sub_le ((P.jet f x).1 + r • (P.jet P.z x).1) (r • (P.jet P.z x).1)
  rw [add_sub_cancel_right, norm_smul,Real.norm_eq_abs,abs_of_pos hr] at hk
  linarith [mul_le_mul_of_nonneg_left (hb.bound _ P.z_mem x) hr.le, le_abs_self M]

theorem relaxed_compact (hf : P.RegularFrames)
    (hc : ∀ M : ℝ, IsCompact (closure P.admissible ∩ closedBall 0 M))
    (hε : 0 ≤ ε) (t : ℝ) (f : C(Sphere n, ℝ)) (M : ℝ) :
    IsCompact (P.relaxedClass ε t ∩ closedBall f M) := by
  obtain ⟨r,_,he⟩ := P.relaxed_translated hf hε t
  have hd : Continuous (fun w : C(Sphere n, ℝ) => w - r • P.z) :=
    continuous_id.sub continuous_const
  refine ((hc (M+‖f‖+‖r • P.z‖)).image hd).of_isClosed_subset
    ((P.relaxedClass_closed _ _).inter isClosed_closedBall) ?_
  intro w hw
  refine ⟨w+r • P.z,⟨he hw.1,?_⟩,add_sub_cancel_right _ _⟩
  rw [mem_closedBall,dist_zero_right]
  apply (norm_add_le _ _).trans
  have hm : ‖w-f‖ ≤ M := by simpa [mem_closedBall,dist_eq_norm] using hw.2
  have h := norm_add_le (w-f) f
  rw [sub_add_cancel] at h
  exact add_le_add_left (h.trans (add_le_add_left hm _)) _

end SmoothShifts

open NormedSpace InnerProductSpace Hyperbolic Radial Flat Metric

namespace StrictSupport

variable {u : Space (n+1) → ℝ} {p : Space (n+1)}
variable (hu : StrictSupport u) (hp : ‖p‖ < 1) (hg : Separated u p) (hn : 2 ≤ n)
  {s : C(Sphere n, ℝ)}


theorem regular_frames : (hu.model hp hg hn).RegularFrames := by
  let := FrameSpace.compact hu
  let F : FrameSpace u → Matrix (Fin n) (Fin n) ℝ × ℝ :=
    fun a => (a.D.frame, massConstant n * a.D.second.det)
  have hc : Continuous F := (FrameSpace.continuous_frame hu).prodMk
    (continuous_const.mul (FrameSpace.continuous_second hu).matrix_det)
  refine ⟨range F,isCompact_range hc,?_,fun x => ⟨⟨x, hu.basisAt x⟩,rfl⟩⟩
  rintro _ ⟨a,rfl⟩
  have h := norm_eq_of_mem_sphere a.x
  exact ⟨a.D.frame_unit hu h, mul_pos (massConstant_pos (by omega)) (a.D.second_pos hu h).det_pos⟩

theorem relaxed_compact (hε : 0 ≤ ε) (t : ℝ) (f : C(Sphere n, ℝ)) (M : ℝ) :
    IsCompact ((hu.model hp hg hn).relaxedClass ε t ∩ closedBall f M) :=
  (hu.model hp hg hn).relaxed_compact (hu.regular_frames hp hg hn)
    (hu.bounded_compact hp hg hn) hε t f M

end StrictSupport
end KneserPoulsen
