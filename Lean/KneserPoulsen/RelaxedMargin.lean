module

public import KneserPoulsen.RelaxedCompact

/-!
The geometric time height is a uniform strict barrier. Mixing it with any competitor preserves a quantitative margin.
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

variable (hu : StrictSupport u) (hp : ‖p‖ < 1) (hg : Separated u p) (hn : 2 ≤ n)
  {s : C(Sphere n, ℝ)}


open scoped Matrix.Norms.L2Operator
open Garding


theorem z_margin {ε : ℝ} (hε : 0 ≤ ε)
    (he : ε < (hu.model hp hg hn).minDensity (hu.model hp hg hn).z) :
    let M := hu.model hp hg hn
    ∃ η : ℝ, 0 < η ∧ M.z ∈ M.relaxedSmooth ε (-η) := by
  let M := hu.model hp hg hn
  let := FrameSpace.compact hu
  let F := extension u M.z
  have hf : SmoothOne F := M.z_smooth
  let γ := fun a : FrameSpace u => massConstant n * a.D.second.det
  have hg' (a : FrameSpace u) : 0 < γ a := mul_pos (massConstant_pos (by omega))
    (a.D.second_pos hu (norm_eq_of_mem_sphere a.x)).det_pos
  have hs (a : FrameSpace u) :
      a.D.jet F ∈ strictJets a.D.frame (γ a) ε := by
    have hz := norm_eq_of_mem_sphere a.x
    have ha : jetMatrix a.D.frame (a.D.jet F) =
        jetLength (a.D.jet F).1 • (identityDirection n).1 := by
      change jetMatrix _ (a.D.jet (extension u (hu.ambientHeight _))) =
        jetLength (a.D.jet (extension u (hu.ambientHeight _))).1 • _
      rw [hu.extension_ambient]
      exact a.D.jet_ambient hu hz _
    refine (strictJets_iff (hg' a) hε).mpr ⟨
      ((strictJets_iff (hg' a) le_rfl).mp (ambient_strict hn _ ha)).1,?_⟩
    exact (he.trans_le ((M.strictClass_floor M.z_strict).2 a.x)).trans_eq
      (a.D.density_eq (hu.basisAt a.x) hu hz hf)
  have hc : Continuous γ := continuous_const.mul (FrameSpace.continuous_second hu).matrix_det
  have hj := FrameSpace.continuous_jet hu hf
  obtain ⟨η,hη,hh⟩ := uniform_control_margin hn isCompact_univ
    (FrameSpace.continuous_frame hu).continuousOn hc.continuousOn
    (continuousOn_const (c := ε)) hj.fst.continuousOn hj.snd.continuousOn
    (continuousOn_const (c := (0:ℝ)))
    (fun a _ => a.D.frame_unit hu (norm_eq_of_mem_sphere a.x)) (fun a _ => hg' a)
    (fun _ _ => hε) (fun a _ => by simpa using hs a)
  refine ⟨η,hη,M.z_smooth,fun x => (relaxJet_control hn
    (hu.model_frame_unit hp hg hn x) (M.factor x) hε).mpr ?_⟩
  intro C hC
  simpa only [sub_zero,sub_neg_eq_add] using! hh ⟨x,hu.basisAt x⟩ (mem_univ _) C hC

theorem mixed_margin {ε r : ℝ} (hε : 0 ≤ ε)
    (he : ε < (hu.model hp hg hn).minDensity (hu.model hp hg hn).z)
    (hs : s ∈ (hu.model hp hg hn).closedClass ε) (hr : r ∈ Ioo (0:ℝ) 1) :
    let M := hu.model hp hg hn
    ∃ η : ℝ, 0 < η ∧ (1-r) • s + r • M.z ∈ M.relaxedClass ε (-η) := by
  let M := hu.model hp hg hn
  obtain ⟨η,hη,hz⟩ := hu.z_margin hp hg hn hε he
  have hs' : s ∈ M.relaxedClass ε 0 := by rw [M.relaxedClass_zero]; exact hs
  have h := M.relaxedClass_mix (hu.model_linear hp hg hn) hε hs'
    (show M.z ∈ M.relaxedClass ε (-η) from subset_closure hz) (sub_nonneg.mpr hr.2.le)
    hr.1.le (sub_add_cancel 1 r)
  exact ⟨r*η,mul_pos hr.1 hη,by simpa only [mul_zero,zero_add,mul_neg] using h⟩

end StrictSupport
end KneserPoulsen
