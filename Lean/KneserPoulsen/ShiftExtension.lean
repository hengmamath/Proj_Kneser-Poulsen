module

public import KneserPoulsen.ShiftLimit

/-!
§5. The extension agrees with smooth values and is continuous on each translate.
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

variable {F : C(Sphere n, ℝ) → ℝ}

theorem extend_smooth (hl : P.LinearHeights) (hF : P.RegularOnShifts F)
    (hs : s ∈ P.smooth) : P.extend F s = F s := by
  obtain ⟨r,_,hr⟩ := P.smooth_eventually_admissible hl hs
  have ha : P.afterShift (fun _ => s) := ⟨r, fun _ => hr⟩
  exact tendsto_nhds_unique (P.extend_limit hl hF s _ ha tendsto_const_nhds) tendsto_const_nhds

theorem extend_shift (hl : P.LinearHeights) (hF : P.RegularOnShifts F)
    {x : ℕ → C(Sphere n, ℝ)} (hx : ∀ i, x i ∈ P.admissible) (ht : Tendsto x atTop (𝓝 s))
    (hw : w ∈ P.smooth) : Tendsto (fun i => F (x i+w)) atTop (𝓝 (P.extend F (s+w))) :=
  P.extend_limit hl hF _ _ (P.afterShift_translate hl hx hw) (ht.add_const w)

theorem extend_tendsto (hl : P.LinearHeights) (hF : P.RegularOnShifts F)
    {x : ℕ → C(Sphere n, ℝ)} (hx : ∀ i, x i ∈ P.admissible) (ht : Tendsto x atTop (𝓝 s)) :
    Tendsto (fun i => F (x i)) atTop (𝓝 (P.extend F s)) :=
  P.extend_limit hl hF _ _ ⟨0, by simpa only [zero_smul,add_zero]⟩ ht

theorem extend_continuous (hl : P.LinearHeights) (hF : P.RegularOnShifts F)
    (hw : w ∈ P.smooth) : ContinuousOn (fun f => P.extend F (f+w)) (closure P.admissible) := by
  apply Metric.continuousOn_iff.mpr
  intro f hf δ hδ
  let R := ‖f‖ + 2
  obtain ⟨η, hη, he⟩ := Metric.uniformContinuousOn_iff.mp (hF _ hw R) _ (half_pos hδ)
  refine ⟨min 1 η, lt_min one_pos hη, ?_⟩
  intro g hg hd
  obtain ⟨x,hx,ht⟩ := mem_closure_iff_seq_limit.mp hg
  obtain ⟨y,hy,hu⟩ := mem_closure_iff_seq_limit.mp hf
  obtain ⟨hd',hd''⟩ := lt_min_iff.mp hd
  have hf' : ‖f‖ < R := by unfold R; linarith
  have hg' : ‖g‖ < R := by
    have h := dist_triangle g f 0
    rw [dist_zero_right, dist_zero_right] at h
    unfold R
    linarith
  refine lt_of_le_of_lt ?_ (half_lt_self hδ)
  refine le_of_tendsto ((P.extend_shift hl hF hx ht hw).dist (P.extend_shift hl hF hy hu hw)) ?_
  filter_upwards [ht.norm.eventually (gt_mem_nhds hg'), hu.norm.eventually (gt_mem_nhds hf'),
    (ht.dist hu).eventually (gt_mem_nhds hd'')] with i h₁ h₂ h₃
  exact (he _ (P.ballClass_iff.mpr ⟨hx _, le_of_lt h₁⟩)
    _ (P.ballClass_iff.mpr ⟨hy _, le_of_lt h₂⟩) h₃).le

theorem extend_backward (hl : P.LinearHeights) (hF : P.RegularOnShifts F) :
    ContinuousOn (fun f => P.extend F (f-P.z)) (closure P.admissible) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using
    P.extend_continuous hl hF (P.smul_smooth hl P.z_smooth (-1))

end SmoothShifts
end KneserPoulsen
