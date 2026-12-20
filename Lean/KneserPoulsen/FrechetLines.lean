module

public import KneserPoulsen.ContinuousLines

/-!
Continuous directional derivatives on an open subset of a finite-dimensional space.
-/

@[expose] public section
noncomputable section
open Set Filter 
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}


namespace ContinuousLines

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : E → ℝ} {A : E → E → ℝ} {U : Set E} {x : E} {t : ℝ}

variable (ho : IsOpen U) (hd : ∀ x ∈ U, ∀ v : E,
  HasDerivAt (fun t : ℝ => F (x+t • v)) (A x v) 0)
  (hc : ∀ v : E, ContinuousOn (fun x => A x v) U)

include ho hd

theorem frechet {L : E → E →L[ℝ] ℝ} (hL : ∀ x ∈ U, ∀ v, L x v = A x v)
    (hL' : ContinuousOn L U) (hx : x ∈ U) : HasFDerivAt F (L x) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro c hpos
  have he : ∀ᶠ y in 𝓝 x, y ∈ U ∧ ‖L y-L x‖ < c :=
    (ho.eventually_mem hx).and (by
      simp_rw [← dist_eq_norm]
      exact ((hL' x hx).continuousAt (ho.mem_nhds hx)).eventually (Metric.ball_mem_nhds _ hpos))
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff.mp he
  filter_upwards [Metric.ball_mem_nhds (0:E) hr] with v hv
  have hh (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) := hr' (y := x+t • v) (by
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt
      (by simpa [Metric.mem_ball] using hv))
  obtain ⟨t,ht,ht'⟩ := mean hd v (fun t ht => (hh t ht).1)
  obtain ⟨hm,hn⟩ := hh _ (Ioo_subset_Icc_self ht)
  rw [← ht',← hL _ hm]
  exact ((L (x+t • v) - L x).le_opNorm v).trans (mul_le_mul_of_nonneg_right hn.le (norm_nonneg _))

variable [FiniteDimensional ℝ E]

include hc

theorem regular : ContDiffOn ℝ 1 F U ∧ ∀ x ∈ U, ∀ v, fderiv ℝ F x v = A x v := by
  classical
  have h (x : E) : ∃ L : E →L[ℝ] ℝ, x ∈ U → ∀ v, L v = A x v := by
    by_cases hx : x ∈ U
    · let L : E →ₗ[ℝ] ℝ :=
        { toFun := A x
          map_add' := add ho hd hc hx
          map_smul' := fun a v => scale hd hx v a }
      exact ⟨L.toContinuousLinearMap,fun _ _ => rfl⟩
    exact ⟨0,fun h' => (hx h').elim⟩
  choose L hL using h
  have h' : ContinuousOn L U := continuousOn_clm_apply.mpr fun v =>
    (hc v).congr fun x hx => hL x hx v
  have he (x) (hx : x ∈ U) := frechet ho hd hL h' hx
  have hf : EqOn (fderiv ℝ F) L U := fun x hx => (he _ hx).fderiv
  refine ⟨?_,fun x hx v => by rw [hf hx,hL _ hx]⟩
  rw [show (1 : WithTop ℕ∞) = 0+1 by simp,contDiffOn_succ_iff_fderiv_of_isOpen ho,
    contDiffOn_zero]
  exact ⟨fun x hx => (he x hx).differentiableAt.differentiableWithinAt,
    fun h => by simp at h,h'.congr hf⟩

theorem twice {B : E → E → E → ℝ}
    (hd' : ∀ x ∈ U, ∀ v w, HasDerivAt (fun t : ℝ => A (x+t • v) w) (B x v w) 0)
    (hc' : ∀ v w, ContinuousOn (fun x => B x v w) U) :
    ContDiffOn ℝ 2 F U ∧ ∀ x ∈ U, (∀ v, fderiv ℝ F x v = A x v) ∧
      ∀ v w, fderiv ℝ (fderiv ℝ F) x v w = B x v w := by
  obtain ⟨hF,h₁⟩ := regular ho hd hc
  have hA (w : E) := regular (F := fun x => A x w) (A := fun x v => B x v w)
    ho (fun x hx v => hd' x hx v w) (fun v => hc' v w)
  have h₂ : ContDiffOn ℝ 2 F U := by
    rw [show (2 : WithTop ℕ∞) = 1+1 by norm_num,contDiffOn_succ_iff_fderiv_of_isOpen ho,
      contDiffOn_clm_apply]
    exact ⟨hF.differentiableOn one_ne_zero,fun h => by simp at h,fun w =>
      (hA w).1.congr fun x hx => h₁ x hx w⟩
  refine ⟨h₂,fun x hx => ⟨h₁ x hx,fun v w => ?_⟩⟩
  have hf := (h₂.contDiffAt (ho.mem_nhds hx)).fderiv_right
    (m := 1) (by norm_num)
  have he : (fun y => fderiv ℝ F y w) =ᶠ[𝓝 x] (fun y => A y w) :=
    (ho.eventually_mem hx).mono fun y hy => h₁ y hy w
  have hh := ((hf.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
    (hasFDerivAt_const w x)).congr_of_eventuallyEq he.symm
  have ha := (hA w).2 x hx v
  rw [hh.fderiv] at ha
  simpa using ha

end ContinuousLines
end KneserPoulsen
