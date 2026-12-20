module

public import KneserPoulsen.RoundCost

/-!
§10.3. From a flat representative on the sphere to a flat homogeneous deficit

We only need the first two derivatives of the smooth representative at
a zero. Normalization is smooth in an ambient neighborhood of the point.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace RegularSupport

variable {x : E} {u : E → ℝ}

private theorem local_diff {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → G}
    (h : ContDiffAt ℝ ∞ f x) : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y := by
  have h₁ : ContDiffAt ℝ 1 f x := h.of_le (by simp)
  exact (h₁.eventually (by simp)).mono fun y hy => hy.differentiableAt one_ne_zero

private theorem flat_comp {g : E → ℝ} {f : E → E} (hg : ContDiff ℝ ∞ g)
    (hf : ContDiffAt ℝ ∞ f x) (h₁ : fderiv ℝ g (f x) = 0)
    (h₂ : fderiv ℝ (fderiv ℝ g) (f x) = 0) :
    fderiv ℝ (g ∘ f) x = 0 ∧ fderiv ℝ (fderiv ℝ (g ∘ f)) x = 0 := by
  have he : fderiv ℝ (g ∘ f) =ᶠ[𝓝 x] fun y => (fderiv ℝ g (f y)).comp (fderiv ℝ f y) :=
    (local_diff hf).mono fun y hy => fderiv_comp y (hg.differentiable (by simp) _) hy
  have hd := (((hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp) _).hasFDerivAt.comp x
    (hf.differentiableAt (by simp)).hasFDerivAt).clm_comp
      ((hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  simp only [Function.comp_apply] at hd
  rw [he.eq_of_nhds, he.fderiv_eq, hd.fderiv]
  simp [h₁, h₂]

private theorem flat_mul {f g : E → ℝ} (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x)
    (h₀ : g x = 0) (h₁ : fderiv ℝ g x = 0) (h₂ : fderiv ℝ (fderiv ℝ g) x = 0) :
    fderiv ℝ (f * g) x = 0 ∧ fderiv ℝ (fderiv ℝ (f * g)) x = 0 := by
  have he : fderiv ℝ (f * g) =ᶠ[𝓝 x] f • fderiv ℝ g + g • fderiv ℝ f := by
    filter_upwards [local_diff hf, local_diff hg] with y hy hy'
    exact (hy.hasFDerivAt.mul hy'.hasFDerivAt).fderiv
  have h := ((hf.differentiableAt (by simp)).hasFDerivAt.smul
    ((hg.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt).add
      ((hg.differentiableAt (by simp)).hasFDerivAt.smul
        ((hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt)
  rw [he.eq_of_nhds, he.fderiv_eq, h.fderiv]
  simp [h₀,h₁,h₂]

def deficit (u : E → ℝ) (y : E) := ‖y‖ - u y

theorem flat_deficit (hu : RegularSupport u) (hx : ‖x‖ = 1) (h : u x = 1) :
    fderiv ℝ (deficit u) x = 0 ∧ fderiv ℝ (fderiv ℝ (deficit u)) x = 0 := by
  obtain ⟨g,hg,he,hflat⟩ := hu.flat
  have hn := norm_pos_iff.mp (zero_lt_one.trans_eq hx.symm)
  have hr : ContDiffAt ℝ ∞ norm x := contDiffAt_norm ℝ hn
  have hd : ContDiffAt ℝ ∞ NormedSpace.normalize x :=
    (hr.inv (norm_ne_zero_iff.mpr hn)).smul contDiffAt_id
  have heq : deficit u =ᶠ[𝓝 x] norm * (g ∘ normalize) := by
    filter_upwards [eventually_ne_nhds hn] with y hy
    have ha := hu.homogeneous (norm_nonneg y) (normalize y)
    rw [norm_smul_normalize] at ha
    rw [deficit, Pi.mul_apply, Function.comp_apply, he _ (norm_normalize hy), ha, mul_sub, mul_one]
  have h₀ : (g ∘ normalize) x = 0 := by simp [normalize_eq_self_of_norm_eq_one hx, he x hx, h]
  have h₁ : fderiv ℝ g (normalize x) = 0 := by
    apply norm_eq_zero.mp
    rw [normalize_eq_self_of_norm_eq_one hx, ← norm_iteratedFDeriv_one,
      hflat x hx h, norm_zero]
  have h₂ : fderiv ℝ (fderiv ℝ g) (normalize x) = 0 := by
    rw [normalize_eq_self_of_norm_eq_one hx]
    ext v w
    have ha := iteratedFDeriv_two_apply (𝕜 := ℝ) g x ![v,w]
    rw [hflat x hx h] at ha
    exact ha.symm
  obtain ⟨ha,hb⟩ := flat_comp hg hd h₁ h₂
  rw [heq.fderiv_eq, heq.fderiv.fderiv_eq]
  exact flat_mul hr (hg.contDiffAt.comp x hd) h₀ ha hb

end RegularSupport
end KneserPoulsen
