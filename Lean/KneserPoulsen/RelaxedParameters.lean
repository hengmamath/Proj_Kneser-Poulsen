module

public import KneserPoulsen.RelaxedStability

/-!
Relaxation absorbs finite-dimensional trial variations and small increases of the density floor.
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

variable (hf : P.RegularFrames) (hl : P.LinearHeights) (hb : P.FirstBound)

include hf hl hb


theorem stable_direction (hε : 0 ≤ ε) (ht : t < d) (M a : ℝ) (hw : w ∈ P.smooth) :
    ∀ᶠ r : ℝ in 𝓝 0, ∀ s ∈ P.relaxedClass ε t, ‖s‖ ≤ M →
      s + r • (a • s + w) ∈ P.relaxedClass ε d := by
  obtain ⟨ρ,hρ,he⟩ := P.stable_class hf hl hb hε ht M
  obtain ⟨K,hK,hb'⟩ := P.jet_norm_bound hl hw
  have ht₁ : Tendsto (fun r : ℝ => |1+r*a-1|) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun r : ℝ => |1+r*a-1|) by fun_prop).tendsto 0
  have ht₂ : Tendsto (fun r : ℝ => |r| * K) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun r : ℝ => |r| * K) by fun_prop).tendsto 0
  filter_upwards [ht₁.eventually_lt_const hρ,ht₂.eventually_lt_const hρ] with r h₁ h₂ s hs hM
  rw [show s + r • (a • s + w) = (1+r*a) • s + r • w by module]
  refine he _ ε h₁ hε (by simpa) _ (P.smul_smooth hl hw r) (fun x => ?_) _ hs hM
  rw [P.smul_jet hl hw,norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (hb' x) (abs_nonneg _)).trans_lt h₂

theorem stable_add (hε : 0 ≤ ε) (ht : t < d) (M : ℝ) (hw : w ∈ P.smooth) :
    ∀ᶠ r : ℝ in 𝓝 0, ∀ s ∈ P.relaxedClass ε t, ‖s‖ ≤ M →
      s + r • w ∈ P.relaxedClass ε d := by
  simpa using P.stable_direction hf hl hb hε ht M 0 hw

theorem stable_sub (hε : 0 ≤ ε) (ht : t < d) (hs : s ∈ P.relaxedClass ε t) (hw : w ∈ P.smooth) :
    ∀ᶠ r : ℝ in 𝓝 0, s - r • w ∈ P.relaxedClass ε d := by
  have hn : Tendsto (fun r : ℝ => -r) (𝓝 0) (𝓝 0) := by simpa using continuous_neg.tendsto (0:ℝ)
  filter_upwards [hn.eventually (P.stable_add hf hl hb hε ht ‖s‖ hw)] with r hr
  simpa [sub_eq_add_neg] using hr _ hs le_rfl

theorem stable_family {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hε : 0 ≤ ε) (ht : t < d) (hs : s ∈ P.relaxedClass ε t)
    {T : E →L[ℝ] C(Sphere n, ℝ)} {A : E →L[ℝ] ℝ} {L : E →L[ℝ] C(Sphere n, ℝ)}
    (hT : ∀ x, T x = A x • s + L x) (hL : ∀ x, L x ∈ P.smooth) :
    ∀ᶠ x : E in 𝓝 0, s + T x ∈ P.relaxedClass ε d := by
  have hh := P.relaxedClass_mono hf.unit hε ht.le hs
  refine (finite_directions (C := fun _ => P.relaxedClass ε d) (r := 0)
    (monotone_const) (fun _ => P.relaxedClass_convex hl hε d) hh T.toLinearMap ?_).choose_spec
  intro v
  refine ⟨0,?_⟩
  filter_upwards [P.stable_direction hf hl hb hε ht ‖s‖ (A v) (hL v)] with r hr
  change s+r • T v ∈ _
  rw [hT]
  exact hr _ hs le_rfl

theorem stable_floor (hd : 0 < d) (M : ℝ) :
    ∀ᶠ k in atTop, ∀ s ∈ closure P.admissible, ‖s‖ ≤ M →
      s ∈ P.relaxedClass (P.level k) d := by
  obtain ⟨ρ,hρ,he⟩ := P.stable_class hf hl hb (le_refl (0:ℝ)) hd M
  have hz (x : Sphere n) : P.jet 0 x = 0 := by simpa using P.smul_jet hl P.z_smooth 0 x
  filter_upwards [P.tendsto_level.eventually_lt_const hρ] with k hk s hs hM
  have hs' : s ∈ P.relaxedClass 0 0 := by simpa
  simpa using he 1 (P.level k) (by simpa) (P.level_pos k).le
    (by simpa only [sub_zero,abs_of_pos (P.level_pos k)]) _ (P.smooth_zero hl)
    (fun x => by simpa [hz]) _ hs' hM

end SmoothShifts
end KneserPoulsen
