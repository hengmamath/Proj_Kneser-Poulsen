module

public import KneserPoulsen.QuadraticMinimum

/-!
A common graph domain for a family with a uniform quadratic lower bound.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Radial

variable {H F : E → ℝ} {x θ : E}

variable {δ K : ℝ} {y z : E}

def StrongMinimum (H : E → ℝ) (δ : ℝ) (y x : E) : Prop :=
  ‖x‖ ≤ 2 * ‖y‖ ∧ ‖y‖ ≤ 2 * ‖x‖ ∧
  ∀ z, objective H δ y x + ‖z-x‖ ^ 2 / 4 ≤ objective H δ y z

def Proximal (H : E → ℝ) (δ : ℝ) : Prop := 0 < δ ∧ ∀ y, ∃ x, StrongMinimum H δ y x

def prox (H : E → ℝ) (δ : ℝ) (y : E) : E :=
  Classical.epsilon (StrongMinimum H δ y)

theorem StrongMinimum.unique (h : StrongMinimum H δ y x) (h' : StrongMinimum H δ y z) : x = z := by
  have h₁ := h.2.2 z
  have h₂ := h'.2.2 x
  rw [norm_sub_rev] at h₁
  apply sub_eq_zero.mp
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (x-z)])

theorem StrongMinimum.minimum (h : StrongMinimum H δ y x) :
    IsLocalMin (objective H δ y) x :=
  Eventually.of_forall fun z => (le_add_of_nonneg_right
    (div_nonneg (sq_nonneg _) (by norm_num : (0:ℝ) ≤ 4))).trans (h.2.2 z)

namespace Proximal

variable (h : Proximal H δ)
include h

theorem strong (y : E) : StrongMinimum H δ y (prox H δ y) :=
  Classical.epsilon_spec (h.2 y)

theorem zero : prox H δ 0 = 0 := norm_le_zero_iff.mp (by simpa using (h.strong 0).1)

theorem nonzero (hy : y ≠ 0) : prox H δ y ≠ 0 := by
  intro he
  have hb := (h.strong y).2.1
  simp [he,hy] at hb

def chart (h : Proximal H δ) : ProxChart H E where
  coord := id
  region := univ
  δ := δ
  positive := h.1
  point := prox H δ
  mem _ := mem_univ _
  growth y x _ := by
    have he := (h.strong y).2.2 x
    rw [objective, objective, real_inner_comm _ y, real_inner_comm _ y] at he
    exact he

theorem lipschitz : LipschitzWith 2 (prox H δ) := h.chart.lipschitz

end Proximal

namespace TwoBound

variable [FiniteDimensional ℝ E] (h : TwoBound H K) (hδ : 0 < δ) (hk : δ * K ≤ 1/4)
include h hδ hk

theorem strong_forward (x : E) : StrongMinimum H δ (forward H δ x) x := by
  have he := mul_le_mul_of_nonneg_left (h.first_bound x) hδ.le
  have hi := mul_le_mul_of_nonneg_right hk (norm_nonneg x)
  have hm := norm_add_le x (δ • gradient H x)
  have hl := norm_sub_le (x + δ • gradient H x) (δ • gradient H x)
  rw [add_sub_cancel_right] at hl
  rw [norm_smul, Real.norm_eq_abs,abs_of_pos hδ] at hl hm
  refine ⟨by unfold forward;linarith [norm_nonneg x],
    by unfold forward;linarith [norm_nonneg x], fun z => ?_⟩
  rw [objective,objective,real_inner_comm x (forward H δ x), real_inner_comm z (forward H δ x)]
  exact h.growth hδ (by linarith) x z

theorem proximal : Proximal H δ := by
  refine ⟨hδ,fun y => ?_⟩
  obtain ⟨x,rfl⟩ := h.forward_surjective hδ hk y
  exact ⟨x,h.strong_forward hδ hk x⟩

theorem left_inverse : Function.LeftInverse (prox H δ) (forward H δ) :=
  fun x => ((h.proximal hδ hk).strong _).unique (h.strong_forward hδ hk x)

theorem right_inverse : Function.RightInverse (prox H δ) (forward H δ) :=
  fun y => forward_of_min (h.diff _) ((h.proximal hδ hk).strong y).minimum

end TwoBound
end Radial
end KneserPoulsen
