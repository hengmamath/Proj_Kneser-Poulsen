module

public import KneserPoulsen.DualQuadratic
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# §§5.1 and 6.2. The graph parametrization of a semiconvex height

The input is quadratic growth for the proximal minimization problem in
one chart. The Lipschitz bound, almost-everywhere differentiability,
dual derivative and nonnegative quadratic form follow from this input.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology RealInnerProductSpace NNReal

namespace KneserPoulsen

variable {X E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure ProxChart (h : X → ℝ) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  coord : X → E
  region : Set X
  δ : ℝ
  positive : 0 < δ
  point : E → X
  mem : ∀ y, point y ∈ region
  growth : ∀ y, ∀ x ∈ region,
    let p := coord (point y)
    let q := coord x
    ‖p‖ ^ 2 / 2 + δ * h (point y) - ⟪p, y⟫ + ‖q - p‖ ^ 2 / 4 ≤
      ‖q‖ ^ 2 / 2 + δ * h x - ⟪q, y⟫

namespace ProxChart

variable {h : X → ℝ} (Q : ProxChart h E)

def P (y : E) := Q.coord (Q.point y)

def dual (y : E) : ℝ :=
  ⟪Q.P y, y⟫ - ‖Q.P y‖ ^ 2 / 2 - Q.δ * h (Q.point y)

theorem supports (y : E) {x : X} (hx : x ∈ Q.region) :
    ⟪Q.coord x, y⟫ - ‖Q.coord x‖ ^ 2 / 2 - Q.δ * h x ≤ Q.dual y := by
  have he := Q.growth y x hx
  dsimp only at he
  unfold dual P
  linarith [sq_nonneg ‖Q.coord x - Q.coord (Q.point y)‖]

theorem subgradient (y u : E) : Q.dual y + ⟪Q.P y, u - y⟫ ≤ Q.dual u := by
  rw [inner_sub_right, dual]
  exact (by unfold P; linarith [Q.supports u (Q.mem y)])

theorem lipschitz : LipschitzWith 2 Q.P := by
  refine LipschitzWith.of_dist_le_mul fun y u => ?_
  rw [dist_eq_norm, dist_eq_norm]
  have h₁ := Q.growth y _ (Q.mem u)
  have h₂ := Q.growth u _ (Q.mem y)
  dsimp only at h₁ h₂
  rw [norm_sub_rev (Q.coord (Q.point u))] at h₁
  have h₃ := real_inner_le_norm (Q.P y - Q.P u) (y - u)
  rw [inner_sub_left, inner_sub_right, inner_sub_right] at h₃
  have h₄ : ‖Q.P y - Q.P u‖ ^ 2 ≤ 2 * ‖Q.P y - Q.P u‖ * ‖y - u‖ := by
    unfold P at h₃ ⊢
    linarith
  rw [NNReal.coe_ofNat]
  rcases (norm_nonneg (Q.P y - Q.P u)).eq_or_lt with hz | hp
  · rw [← hz]
    positivity
  exact le_of_mul_le_mul_right (by linarith) hp

theorem dual_derivative (y : E) : HasFDerivAt Q.dual (innerSL ℝ (Q.P y)) y :=
  derivative_of_support Q.lipschitz.continuous Q.subgradient y

theorem ae_differentiable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (m : Measure E) [m.IsAddHaarMeasure] : ∀ᵐ y ∂m, DifferentiableAt ℝ Q.P y :=
  Q.lipschitz.ae_differentiableAt

theorem nonnegative {y : E} {M : E →L[ℝ] E} (hd : HasFDerivAt Q.P M y) (ξ : E) :
    0 ≤ ⟪M ξ, ξ⟫ := derivative_nonneg_of_support Q.subgradient hd ξ

end ProxChart

theorem positive_shift_inverse [FiniteDimensional ℝ E] {M : E →L[ℝ] E}
    (hm : ∀ ξ, 0 ≤ ⟪M ξ, ξ⟫) {σ : ℝ} (hσ : 0 < σ) :
    ∃ R : E →L[ℝ] E, ∀ ξ, M (R ξ) + σ • R ξ = ξ := by
  let T := M + σ • ContinuousLinearMap.id ℝ E
  have hi : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).mpr fun ξ hξ => ?_
    by_contra hn
    have he := congrArg (fun u => ⟪u, ξ⟫) hξ
    change ⟪M ξ + σ • ξ, ξ⟫ = ⟪(0 : E), ξ⟫ at he
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, inner_zero_left] at he
    linarith [hm ξ, mul_pos hσ (pow_pos (norm_pos_iff.mpr hn) 2)]
  have hs : Function.Surjective T.toLinearMap := LinearMap.injective_iff_surjective.mp hi
  let U := (LinearEquiv.ofBijective T.toLinearMap ⟨hi, hs⟩).toContinuousLinearEquiv
  exact ⟨U.symm.toContinuousLinearMap, U.apply_symm_apply⟩

end KneserPoulsen
