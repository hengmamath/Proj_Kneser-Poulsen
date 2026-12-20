module

public import KneserPoulsen.SixFaces
public import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Uniform bounds along the imaginary normal coordinate

The affine dependence on the extra coordinate is inherited by the full
differential. A bound of order n+2 for the determinant already gives
an integrable majorant in the dimension range of the paper.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

namespace Stokes

def axis (n : ℕ) : Fin (n+3) := (0 : Fin (n+1)).succ.succ

variable {ζ : (Fin (n+3) → ℝ) → Fin (n+2) → ℂ}

structure NormalLine (ζ : (Fin (n+3) → ℝ) → Fin (n+2) → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ ζ
  affine : ∃ V : (Fin (n+3) → ℝ) → Fin (n+2) → ℂ, ContDiff ℝ ∞ V ∧
    ∀ (x : Fin (n+3) → ℝ) (t : ℝ), ζ (x + t • basisVector (axis n)) = ζ x + t • V x
  lower : ∀ x, 1 + (x (axis n))^2 ≤ ‖1+lorentzSquare (ζ x)‖

theorem NormalLine.ne (h : NormalLine ζ) (x : Fin (n+3) → ℝ) :
    1+lorentzSquare (ζ x) ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (h.lower x))

theorem NormalLine.differentiable (h : NormalLine ζ) : Differentiable ℝ (pull ζ) :=
  fun x => differentiable_pull h.smooth.contDiffAt (h.ne x)

theorem NormalLine.closed (h : NormalLine ζ) (x : Fin (n+3) → ℝ) : extDeriv (pull ζ) x = 0 :=
  closed_pull h.smooth.contDiffAt (h.ne x)

theorem derivative_affine {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E → F} {e : E}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (he : ∀ (x : E) (t : ℝ), f (x + t • e) = f x + t • g x) (x : E) (t : ℝ) :
    fderiv ℝ f (x + t • e) = fderiv ℝ f x + t • fderiv ℝ g x := by
  have h := (hf (x + t • e)).hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).add_const (t • e))
  simp only [Function.comp_def, id_eq, he, ContinuousLinearMap.comp_id] at h
  exact h.unique ((hf x).hasFDerivAt.fun_add ((hg x).hasFDerivAt.const_smul t))

theorem NormalLine.uniform_derivative (h : NormalLine ζ)
    {K : Set (Fin (n+3) → ℝ)} (hK : IsCompact K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K, ∀ t : ℝ,
      ‖fderiv ℝ ζ (x + t • basisVector (axis n))‖ ≤ M*(1+|t|) := by
  obtain ⟨V,hV,he⟩ := h.affine
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn
    (h.smooth.continuous_fderiv (by simp)).continuousOn
  obtain ⟨N,hN⟩ := hK.exists_bound_of_continuousOn
    (hV.continuous_fderiv (by simp)).continuousOn
  let A := max (max M N) 0
  have h₁ : M ≤ A := (le_max_left _ _).trans (le_max_left _ _)
  have h₂ : N ≤ A := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨A, le_max_right _ _, fun x hx t => ?_⟩
  rw [derivative_affine (h.smooth.differentiable (by simp)) (hV.differentiable (by simp)) he]
  apply (norm_add_le _ _).trans
  rw [norm_smul, Real.norm_eq_abs, mul_add, mul_one, mul_comm A]
  exact add_le_add ((hM x hx).trans h₁)
    (mul_le_mul_of_nonneg_left ((hN x hx).trans h₂) (abs_nonneg t))

theorem degree_bound (hn : 2 ≤ n) (t : ℝ) :
    (1+|t|)^(n+2) ≤ 2^n * (1+t^2)^n := by
  have h : (1+|t|)^2 ≤ 2*(1+t^2) := by
    nlinarith [sq_nonneg (1-|t|), sq_abs t]
  rw [← mul_pow]
  apply (pow_le_pow_right₀ (by simp : 1 ≤ 1+|t|) (show n+2 ≤ 2*n by omega)).trans
  rw [pow_mul]
  exact pow_le_pow_left₀ (sq_nonneg _) h _

end Stokes
end KneserPoulsen
