module

public import KneserPoulsen.CompositionHessian

/-!
A smooth convex approximation of the positive part, with uniform bounds on the value and the affine error.
-/

@[expose] public section
noncomputable section
open Set Filter 
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}


def smoothPositive (δ t : ℝ) := (t + Real.sqrt (t^2+δ^2))/2

namespace smoothPositive

variable {δ : ℝ} (hδ : 0 < δ)
include hδ

theorem smooth : ContDiff ℝ ∞ (smoothPositive δ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  exact (contDiffAt_id.add (((contDiffAt_id.pow 2).add contDiffAt_const).sqrt
    (by dsimp; positivity))).div_const 2

theorem root_derivative (t : ℝ) :
    HasDerivAt (fun x => Real.sqrt (x^2+δ^2)) (t / Real.sqrt (t^2+δ^2)) t := by
  have h := (((hasDerivAt_id' t).pow 2).add_const (δ^2)).sqrt (by dsimp; positivity)
  convert h using 1
  norm_num
  ring

theorem derivative : deriv (smoothPositive δ) = fun t => (1+t / Real.sqrt (t^2+δ^2))/2 := by
  funext t
  exact (((hasDerivAt_id' t).add (root_derivative hδ t)).div_const 2).deriv

theorem convex (t : ℝ) : 0 ≤ deriv (deriv (smoothPositive δ)) t := by
  have hp : 0 < Real.sqrt (t^2+δ^2) := by positivity
  rw [derivative hδ,((((hasDerivAt_id' t).fun_div (root_derivative hδ t) hp.ne').const_add 1).div_const 2).deriv]
  have he : t * (t / Real.sqrt (t^2+δ^2)) ≤ Real.sqrt (t^2+δ^2) := by
    rw [← mul_div_assoc,div_le_iff₀ hp,Real.mul_self_sqrt (by positivity)]
    nlinarith [sq_nonneg δ]
  rw [one_mul]
  exact div_nonneg (div_nonneg (sub_nonneg.mpr he) (sq_nonneg _)) (by norm_num)

theorem bounds (t : ℝ) : |t| ≤ Real.sqrt (t^2+δ^2) ∧ Real.sqrt (t^2+δ^2) ≤ |t| + δ := by
  have hs := Real.sq_sqrt (by positivity : 0 ≤ t^2+δ^2)
  constructor
  · exact le_of_sq_le_sq (by rw [sq_abs,hs]; linarith [sq_nonneg δ]) (by positivity)
  exact le_of_sq_le_sq (by rw [hs]; nlinarith [sq_abs t,mul_nonneg (abs_nonneg t) hδ.le])
    (by positivity)

theorem slope (t : ℝ) : deriv (smoothPositive δ) t ∈ Icc (0:ℝ) 1 := by
  have hp : 0 < Real.sqrt (t^2+δ^2) := by positivity
  have h : |t / Real.sqrt (t^2+δ^2)| ≤ 1 := by
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,one_mul]
    exact (bounds hδ t).1
  rw [derivative hδ]
  exact ⟨by linarith [(abs_le.mp h).1],by linarith [(abs_le.mp h).2]⟩

theorem error (t : ℝ) : |smoothPositive δ t - t * deriv (smoothPositive δ) t| ≤ δ := by
  have hp : 0 < Real.sqrt (t^2+δ^2) := by positivity
  have hδ' : δ ≤ Real.sqrt (t^2+δ^2) := le_of_sq_le_sq
    (by rw [Real.sq_sqrt (by positivity)]; linarith [sq_nonneg t]) hp.le
  have he : smoothPositive δ t - t * deriv (smoothPositive δ) t =
      δ^2 / (2 * Real.sqrt (t^2+δ^2)) := by
    rw [derivative hδ,smoothPositive]
    field_simp
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ t^2+δ^2)]
  rw [he,abs_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
  nlinarith

theorem approximation (t : ℝ) :
    max t 0 ≤ smoothPositive δ t ∧ smoothPositive δ t ≤ max t 0 + δ := by
  obtain ⟨h₁,h₂⟩ := bounds hδ t
  unfold smoothPositive
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht] at h₁ h₂
    rw [max_eq_left ht]
    constructor <;> linarith
  rw [abs_of_nonpos ht] at h₁ h₂
  rw [max_eq_right ht]
  constructor <;> linarith

end smoothPositive
end KneserPoulsen
