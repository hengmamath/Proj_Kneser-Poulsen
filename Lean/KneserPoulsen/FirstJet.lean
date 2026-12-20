module

public import KneserPoulsen.AdmissiblePair

/-!
# Strict convexity of the scalar of a height jet

An orthonormal frame identifies the first-order data with a vector whose
coordinate zero is the height. The constant term in the squared length
contributes the strictly positive squared distance between distinct data.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology ContDiff Matrix.Norms.L2Operator

namespace KneserPoulsen

open Garding Matrix

variable {n : ℕ} {γ ε d t : ℝ}

open scoped RealInnerProductSpace

abbrev FirstJet (n : ℕ) := EuclideanSpace ℝ (Fin (n+1))

def jetLength (x : FirstJet n) : ℝ := Real.sqrt (1 + ‖x‖ ^ 2)

theorem jetLength_sq (x : FirstJet n) : jetLength x ^ 2 = 1 + ‖x‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem jetLength_coordinates (x : FirstJet n) :
    jetLength x ^ 2 = 1 + (x 0)^2 + ∑ i : Fin n, (x i.succ)^2 := by
  rw [jetLength_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp only [Real.norm_eq_abs, sq_abs, add_assoc]

theorem jetLength_one_le (x : FirstJet n) : 1 ≤ jetLength x := by
  unfold jetLength
  exact Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))

theorem jetLength_pos (x : FirstJet n) : 0 < jetLength x :=
  zero_lt_one.trans_le (jetLength_one_le x)

theorem jetLength_continuous (n : ℕ) : Continuous (jetLength (n := n)) :=
  (continuous_const.add (continuous_norm.pow 2)).sqrt

theorem jetLength_inner_lt {x y : FirstJet n} (h : x ≠ y) :
    1 + ⟪x, y⟫ < jetLength x * jetLength y := by
  have ha := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x y) 2
  rw [sq_abs, mul_pow] at ha
  have hb := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h)) 2
  rw [norm_sub_sq_real] at hb
  have hc : (1 + ⟪x, y⟫) ^ 2 < (jetLength x * jetLength y) ^ 2 := by
    rw [mul_pow, jetLength_sq, jetLength_sq]
    linarith
  exact lt_of_not_ge fun he => hc.not_ge
    (pow_le_pow_left₀ (mul_pos (jetLength_pos x) (jetLength_pos y)).le he 2)

theorem jetLength_strictConvex (n : ℕ) : StrictConvexOn ℝ univ (jetLength (n := n)) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ h a b ha hb hab
  have hc := mul_pos (mul_pos (mul_pos zero_lt_two ha) hb)
    (sub_pos.mpr (jetLength_inner_lt h))
  simp only [smul_eq_mul]
  have hs : jetLength (a • x + b • y) ^ 2 < (a * jetLength x + b * jetLength y) ^ 2 := by
    rw [jetLength_sq, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
      norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ha, abs_of_pos hb]
    have he : (a + b)^2 = 1 := by rw [hab, one_pow]
    linarith [congrArg (fun t => a ^ 2 * t) (jetLength_sq x),
      congrArg (fun t => b ^ 2 * t) (jetLength_sq y)]
  exact lt_of_not_ge fun he => hs.not_ge (pow_le_pow_left₀
    (add_pos (mul_pos ha (jetLength_pos x)) (mul_pos hb (jetLength_pos y))).le he 2)

end KneserPoulsen
