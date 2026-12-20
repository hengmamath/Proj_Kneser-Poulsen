module

public import KneserPoulsen.CostBound

/-!
§5. A forward ambient translation dominates all bounded perturbations

The bound depends on the first jet of the translation only. It is
uniform in the Hessian of the original admissible height.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology ContDiff Matrix.Norms.L2Operator

namespace KneserPoulsen

open Garding Matrix

variable {n : ℕ} {γ ε d t : ℝ}

variable {L K r : ℝ} {B : Matrix (Fin n) (Fin n) ℝ} {u v : HeightJet n}

theorem jetLength_difference (x y : FirstJet n) : |jetLength x - jetLength y| ≤ ‖x-y‖ := by
  have h := jetLength_add_le y (x-y)
  have k := jetLength_add_le x (y-x)
  rw [add_sub_cancel] at h k
  rw [norm_sub_rev y x] at k
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem length_gap {x : FirstJet n} (hl : jetLength x ≤ L) :
    1 ≤ 2 * L * (jetLength x - ‖x‖) := by
  rw [show (1:ℝ) = (jetLength x + ‖x‖) * (jetLength x - ‖x‖) by
    nlinarith [jetLength_sq x]]
  exact mul_le_mul_of_nonneg_right (by linarith [norm_lt_jetLength x])
    (sub_nonneg.mpr (norm_lt_jetLength x).le)

theorem forward_cone (hn : 2 ≤ n) (u : HeightJet n)
    (hv : jetMatrix B v = jetLength v.1 • (identityDirection n).1)
    (hl : jetLength v.1 ≤ L) (hK : 0 ≤ K) (hr : 2 * L * K < r) :
    jetPair B (u + r • v) - (jetPair B u + K • identityDirection n) ∈ interior (Γ n n) := by
  have hL := (jetLength_pos _).trans_le hl
  have hr' : 0 < r := lt_of_le_of_lt (by positivity) hr
  have h : r * ‖v.1‖ < r * jetLength v.1 - K := by
    have hx := mul_le_mul_of_nonneg_right (length_gap hl) hK
    have hy := mul_lt_mul_of_pos_right hr (sub_pos.mpr (norm_lt_jetLength v.1))
    nlinarith only [hx, hy]
  have he : jetPair B (u + r • v) - (jetPair B u + K • identityDirection n) =
      scalarPair n (r * jetLength v.1 - K) (jetLength (u.1 + r • v.1) - jetLength u.1) := by
    apply Prod.ext
    · change jetMatrix B (u + r • v) - (jetMatrix B u + K • (identityDirection n).1) = _
      rw [map_add, map_smul, hv, smul_smul, add_sub_add_left_eq_sub, ← sub_smul]
      rfl
    · change jetLength (u.1 + r • v.1) - (jetLength u.1 + K • (0:ℝ)) = _
      rw [smul_zero, add_zero]
      rfl
  rw [he]
  have hpos := lt_of_le_of_lt (by positivity : 0 ≤ r * ‖v.1‖) h
  have ha := scale_interior_Γ le_rfl (unitPair_interior hn) hpos
  rw [scalarPair_smul, mul_one] at ha
  apply reduce_scalar_interior le_rfl ha hpos
  have hd := jetLength_difference (u.1 + r • v.1) u.1
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr'] at hd
  exact hd.trans h.le

theorem matrixForm_abs_bound (hn : 2 ≤ n) {x y : symmetricMatrices n × ℝ} (hx : x ∈ Γ n n)
    (hy : ‖y‖ ≤ K) :
    |matrixForm n (x + y)| ≤ matrixForm n (x + (6 * K) • identityDirection n) := by
  have hK := (norm_nonneg _).trans hy
  have he : ‖y.1.val‖ + |y.2| ≤ 2 * K := by
    rw [Prod.norm_def] at hy
    rw [two_mul]
    exact add_le_add (le_max_left _ _ |>.trans hy) (le_max_right _ _ |>.trans hy)
  have h := perturbation_comparison (v := y) hx (show 0 ≤ 2 * K by positivity)
    (bounded_direction_add hn he) (bounded_direction hn he)
  rw [show 3 * (2 * K) = 6 * K by ring] at h
  have ha := (matrixForm_direction le_rfl).nonneg hx
  exact abs_le.mpr ⟨by linarith [(abs_le.mp h).1], by linarith [(abs_le.mp h).2]⟩

theorem forward_perturbation (hn : 2 ≤ n) (hu : jetPair B u ∈ Γ n n)
    (hv : jetMatrix B v = jetLength v.1 • (identityDirection n).1)
    (hl : jetLength v.1 ≤ L) {y : symmetricMatrices n × ℝ} (hy : ‖y‖ ≤ K)
    (hr : 2 * L * (6 * K) < r) :
    |matrixForm n (jetPair B u + y)| ≤ matrixForm n (jetPair B (u + r • v)) := by
  have hK := (norm_nonneg _).trans hy
  have ha := (matrixForm_direction le_rfl).add hu
    ((matrixForm_direction le_rfl).scale (Garding.strict_subset (matrixForm_direction le_rfl).self_mem)
      (show 0 ≤ 6 * K by positivity))
  have h := matrixForm_le_add le_rfl ha
    (interior_subset (forward_cone hn u hv hl (by positivity) hr))
  rw [add_sub_cancel] at h
  exact (matrixForm_abs_bound hn hu hy).trans h

end KneserPoulsen
