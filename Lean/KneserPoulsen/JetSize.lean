module

public import KneserPoulsen.RatioDifference

/-!
§5. The size of a perturbation in geometric jet coordinates.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology ContDiff Matrix.Norms.L2Operator

namespace KneserPoulsen

open Garding Matrix

variable {n : ℕ} {γ ε d t : ℝ}

variable {L K r : ℝ} {B : Matrix (Fin n) (Fin n) ℝ} {u v w : HeightJet n}

def jetSize (B : Matrix (Fin n) (Fin n) ℝ) (v : HeightJet n) : ℝ :=
  max ‖jetMatrix B v‖ ‖v.1‖

theorem jetSize_nonneg (B : Matrix (Fin n) (Fin n) ℝ) (v : HeightJet n) : 0 ≤ jetSize B v :=
  (norm_nonneg _).trans (le_max_right _ _)

theorem jetSize_smul (B : Matrix (Fin n) (Fin n) ℝ) (v : HeightJet n) (t : ℝ) :
    jetSize B (t • v) = |t| * jetSize B v := by
  rw [jetSize, map_smul, Prod.smul_fst, norm_smul, norm_smul, Real.norm_eq_abs,
    jetSize, mul_max_of_nonneg _ _ (abs_nonneg _)]

theorem jetSize_ambient (hn : 2 ≤ n)
    (hv : jetMatrix B v = jetLength v.1 • (identityDirection n).1) :
    jetSize B v = jetLength v.1 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have he : ‖(identityDirection n).1‖ = 1 :=
    show ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ = 1 from norm_one
  rw [jetSize, hv, norm_smul, he, Real.norm_eq_abs, abs_of_pos (jetLength_pos _),
    mul_one, max_eq_left (norm_lt_jetLength _).le]

theorem jetLength_change (u v : HeightJet n) (B : Matrix (Fin n) (Fin n) ℝ) :
    |jetLength (u + v).1 - jetLength u.1| ≤ jetSize B v := by
  have h := jetLength_difference (u + v).1 u.1
  rw [Prod.fst_add, add_sub_cancel_left] at h
  exact h.trans (le_max_right _ _)

theorem jetPair_change (u v : HeightJet n) (B : Matrix (Fin n) (Fin n) ℝ) :
    ‖jetPair B (u + v) - jetPair B u‖ ≤ jetSize B v := by
  rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub]
  apply max_le
  · change ‖jetMatrix B (u + v) - jetMatrix B u‖ ≤ _
    rw [map_add, add_sub_cancel_left]
    exact le_max_left _ _
  · exact (Real.norm_eq_abs _).trans_le (jetLength_change u v B)

theorem length_ratio {a b C : ℝ} (ha : 1 ≤ a) (hC : 0 ≤ C) (h : b - a ≤ C) :
    b ≤ (1+C)*a := by nlinarith

theorem forward_lengths (hu : jetSize B u ≤ K) (hw : jetSize B w ≤ K)
    (hv : jetSize B v ≤ L) (hr : 0 ≤ r) (ht : |t| ≤ 1) (s : HeightJet n) :
    jetLength (s+r • v).1 ≤ (1+(r*L+K+K))*jetLength (s+u).1 ∧
    jetLength (s+r • v).1 ≤ (1+(r*L+K+K))*jetLength (s+u+t • w).1 := by
  have hK := (jetSize_nonneg _ _).trans hu
  have hL := (jetSize_nonneg _ _).trans hv
  have he := jetLength_change s (r • v) B
  rw [jetSize_smul, abs_of_nonneg hr] at he
  have ha := (abs_le.mp (he.trans (mul_le_mul_of_nonneg_left hv hr))).2
  have hb := (abs_le.mp ((jetLength_change s u B).trans hu)).1
  have hc := jetLength_change (s+u) (t • w) B
  rw [jetSize_smul] at hc
  have hd := (abs_le.mp (hc.trans
    ((mul_le_of_le_one_left (jetSize_nonneg _ _) ht).trans hw))).1
  exact ⟨length_ratio (jetLength_one_le _) (by positivity) (by linarith),
    length_ratio (jetLength_one_le _) (by positivity) (by linarith)⟩

end KneserPoulsen
