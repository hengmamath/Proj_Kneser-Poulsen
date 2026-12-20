module

public import KneserPoulsen.ShellJet

/-!
§7.1. The leading matrix in the translated shell

The two ambient matrices are exact scalar identities. The remaining
matrix is uniformly bounded, so no convergence of the chosen frame
is required.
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

variable {x : Sphere n} {q : ℕ → Sphere n} {a : ℕ → ℝ} {y : ℝ}

theorem small_matrix (hl : P.LinearHeights) (hs : s ∈ P.smooth) (q : ℕ → Sphere n) :
    Tendsto (fun k => (Lift.L k)⁻¹ • jetMatrix (P.frame (q k)) (P.jet s (q k))) atTop (𝓝 0) := by
  obtain ⟨K,_,hb⟩ := P.jetBound_exists hl hs
  refine squeeze_zero_norm (fun k => ?_) (tendsto_const_nhds.div_atTop Lift.tendsto_L
    (a := K))
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Lift.L_pos k)), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (hb _)) (inv_pos.mpr (Lift.L_pos k)).le

theorem shell_matrix (hl : P.LinearHeights) (hs : s ∈ P.smooth) (hw : w ∈ P.smooth)
    (hw' : ∀ p, jetMatrix (P.frame p) (P.jet w p) = jetLength (P.jet w p).1 • (identityDirection n).1)
    (h₁ : Continuous (fun p => jetLength (P.jet w p).1)) (h₂ : jetLength (P.jet w x).1 = 1)
    (hq : Tendsto q atTop (𝓝 x)) (ha : Tendsto a atTop (𝓝 y)) :
    Tendsto (fun k => (Lift.L k)⁻¹ • jetMatrix (P.frame (q k))
      (P.jet (s + Lift.L k • w + a k • P.z) (q k))) atTop (𝓝 (identityDirection n).1) := by
  have ht := (h₁.tendsto x).comp hq
  rw [h₂] at ht
  have hd := ((ha.mul ((P.continuous_length.tendsto x).comp hq)).div_atTop Lift.tendsto_L)
  have h := ((P.small_matrix hl hs q).add (ht.smul_const (identityDirection n).1)).add
    (hd.smul_const (identityDirection n).1)
  rw [one_smul, zero_add, zero_smul, add_zero] at h
  refine h.congr fun k => ?_
  simp only [Function.comp_apply, hl.jet_line _ (hl.line _ hs _ hw _) _ P.z_smooth,
    hl.jet_line _ hs _ hw, map_add, map_smul, hw', P.ambient, smul_add,
    inv_mul_cancel_left₀ (Lift.L_pos k).ne', div_eq_inv_mul, smul_smul]

theorem shell_polynomial (hl : P.LinearHeights) (hs : s ∈ P.smooth) (hw : w ∈ P.smooth)
    (hw' : ∀ p, jetMatrix (P.frame p) (P.jet w p) = jetLength (P.jet w p).1 • (identityDirection n).1)
    (h₁ : Continuous (fun p => jetLength (P.jet w p).1)) (h₂ : jetLength (P.jet w x).1 = 1)
    (hq : Tendsto q atTop (𝓝 x)) (ha : Tendsto a atTop (𝓝 y)) (d : ℝ)
    (hd : Tendsto (fun k => jetLength (P.jet (s + Lift.L k • w + a k • P.z) (q k)).1)
      atTop (𝓝 d)) :
    Tendsto (fun k => matrixForm n (jetPair (P.frame (q k))
      (P.jet (s + Lift.L k • w + a k • P.z) (q k))) / Lift.L k ^ n) atTop (𝓝 1) := by
  have hm := P.shell_matrix hl hs hw hw' h₁ h₂ hq ha
  have ht : Tendsto (fun k => (Lift.L k)⁻¹ • jetPair (P.frame (q k))
      (P.jet (s + Lift.L k • w + a k • P.z) (q k))) atTop (𝓝 (identityDirection n)) := by
    refine hm.prodMk_nhds ?_
    simpa only [div_eq_inv_mul] using! hd.div_atTop Lift.tendsto_L
  have h := ((matrixForm_direction (le_refl n)).continuous.tendsto _).comp ht
  rw [matrixForm_identity] at h
  simpa only [Function.comp_def, (matrixForm_direction (le_refl n)).homogeneous, inv_pow,
    div_eq_inv_mul] using h

end SmoothShifts
end KneserPoulsen
