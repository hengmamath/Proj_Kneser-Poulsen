module

public import KneserPoulsen.PositiveFunctional
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Trace half-spaces for a closed convex upper set of Hessians

Separation gives a strict lower bound on the entire set. Taking an
infimum retains a strict gap at the excluded point even if no matrix
attains that infimum.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology ContDiff Matrix.Norms.L2Operator

namespace KneserPoulsen

open Garding Matrix

variable {n : ℕ} {γ ε d t : ℝ}

variable {A B C : Matrix (Fin n) (Fin n) ℝ} {x : FirstJet n} {H K : symmetricMatrices n}
  {u v : HeightJet n}

theorem separate_control {S : Set (symmetricMatrices n)} (h₀ : S.Nonempty)
    (h₁ : Convex ℝ S) (h₂ : IsClosed S)
    (h₃ : ∀ W ∈ S, ∀ V : symmetricMatrices n, V.val.PosSemidef → W + V ∈ S)
    (hH : H ∉ S) :
    ∃ C ∈ controls n, pairing C H < sInf (pairing C '' S) := by
  obtain ⟨W, hW⟩ := h₀
  obtain ⟨f, b, hb, hf⟩ := geometric_hahn_banach_point_closed h₁ h₂ hH
  have hpos (V : symmetricMatrices n) (hV : V.val.PosSemidef) : 0 ≤ f V := by
    by_contra! hv
    let t := (b - f W) / f V
    have ht : 0 < t := div_pos_of_neg_of_neg (sub_neg.mpr (hf W hW)) hv
    have h := hf _ (h₃ W hW (t • V) (hV.smul ht.le))
    rw [map_add, map_smul, smul_eq_mul, show t * f V = b - f W by
      exact div_mul_cancel₀ _ hv.ne, add_sub_cancel] at h
    exact lt_irrefl _ h
  have hn : f.toLinearMap ≠ 0 := by
    intro hz
    have he (V : symmetricMatrices n) : f V = 0 := DFunLike.congr_fun hz V
    exact (hb.trans (hf _ hW)).ne ((he H).trans (he W).symm)
  obtain ⟨C, hC, a, ha, he⟩ := normalize_positive f.toLinearMap hpos hn
  refine ⟨C, hC, lt_of_lt_of_le (b := a * b) ?_ ?_⟩
  · rw [he]
    exact mul_lt_mul_of_pos_left hb ha
  · apply le_csInf ⟨_, mem_image_of_mem _ hW⟩
    rintro _ ⟨V, hV, rfl⟩
    rw [he]
    exact mul_le_mul_of_nonneg_left (hf V hV).le ha.le

end KneserPoulsen
