module

public import KneserPoulsen.SmoothTrace

/-!
Interpolate the matrix polynomial in a bounded matrix displacement and its scalar slot.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology ContDiff Matrix.Norms.L2Operator

namespace KneserPoulsen

open Garding Matrix

variable {n : ℕ} {γ ε d t : ℝ}

open scoped RealInnerProductSpace

variable {B : Matrix (Fin n) (Fin n) ℝ} {u v w : HeightJet n} {L α β ρ : ℝ}


namespace DensitySamples

abbrev Samples (n : ℕ) := Fin (n+1) → Fin (n+1) → ℝ

def samples (T V : symmetricMatrices n) : Samples n :=
  fun i j => matrixForm n (T + (i.val:ℝ) • V, (j.val:ℝ))

def interpolate (c : Samples n) (s d : ℝ) :=
  ∑ i, (∑ j, c i j * (RealRoots.basis n j).eval d) * (RealRoots.basis n i).eval s

theorem interpolate_smul (a : ℝ) (c : Samples n) (s d : ℝ) :
    interpolate (a • c) s d = a * interpolate c s d := by
  simp only [interpolate, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← mul_assoc]

theorem line (x y : symmetricMatrices n × ℝ) (s : ℝ) :
    matrixForm n (x + s • y) =
    ∑ i : Fin (n+1), matrixForm n (x + (i.val:ℝ) • y) * (RealRoots.basis n i).eval s := by
  obtain ⟨p, hp, _, he⟩ := (matrixForm_direction (le_refl n)).line x y
  simpa only [eval_finsetSum, eval_smul, smul_eq_mul, he, Finset.sum_range] using
    congrArg (eval s) (RealRoots.interpolate hp)

theorem scalar (T : symmetricMatrices n) (d : ℝ) :
    matrixForm n (T,d) =
    ∑ j : Fin (n+1), matrixForm n (T,(j.val:ℝ)) * (RealRoots.basis n j).eval d := by
  simpa using line (T,0) (0,1) d

theorem exact_value (T V : symmetricMatrices n) (s d : ℝ) :
    interpolate (samples T V) s d = matrixForm n (T + s • V,d) := by
  unfold interpolate samples
  simp_rw [← scalar]
  simpa using (line (T,d) (V,0) s).symm

theorem scaled_value (T V : symmetricMatrices n) (s d a : ℝ) (ha : a ≠ 0) :
    a^n * interpolate (samples T V) (s/a) (d/a) =
      matrixForm n (a • T + s • V,d) := by
  rw [exact_value, ← (matrixForm_direction (le_refl n)).homogeneous]
  simp [Prod.smul_mk, smul_add, smul_smul, mul_div_cancel₀ _ ha]

end DensitySamples
end KneserPoulsen
