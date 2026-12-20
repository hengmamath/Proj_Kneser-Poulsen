module

public import KneserPoulsen.PositiveShift
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Smoothness in all local density data

The smoothness statements allow a varying frame factor and a varying
Jacobian coefficient. The scalar one in the usual length is replaced by
an extra coordinate for compactification of the integral.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology ContDiff Matrix.Norms.L2Operator

namespace KneserPoulsen

open Garding Matrix

variable {n : ℕ} {γ ε d t : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    {B : E → Matrix (Fin n) (Fin n) ℝ} {u v : E → HeightJet n} {w a : E → ℝ}

theorem smooth_jetMatrix (hB : ContDiffAt ℝ ∞ B x) (hu : ContDiffAt ℝ ∞ u x) :
    ContDiffAt ℝ ∞ (fun y => jetMatrix (B y) (u y)) x := by
  have ht : ContDiffAt ℝ ∞ (fun y => (B y)ᴴ) x := by
    simp only [conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toLinearMap.toContinuousLinearMap.contDiff.comp_contDiffAt
      x hB
  have h₀ : ContDiffAt ℝ ∞ (fun y => (u y).1 0) x :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin (n+1) => ℝ) 0).contDiff.comp_contDiffAt x hu.fst
  have hH : ContDiffAt ℝ ∞ (fun y => (u y).2.val) x :=
    (symmetricMatrices n).subtypeL.contDiff.comp_contDiffAt x hu.snd
  have hM : ContDiffAt ℝ ∞ (fun y => (jetMatrix (B y) (u y)).val) x :=
    (ht.mul (hH.add (h₀.smul (contDiffAt_const (c := (1 : Matrix (Fin n) (Fin n) ℝ)))))).mul hB
  have hr := (symmetrize n).toContinuousLinearMap.contDiff.comp_contDiffAt x hM
  change ContDiffAt ℝ ∞ (fun y => symmetrize n (jetMatrix (B y) (u y)).val) x at hr
  simpa only [symmetrize_val] using hr

def scaledLength (a : ℝ) (y : FirstJet n) := Real.sqrt (a^2 + ‖y‖^2)

def scaledDensity (B : Matrix (Fin n) (Fin n) ℝ) (γ a : ℝ) (u : HeightJet n) : ℝ :=
  γ / scaledLength a u.1 ^ (2*n+1) * matrixForm n (jetMatrix B u, scaledLength a u.1)

theorem smooth_scaledDensity (hB : ContDiffAt ℝ ∞ B x) (hw : ContDiffAt ℝ ∞ w x)
    (ha : ContDiffAt ℝ ∞ a x) (hu : ContDiffAt ℝ ∞ u x)
    (hp : 0 < a x ^ 2 + ‖(u x).1‖ ^ 2) :
    ContDiffAt ℝ ∞ (fun y => scaledDensity (B y) (w y) (a y) (u y)) x := by
  have hd : ContDiffAt ℝ ∞ (fun y => scaledLength (a y) (u y).1) x :=
    ((ha.pow 2).add (hu.fst.norm_sq ℝ)).sqrt hp.ne'
  have hc := (smooth_matrixForm n n).comp_contDiffAt x ((smooth_jetMatrix hB hu).prodMk hd)
  exact (hw.div (hd.pow (2*n+1)) (pow_ne_zero _ (Real.sqrt_pos.mpr hp).ne')).mul hc

theorem scaledDensity_one (B : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) (u : HeightJet n) :
    scaledDensity B γ 1 u = jetDensity B γ u := by
  simp [scaledDensity, scaledLength, jetDensity, jetPair, jetLength]

theorem smooth_jetDensity (hB : ContDiffAt ℝ ∞ B x) (hw : ContDiffAt ℝ ∞ w x)
    (hu : ContDiffAt ℝ ∞ u x) :
    ContDiffAt ℝ ∞ (fun y => jetDensity (B y) (w y) (u y)) x := by
  simp_rw [← scaledDensity_one]
  exact smooth_scaledDensity hB hw contDiffAt_const hu (by positivity)

theorem scaledDensity_smul (B : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) (u : HeightJet n)
    {a : ℝ} (ha : 0 < a) :
    scaledDensity B γ a (a • u) = jetDensity B γ u / a^(n+1) := by
  have he : scaledLength a (a • u).1 = a * jetLength u.1 := by
    rw [scaledLength, Prod.smul_fst, norm_smul, Real.norm_eq_abs, abs_of_pos ha, mul_pow,
      show a^2 + a^2 * ‖u.1‖^2 = a^2 * (1 + ‖u.1‖^2) by ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq ha.le, jetLength]
  rw [scaledDensity, he, map_smul, show (a • jetMatrix B u, a * jetLength u.1) =
    a • jetPair B u from rfl, (matrixForm_direction (le_refl n)).homogeneous,
    jetDensity, mul_pow, show 2*n+1 = n+(n+1) by omega, pow_add a n (n+1)]
  have hp := jetLength_pos u.1
  field_simp

end KneserPoulsen
