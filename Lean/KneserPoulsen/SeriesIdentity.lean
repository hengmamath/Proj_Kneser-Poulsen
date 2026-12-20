module

public import KneserPoulsen.ComplexPencil
public import KneserPoulsen.SphereNormalization

/-!
# Equation (series) in a g-orthonormal frame

The real matrix S represents II and B is any frame factor satisfying
Bᴴ S B = 1. The proof does not use positivity of the translated Hessian.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology ContDiff Matrix.Norms.L2Operator

namespace KneserPoulsen

open Garding Matrix

variable {n : ℕ} {γ ε d t : ℝ}

open MeasureTheory

namespace SeriesIntegral

variable {B S : Matrix (Fin n) (Fin n) ℝ}

def jetPencil (S : Matrix (Fin n) (Fin n) ℝ) (u : HeightJet n) (t : ℝ) : ℂ :=
  pencil (u.2.val + u.1 0 • (1 : Matrix (Fin n) (Fin n) ℝ)) S (jetLength u.1) t

theorem jetPencil_eq (hB : Bᴴ * S * B = 1) (u : HeightJet n) :
    jetPencil S u = fun t => (S.det : ℂ) * pencil (jetMatrix B u).val 1 (jetLength u.1) t := by
  ext1 t
  rw [jetPencil, pencil_congruence hB, jetMatrix_val]

theorem jetPencil_integrable (hB : Bᴴ * S * B = 1) (u : HeightJet n) :
    Integrable (jetPencil S u) := by
  rw [jetPencil_eq hB]
  exact (integrable_pencil _ (jetLength_pos _)).const_mul _

theorem series (hn : 0 < n) (hB : Bᴴ * S * B = 1) (u : HeightJet n) :
    (∫ t : ℝ, jetPencil S u t) =
      ((jetDensity B (massConstant n * S.det) u / massConstant n *
        (∫ t : ℝ, 1 / (1+t^2)^(n+1)) : ℝ) : ℂ) := by
  have he : (∫ t : ℝ, 1 / (1+t^2)^(n+1)) = moment n 0 := by
    simp only [moment, term, pow_zero]
  rw [jetPencil_eq hB, integral_const_mul, pencil_formula _ (jetLength_pos _),
    ← Complex.ofReal_mul, he, jetDensity, jetPair, matrixForm]
  apply congrArg Complex.ofReal
  have hc := massConstant_pos hn
  have hd := jetLength_pos u.1
  dsimp
  field_simp

/-- The nonzero common factor can also be moved to the determinant side. -/
theorem jetDensity_eq_integral (hn : 0 < n) (hB : Bᴴ * S * B = 1) (u : HeightJet n) :
    (jetDensity B (massConstant n * S.det) u : ℂ) =
      ((massConstant n / moment n 0 : ℝ) : ℂ) * ∫ t : ℝ, jetPencil S u t := by
  rw [series hn hB, ← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  have he : (∫ t : ℝ, 1 / (1+t^2)^(n+1)) = moment n 0 := by
    simp only [moment, term, pow_zero]
  rw [he]
  have h₀ := moment_zero_pos n
  have hc := massConstant_pos hn
  field_simp

end SeriesIntegral
end KneserPoulsen
