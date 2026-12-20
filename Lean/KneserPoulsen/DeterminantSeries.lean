module

public import KneserPoulsen.RationalMoments

/-!
# A characteristic-polynomial expansion without any invertibility condition

The matrix may be singular, as may its complex translate. The integration
variable here is scaled by d so the denominator is the rational weight.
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

variable (T : Matrix (Fin n) (Fin n) ℝ)

theorem det_expansion (z : ℂ) :
    (T.map Complex.ofRealHom + z • (1 : Matrix (Fin n) (Fin n) ℂ)).det =
      (-1:ℂ)^n * ∑ j ∈ Finset.range (n+1), (T.charpoly.coeff j : ℂ) * (-z)^j := by
  have he : (Matrix.scalar (Fin n) (-z) - T.map Complex.ofRealHom) =
      -(T.map Complex.ofRealHom + z • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
    rw [_root_.map_neg, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
    abel
  have h := Matrix.eval_charpoly (T.map Complex.ofRealHom) (-z)
  rw [charpoly_map, eval_map, eval₂_eq_sum_range, charpoly_natDegree_eq_dim,
    Fintype.card_fin, he, det_neg, Fintype.card_fin] at h
  change _ = (-1:ℂ)^n * ∑ j ∈ Finset.range (n+1), Complex.ofRealHom (T.charpoly.coeff j) * (-z)^j
  rw [h, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

theorem weighted_expansion (d : ℝ) :
    matrixPolynomial n T d = ∑ j ∈ Finset.range (n+1),
      (-1:ℝ)^n * T.charpoly.coeff j * legendreWeight n d j := by
  rw [matrixPolynomial]
  simp only [legendreWeight, mul_ite, mul_zero, ← Finset.sum_filter]
  symm
  refine Finset.sum_bij' (fun j _ => j / 2) (fun k _ => 2 * k) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
    omega
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
    exact ⟨by omega, dvd_mul_right _ _⟩
  · intro j hj
    exact Nat.mul_div_cancel' (Finset.mem_filter.mp hj).2
  · intro k _
    omega
  · intro j hj
    obtain ⟨hj, he⟩ := Finset.mem_filter.mp hj
    rw [Finset.mem_range] at hj
    have hsign : (-1:ℝ)^n = (-1:ℝ)^(n-j) := by
      calc
        _ = (-1:ℝ)^(n-j+j) := by rw [Nat.sub_add_cancel (by omega)]
        _ = _ := by rw [pow_add, Even.neg_one_pow (even_iff_two_dvd.mpr he), mul_one]
    rw [Nat.mul_div_cancel' he, hsign, mul_comm]

def scaledTerm (d x : ℝ) : ℂ :=
  (T.map Complex.ofRealHom + (Complex.I * (d*x : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℂ)).det /
    (1+(x:ℂ)^2)^(n+1)

def coefficient (d : ℝ) (j : ℕ) : ℂ :=
  (-1:ℂ)^n * (T.charpoly.coeff j : ℂ) * (-(Complex.I * d))^j

theorem scaled_eq_sum (d x : ℝ) : scaledTerm T d x =
    ∑ j ∈ Finset.range (n+1), coefficient T d j * (term n j x : ℂ) := by
  rw [scaledTerm, det_expansion, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coefficient, term, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_pow,
    Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_pow, Complex.ofReal_mul,
    ← mul_assoc Complex.I, ← neg_mul, mul_pow]
  ring

theorem scaled_formula (d : ℝ) :
    Integrable (scaledTerm T d) ∧ (∫ x : ℝ, scaledTerm T d x) =
      (matrixPolynomial n T d : ℂ) * (moment n 0 : ℂ) := by
  have hi : ∀ j ∈ Finset.range (n+1), Integrable
      (fun x => coefficient T d j * (term n j x : ℂ)) :=
    fun j hj => ((integrable_term (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).ofReal
      (𝕜 := ℂ)).const_mul _
  rw [funext (scaled_eq_sum T d)]
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi, weighted_expansion, Complex.ofReal_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  rw [integral_const_mul, integral_complex_ofReal, coefficient, mul_assoc,
    ← moment, imaginary_moment (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
  push_cast
  ring

end SeriesIntegral
end KneserPoulsen
