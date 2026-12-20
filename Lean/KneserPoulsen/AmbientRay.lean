module

public import KneserPoulsen.SphereNormalization
public import KneserPoulsen.MaximumJet
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Section 3.4. The ray through two ambient heights

In an orthonormal frame the first-order data of z have norm sinh ρ.
The slope in the scalar matrix variable is their jet length, cosh ρ.
The inner product determines l, with the required strict inequality
following directly from Cauchy–Schwarz.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology ContDiff Matrix.Norms.L2Operator

namespace KneserPoulsen

open Garding Matrix

variable {n : ℕ} {γ ε d t : ℝ}

namespace Ray

open MeasureTheory
open scoped RealInnerProductSpace

variable {u v : HeightJet n} {B : Matrix (Fin n) (Fin n) ℝ} {s l a : ℝ}

theorem dot_bound {x y : FirstJet n} (hs : 0 < s) (hy : ‖y‖ = s)
    (hl : ⟪x,y⟫ = l*s) : |l| < jetLength x := by
  have h := abs_real_inner_le_norm x y
  rw [hl, abs_mul, abs_of_pos hs, hy] at h
  exact (le_of_mul_le_mul_right h hs).trans_lt (norm_lt_jetLength x)

theorem shift_length {x y : FirstJet n} (hy : ‖y‖ = s)
    (hl : ⟪x,y⟫ = l*s) (t : ℝ) :
    jetLength (x + t • y) = rayLength (jetLength x) l (t*s) := by
  rw [rayLength, jetLength_sq, jetLength, norm_add_sq_real, real_inner_smul_right,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hy, hl]
  congr 1
  ring

theorem ambient_density (γ : ℝ) (hs : 0 < s) (hu : ‖u.1‖ = s)
    (hl : ⟪v.1,u.1⟫ = l*s) (hv : jetMatrix B v = jetLength v.1 • (identityDirection n).1)
    (hz : jetMatrix B u = jetLength u.1 • (identityDirection n).1) (t : ℝ) :
    jetDensity B γ (v + t • u) =
      γ * scalarDensity n (jetLength v.1) l (jetLength u.1 / s) (t*s) := by
  have he : t*s*(jetLength u.1 / s) = t*jetLength u.1 := by field_simp
  rw [jetDensity, matrixForm, jetPair]
  dsimp only [Prod.fst_add, Prod.smul_fst]
  rw [map_add, map_smul, hv, hz, smul_smul, ← add_smul, shift_length hu hl,
    scalarDensity, he, div_mul_eq_mul_div, mul_div_assoc]
  rfl

theorem integral_ambient_density (hn : 0 < n) (γ : ℝ) (hs : 0 < s) (hu : ‖u.1‖ = s)
    (hl : ⟪v.1,u.1⟫ = l*s) (hv : jetMatrix B v = jetLength v.1 • (identityDirection n).1)
    (hz : jetMatrix B u = jetLength u.1 • (identityDirection n).1) :
    (∫ t in Ioi (0 : ℝ), jetDensity B γ (v + t • u)) =
      γ * (s⁻¹ * (((n-1).factorial : ℝ) / (2*n-1).doubleFactorial *
        ((1+jetLength u.1/s)/(jetLength v.1+l))^n)) := by
  simp_rw [ambient_density γ hs hu hl hv hz]
  rw [integral_const_mul, integral_comp_mul_right_Ioi _ _ hs, zero_mul, smul_eq_mul,
    (ambient_integral hn (dot_bound hs hu hl) _).2]

theorem normalmass (hn : 0 < n) (κ : ℝ) (hs : 0 < s) (hu : ‖u.1‖ = s)
    (hl : ⟪v.1,u.1⟫ = l*s) (hv : jetMatrix B v = jetLength v.1 • (identityDirection n).1)
    (hz : jetMatrix B u = jetLength u.1 • (identityDirection n).1)
    (ha : jetLength v.1 + l = (s+jetLength u.1)*a) :
    (∫ t in Ioi (0 : ℝ), u.1 0 * jetDensity B (massConstant n * κ) (v + t • u)) =
      (u.1 0 * κ / (s^(n+1) * a^n)) / (area n).real univ := by
  have hd := dot_bound hs hu hl
  have hc := jetLength_pos u.1
  have ha' : 0 < a := pos_of_mul_pos_right
    (show 0 < (s+jetLength u.1)*a by rw [← ha]; linarith [(abs_lt.mp hd).1])
    (add_pos hs hc).le
  have he : (1+jetLength u.1/s)/(jetLength v.1+l) = 1 / (s*a) := by
    rw [ha]
    field_simp
  rw [integral_const_mul, integral_ambient_density hn _ hs hu hl hv hz, he,
    div_pow, mul_pow, one_pow, pow_succ]
  calc
    _ = u.1 0 * κ / (s^n * s * a^n) * (massConstant n * ((n-1).factorial : ℝ) /
          (2*n-1).doubleFactorial) := by simp only [div_eq_mul_inv, mul_inv]; ring
    _ = _ := by rw [massConstant_normalization hn]; ring

end Ray
end KneserPoulsen
