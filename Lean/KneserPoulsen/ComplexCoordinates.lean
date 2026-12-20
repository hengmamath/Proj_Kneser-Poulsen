module

public import KneserPoulsen.AmbientArea
public import KneserPoulsen.SelfAdjoint

/-!
§3.2. Complex coordinates for Lorentz vectors

The last coordinate is time. The complex bilinear extension of the
Lorentz form agrees with the real form on real vectors.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace Matrix
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

open Hyperbolic Radial Flat

namespace Stokes

def realCoordinates (z : Space (n+1) × ℝ) : Fin (n+2) → ℝ :=
  Fin.snoc (α := fun _ => ℝ) (fun i => z.1 i) z.2

def packLinear : (Space (n+1) × ℝ) →ₗ[ℝ] (Fin (n+2) → ℂ) where
  toFun z := fun i => (realCoordinates z i : ℂ)
  map_add' := by
    intro x y
    ext i
    cases i using Fin.lastCases <;> simp [realCoordinates]
  map_smul' := by
    intro a x
    ext i
    cases i using Fin.lastCases <;> simp [realCoordinates, Complex.real_smul]

def pack : (Space (n+1) × ℝ) →L[ℝ] (Fin (n+2) → ℂ) :=
  packLinear.toContinuousLinearMap

theorem pack_apply (z : Space (n+1) × ℝ) (i : Fin (n+2)) :
    pack z i = (realCoordinates z i : ℂ) := rfl

theorem pack_space (z : Space (n+1) × ℝ) (i : Fin (n+1)) :
    pack z i.castSucc = (z.1 i : ℂ) := by rw [pack_apply, realCoordinates, Fin.snoc_castSucc]

theorem pack_time (z : Space (n+1) × ℝ) : pack z (Fin.last (n+1)) = (z.2 : ℂ) := by
  rw [pack_apply, realCoordinates, Fin.snoc_last]

def lorentz : (Fin (n+2) → ℂ) →ₗ[ℂ] (Fin (n+2) → ℂ) →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun x y =>
    (∑ i : Fin (n+1), x i.castSucc * y i.castSucc) - x (Fin.last (n+1)) * y (Fin.last (n+1)))
    (by intros; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring)
    (by intros; simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]; ring)
    (by intros; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring)
    (by
      intro a x y
      simp only [Pi.smul_apply, smul_eq_mul, mul_sub, Finset.mul_sum, mul_left_comm])

theorem lorentz_square (z : Fin (n+2) → ℂ) : lorentzSquare z = lorentz z z := by
  simp only [lorentzSquare, lorentz, LinearMap.mk₂_apply, sq]

theorem lorentz_comm (x y : Fin (n+2) → ℂ) : lorentz x y = lorentz y x := by
  simp only [lorentz, LinearMap.mk₂_apply, mul_comm]

theorem lorentz_pack (x y : Space (n+1) × ℝ) :
    lorentz (pack x) (pack y) = ((⟪x.1, y.1⟫ - x.2*y.2 : ℝ) : ℂ) := by
  simp only [lorentz, LinearMap.mk₂_apply, pack_space, pack_time,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, star_trivial]
  push_cast
  simp only [mul_comm]

end Stokes
end KneserPoulsen
