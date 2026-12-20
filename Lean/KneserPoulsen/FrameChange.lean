module

public import KneserPoulsen.FrameContinuity
public import KneserPoulsen.MatrixGradient

/-!
§3.1. A change of tangent frame

The first direction is fixed. The remaining n columns transform the
induced metric, second fundamental form and height form together.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace Matrix 
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

open Hyperbolic Radial Flat

namespace StrictSupport

variable {u : Space (n+1) → ℝ} {p θ : Space (n+1)}

namespace Frame

variable (D : Frame u θ)

variable (D' : Frame u θ)

def change : Matrix (Fin n) (Fin n) ℝ :=
  of fun i j => ⟪D.basis i.succ, D'.basis j.succ⟫

theorem change_basis (j : Fin n) :
    D'.basis j.succ = ∑ i, D.change D' i j • D.basis i.succ := by
  have he := D.basis.sum_repr' (D'.basis j.succ)
  rw [Fin.sum_univ_succ, D.first_vector, ← D'.first_vector,
    D'.basis.orthonormal.2 (Fin.succ_ne_zero j).symm, zero_smul, zero_add] at he
  exact he.symm

theorem change_q (j : Fin n) : D'.q j.succ = ∑ i, D.change D' i j • D.q i.succ := by
  rw [q, D.change_basis D' j, map_sum]
  simp only [map_smul, q]

theorem change_v (j : Fin n) : D'.v j = ∑ i, D.change D' i j • D.v i := by
  rw [v, D.change_q D' j, inner_sum, Finset.sum_smul, ← Finset.sum_sub_distrib,
    Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_smul_right, mul_smul, ← smul_sub, smul_comm, v]

theorem change_orthogonal : (D.change D')ᴴ * D.change D' = 1 := by
  ext i j
  have he := D.basis.sum_inner_mul_inner (D'.basis i.succ) (D'.basis j.succ)
  rw [Fin.sum_univ_succ, D.first_vector, ← D'.first_vector,
    D'.basis.orthonormal.2 (Fin.succ_ne_zero i), zero_mul, zero_add,
    orthonormal_iff_ite.mp D'.basis.orthonormal] at he
  simp only [Matrix.mul_apply, conjTranspose_apply, star_trivial, change, of_apply,
    Matrix.one_apply]
  simp_rw [show ∀ k : Fin n, ⟪D.basis k.succ, D'.basis i.succ⟫ =
    ⟪D'.basis i.succ, D.basis k.succ⟫ from fun _ => real_inner_comm _ _]
  simpa only [Fin.succ_inj] using he

theorem change_pairing (A B : Space (n+1) →L[ℝ] Space (n+1))
    (φ ψ : Space (n+1) →L[ℝ] ℝ) :
    (of fun i j => ⟪A (D'.v i), B (D'.v j)⟫ - φ (D'.v i) * ψ (D'.v j)) =
      (D.change D')ᴴ * (of fun i j => ⟪A (D.v i), B (D.v j)⟫ - φ (D.v i) * ψ (D.v j)) *
        D.change D' := by
  ext i j
  rw [of_apply, D.change_v D' i, D.change_v D' j]
  simp only [map_sum, map_smul, smul_eq_mul, inner_sum, sum_inner, real_inner_smul_left,
    real_inner_smul_right, Matrix.mul_apply, conjTranspose_apply, star_trivial, of_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem change_second : D'.second = (D.change D')ᴴ * D.second * D.change D' :=
  D.change_pairing D' _ _ _ _

theorem change_form (F : Space (n+1) → ℝ) :
    D'.heightForm F = (D.change D')ᴴ * D.heightForm F * D.change D' :=
  D.change_pairing D' _ _ _ _

theorem first_norm_eq (F : Space (n+1) → ℝ) : ‖D.first F‖ = ‖D'.first F‖ := by
  rw [first, first, D.basis.repr.norm_map, D'.basis.repr.norm_map]

end Frame
end StrictSupport
end KneserPoulsen
