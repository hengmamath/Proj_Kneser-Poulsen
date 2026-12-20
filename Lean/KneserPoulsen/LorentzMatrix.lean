module

public import KneserPoulsen.ComplexCoordinates

/-!
§3.2. The Lorentz frame in the Stokes rectangle

Rows are ordered as b, N and the n tangent vectors. Thus row 1 is
timelike even though the timelike coordinate is the last column.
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

open Stokes

def vectors : Fin (n+2) → Space (n+1) × ℝ :=
  Fin.cons (D.q 0, D.t 0) (Fin.cons (N u θ, κ (N u θ))
    (fun i : Fin n => (D.q i.succ, D.t i.succ)))

def realMatrix : Matrix (Fin (n+2)) (Fin (n+2)) ℝ :=
  of fun i => realCoordinates (D.vectors i)

def complexMatrix := D.realMatrix.map Complex.ofRealHom

theorem complex_apply (i : Fin (n+2)) : D.complexMatrix i = pack (D.vectors i) := rfl

theorem row_zero : D.complexMatrix 0 = pack (D.q 0, D.t 0) := by
  rw [D.complex_apply, vectors, Fin.cons_zero]

theorem row_normal :
    D.complexMatrix (0 : Fin (n+1)).succ = pack (N u θ, κ (N u θ)) := by
  rw [D.complex_apply, vectors, Fin.cons_succ, Fin.cons_zero]

theorem row_tangent (i : Fin n) : D.complexMatrix i.succ.succ = pack (D.q i.succ, D.t i.succ) := by
  rw [D.complex_apply, vectors, Fin.cons_succ, Fin.cons_succ]

theorem spatial_pair (i j : Fin (n+1)) :
    lorentz (pack (D.q i, D.t i)) (pack (D.q j, D.t j)) = if i = j then 1 else 0 := by
  rw [lorentz_pack]
  simp only [D.metric, apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero]

theorem normal_pair (i : Fin (n+1)) :
    lorentz (pack (D.q i, D.t i)) (pack (N u θ, κ (N u θ))) = 0 := by
  rw [lorentz_pack]
  simp only [q, t, real_inner_comm (N u θ) (boostLinear _ _), boostLinear_tangent,
    mul_comm, sub_self, Complex.ofReal_zero]

theorem normal_square (x : Space (n+1)) : lorentz (pack (x, κ x)) (pack (x, κ x)) = -1 := by
  rw [lorentz_pack]
  simp only [real_inner_self_eq_norm_sq, ← sq, κ_sq]
  push_cast
  ring

theorem pair_plane (k l : ℂ) (w : Fin n → ℂ) :
    lorentz (D.complexMatrix 0) (combination D.complexMatrix k l w) = k := by
  simp only [combination, D.row_zero, D.row_normal, D.row_tangent, map_add, map_smul, map_sum,
    D.spatial_pair, D.normal_pair, smul_eq_mul]
  simp [Ne.symm (Fin.succ_ne_zero _)]

theorem pair_normal (k l : ℂ) (w : Fin n → ℂ) :
    lorentz (D.complexMatrix (0 : Fin (n+1)).succ) (combination D.complexMatrix k l w) = -l := by
  have h (i : Fin (n+1)) :
      lorentz (pack (N u θ, κ (N u θ))) (pack (D.q i, D.t i)) = 0 := by
    rw [lorentz_comm, D.normal_pair]
  simp only [combination, D.row_zero, D.row_normal, D.row_tangent, map_add, map_smul, map_sum,
    h, normal_square]
  simp

theorem pair_tangent (k l : ℂ) (w : Fin n → ℂ) (i : Fin n) :
    lorentz (D.complexMatrix i.succ.succ) (combination D.complexMatrix k l w) = w i := by
  simp only [combination, D.row_zero, D.row_normal, D.row_tangent, map_add, map_smul, map_sum,
    D.spatial_pair, D.normal_pair, smul_eq_mul]
  simp

theorem complex_orthonormal : Stokes.Orthonormal D.complexMatrix := by
  intro k l w
  rw [lorentz_square]
  have he (v : Fin (n+2) → ℂ) :
      lorentz v (combination D.complexMatrix k l w) =
        k * lorentz (D.complexMatrix 0) v + l * lorentz (D.complexMatrix (0 : Fin (n+1)).succ) v +
        ∑ i, w i * lorentz (D.complexMatrix i.succ.succ) v := by
    simp only [combination, map_add, map_smul, map_sum, smul_eq_mul]
    rw [lorentz_comm v _, lorentz_comm v _]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [lorentz_comm]
  rw [he, D.pair_plane, D.pair_normal]
  simp only [D.pair_tangent, sq]
  ring

end Frame
end StrictSupport
end KneserPoulsen
