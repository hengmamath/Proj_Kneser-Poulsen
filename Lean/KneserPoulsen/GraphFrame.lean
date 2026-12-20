module

public import KneserPoulsen.GraphColumns
public import KneserPoulsen.GraphCongruence

/-!
Ambient graph integrand before multiplication by the radial and volume factors.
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

open scoped Matrix.Norms.L2Operator
open Garding
variable {a ρ t : ℝ} {q : Space (n+1)}
    {Z : Space (n+1) →L[ℝ] Space (n+1)}

variable (e : OrthonormalBasis (Fin (n+1)) ℝ (Space (n+1)))
    (D' : Frame u θ)
variable {δ ε : ℝ} {A B : Space (n+1) →L[ℝ] Space (n+1)}

def graphColumns (δ : ℝ) :=
  (Real.sqrt (δ * r u θ))⁻¹ • (D.columns e * D.frame)

def graphBase (a : ℝ) (q : Space (n+1)) (δ t : ℝ) :=
  D.frameᴴ * (D.sliceForm a q ((-δ⁻¹) • .id ℝ _) +
    t • (1 : Matrix (Fin n) (Fin n) ℝ)) * D.frame

def graphValue (a : ℝ) (q : Space (n+1)) (δ t ε : ℝ) (A : Space (n+1) →L[ℝ] Space (n+1)) :=
  GraphPolynomial.density (ambientMatrix e A) (D.graphColumns e δ) (D.graphBase a q δ t)
    (jetLength (D.sliceFirst a q)) (massConstant n * D.second.det) ε

variable (hu : StrictSupport u) (hh : ‖θ‖ = 1)
include hu hh

theorem graphColumns_change (δ : ℝ) :
    D'.graphColumns e δ = D.graphColumns e δ * D.transition D' := by
  rw [graphColumns,graphColumns,D.change_columns e D',Matrix.smul_mul,
    Matrix.mul_assoc,Matrix.mul_assoc,D.transition_eq D' hu hh]

theorem graphBase_change (a : ℝ) (q : Space (n+1)) (δ t : ℝ) :
    D'.graphBase a q δ t = (D.transition D')ᴴ * D.graphBase a q δ t * D.transition D' := by
  rw [graphBase,graphBase,D.congruence D' hu hh, D.change_slice D']

theorem graphValue_change (a : ℝ) (q : Space (n+1)) (δ t ε : ℝ)
    (A : Space (n+1) →L[ℝ] Space (n+1)) :
    D'.graphValue e a q δ t ε A = D.graphValue e a q δ t ε A := by
  have he : jetLength (D'.sliceFirst a q) = jetLength (D.sliceFirst a q) := by
    rw [jetLength,jetLength,sliceFirst,sliceFirst,D'.basis.repr.norm_map,D.basis.repr.norm_map]
  rw [graphValue,graphValue, D.graphColumns_change e D' hu hh, D.graphBase_change D' hu hh,
    D.second_det hu hh, D'.second_det hu hh,he,
    GraphPolynomial.density_conjugate (D.transition_orthogonal D' hu hh)]

end Frame
end StrictSupport
end KneserPoulsen
