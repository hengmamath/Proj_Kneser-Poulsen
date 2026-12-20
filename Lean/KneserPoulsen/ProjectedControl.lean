module

public import KneserPoulsen.ConvexThreshold

/-!
Projecting a fixed list of directions to a moving tangent plane and accounting for the radial terms.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace Matrix MeasureTheory
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

open Hyperbolic Radial Flat

namespace StrictSupport

variable {u : Space (n+1) → ℝ} {p θ : Space (n+1)}

namespace Frame

variable (D : Frame u θ)

open scoped MatrixOrder Matrix.Norms.L2Operator
open Garding

variable {a t ε ρ : ℝ} {q : Space (n+1)} {Z : Space (n+1) →L[ℝ] Space (n+1)}
  {C M : Matrix (Fin n) (Fin n) ℝ} {V : Fin n → Space (n+1)}

def tangential (θ : Space (n+1)) (V : Fin n → Space (n+1)) (i : Fin n) :=
  V i - ⟪θ,V i⟫ • θ

def radialTerm (θ q : Space (n+1)) (V : Fin n → Space (n+1)) :=
  ∑ i, (2 * ⟪θ,V i⟫ * ⟪q,V i⟫ - ⟪θ,V i⟫^2 * ⟪q,θ⟫)

theorem tangential_inner (hh : ‖θ‖ = 1) (V : Fin n → Space (n+1)) (i : Fin n) :
    ⟪θ,tangential θ V i⟫ = 0 := by
  rw [tangential,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hh]
  ring

theorem quadratic_split (hz : ∀ v w, ⟪Z v,w⟫ = ⟪Z w,v⟫) (hr : Z θ = q)
    (V : Fin n → Space (n+1)) :
    (∑ i, ⟪Z (V i),V i⟫) =
      (∑ i, ⟪Z (tangential θ V i),tangential θ V i⟫) + radialTerm θ q V := by
  rw [radialTerm,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [tangential,map_sub,map_smul,inner_sub_left,inner_sub_right,real_inner_smul_left,
    real_inner_smul_right,hz (V i) θ,hr]
  ring

def projectedControl (V : Fin n → Space (n+1)) :=
  (D.rows (tangential θ V))ᴴ * D.rows (tangential θ V)

def normalizedControl (V : Fin n → Space (n+1)) :=
  (D.projectedControl V).trace⁻¹ • D.projectedControl V

def projectedThreshold (ε t : ℝ) (V : Fin n → Space (n+1)) (a : ℝ) (q : Space (n+1)) :=
  (D.projectedControl V).trace * D.threshold ε t (D.normalizedControl V) a q + radialTerm θ q V

theorem normalized_mem (hp : 0 < (D.projectedControl V).trace) : D.normalizedControl V ∈ controls n := by
  refine ⟨(posSemidef_conjTranspose_mul_self _).smul (inv_nonneg.mpr hp.le),?_⟩
  rw [normalizedControl,Matrix.trace_smul,smul_eq_mul,inv_mul_cancel₀ hp.ne']

variable (hu : StrictSupport u) (hh : ‖θ‖ = 1) (hn : 2 ≤ n) (hε : 0 ≤ ε)

include hu hh

theorem projected_control_eq (hC : C ∈ controls n) :
    D.projectedControl (D.controlVectors (CFC.sqrt C)) = C := by
  have he : tangential θ (D.controlVectors (CFC.sqrt C)) = D.controlVectors (CFC.sqrt C) := by
    funext i
    rw [tangential,D.controlVectors_tangent hh,zero_smul,sub_zero]
  rw [projectedControl,he,D.rows_controlVectors hu hh,sqrt_control hC]

theorem projected_threshold_eq (hC : C ∈ controls n) (a : ℝ) (q : Space (n+1)) :
    D.projectedThreshold ε t (D.controlVectors (CFC.sqrt C)) a q = D.threshold ε t C a q := by
  simp only [projectedThreshold,normalizedControl,D.projected_control_eq hu hh hC,hC.2,inv_one,
    one_smul,one_mul,radialTerm,D.controlVectors_tangent hh,mul_zero,zero_mul,ne_eq,
    OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sub_zero,Finset.sum_const_zero,add_zero]

include hn hε in
theorem projected_lower (hp : 0 < (D.projectedControl V).trace) (hr : Z θ = q)
    (hz : ∀ v w, ⟪Z v,w⟫ = ⟪Z w,v⟫)
    (ha : relaxJet (D.sliceJet a q Z) t ∈ admissibleJets D.frame (massConstant n * D.second.det) ε) :
    D.projectedThreshold ε t V a q ≤ ∑ i, ⟪Z (V i),V i⟫ := by
  have ht := (D.slice_control hu hh hn hε hz).mp ha
    _ (D.normalized_mem hp)
  rw [projectedThreshold,quadratic_split hz hr]
  refine add_le_add (le_trans (mul_le_mul_of_nonneg_left ht hp.le) ?_) le_rfl
  rw [normalizedControl,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,
    mul_inv_cancel_left₀ hp.ne',projectedControl,D.trace_quadratic,
    D.controlVectors_rows hu hh (tangential_inner hh V)]

end Frame
end StrictSupport
end KneserPoulsen
