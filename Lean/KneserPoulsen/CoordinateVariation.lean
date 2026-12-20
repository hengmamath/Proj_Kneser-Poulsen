module

public import KneserPoulsen.PositiveEigenvalues
import Mathlib.Tactic.Linarith

/-!
# First-order variation in eigenvalue coordinates

Comparison of increments gives the bound by the identity derivative.
A closed ray in one coordinate has a least point, where the unshifted
polynomial vanishes.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology

namespace KneserPoulsen

variable {m n : ℕ} {d x y t : ℝ} {s : Multiset ℝ}

def identityDerivative (n : ℕ) (s : Multiset ℝ) (d : ℝ) : ℝ :=
  (eigenvalueShift n s d).derivative.eval 0

theorem identityDerivative_isDeriv (n : ℕ) (s : Multiset ℝ) (d : ℝ) :
    HasDerivAt (fun t : ℝ => eigenPolynomial n (s.map (fun x => t + x)) d)
      (identityDerivative n s d) 0 := by
  simp_rw [← eigenvalueShift_eval]
  exact Polynomial.hasDerivAt _ _

theorem diagonalPair_continuous (m : ℕ) (d : ℝ) :
    Continuous (fun r : Fin m → ℝ => diagonalPair r d) :=
  (continuous_id.matrix_diagonal.subtype_mk (fun r => Matrix.isSymm_diagonal r)).prodMk
    continuous_const

theorem diagonalPair_scale (r : Fin m → ℝ) (a d : ℝ) :
    a • diagonalPair r d = diagonalPair ((fun x => a * x) ∘ r) (a * d) := by
  apply Prod.ext
  · apply Subtype.ext
    exact (Matrix.diagonal_smul a r).symm
  · rfl

theorem eigenPolynomial_scale (hm : s.card ≤ n) (a d : ℝ) :
    eigenPolynomial n (s.map (fun x => a * x)) (a * d) =
      a ^ s.card * eigenPolynomial n s d := by
  obtain ⟨r, hr⟩ := ofFn_exists s
  have he := (matrixForm_direction hm).homogeneous a (diagonalPair r d)
  rwa [diagonalPair_scale, diagonal_value, diagonal_value, ← List.map_ofFn, ← Multiset.map_coe,
    hr] at he

namespace OnBranch

theorem scale (h : OnBranch n s d) {a : ℝ} (ha : 0 ≤ a) :
    OnBranch n (s.map (fun x => a * x)) (a * d) := by
  obtain ⟨r, hr⟩ := ofFn_exists s
  have hu : diagonalPair r d ∈ Γ n s.card := (diagonal_mem h.1 r d).mpr (by rwa [hr])
  have hv : a • diagonalPair r d ∈ Γ n s.card := (matrixForm_direction h.1).scale hu ha
  rwa [diagonalPair_scale, diagonal_mem h.1, ← List.map_ofFn, ← Multiset.map_coe, hr] at hv

theorem raise_tail (h : OnBranch n (x ::ₘ s) d) (ht : 0 ≤ t) :
    eigenPolynomial n (x ::ₘ s) d ≤
      eigenPolynomial n (x ::ₘ s.map (fun y => t + y)) d := by
  obtain ⟨r, hr⟩ := ofFn_exists s
  have he (x : ℝ) (q : Fin s.card → ℝ) :
      (↑(List.ofFn (Fin.cons x q)) : Multiset ℝ) = x ::ₘ (↑(List.ofFn q) : Multiset ℝ) := by
    rw [List.ofFn_cons, Multiset.cons_coe]
  have hu : OnBranch n (List.ofFn (Fin.cons x r)) d := by rwa [he, hr]
  have hl : (Fin.cons x r : Fin (s.card + 1) → ℝ) ≤ Fin.cons x ((fun y => t + y) ∘ r) := by
    intro i
    cases i using Fin.cases
    · simp
    · simpa using ht
  have ha := (hu.mono hl).2
  rwa [he, he, ← List.map_ofFn, ← Multiset.map_coe, hr] at ha

theorem partial_le_identity (h : OnBranch n (x ::ₘ s) d) :
    eigenPolynomial n s d ≤ identityDerivative n (x ::ₘ s) d := by
  apply ge_of_tendsto ((eigenvalueShift n (x ::ₘ s) d).hasDerivAt 0).tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin] with a ha
  change 0 < a at ha
  have he := (h.increase (le_add_of_nonneg_right ha.le)).1.raise_tail ha.le
  rw [eigenPolynomial_add] at he
  rw [zero_add, shift_eval_zero, eigenvalueShift_eval, Multiset.map_cons, add_comm a x,
    smul_eq_mul, le_inv_mul_iff₀ ha]
  exact le_sub_iff_add_le'.mpr he

theorem least_coordinate (h : OnBranch n (x ::ₘ s) d) :
    ∃ z : ℝ, OnBranch n (z ::ₘ s) d ∧ eigenPolynomial n (z ::ₘ s) d = 0 ∧
      ∀ y : ℝ, OnBranch n (y ::ₘ s) d → z ≤ y := by
  obtain ⟨r, hr⟩ := ofFn_exists s
  have hm : s.card + 1 ≤ n := by simpa using h.1
  let f := fun y : ℝ => diagonalPair (Fin.cons y r) d
  have hf : Continuous f := by
    apply (diagonalPair_continuous _ _).comp
    apply continuous_pi
    intro i
    cases i using Fin.cases
    · simp only [Fin.cons_zero]
      exact continuous_id
    · simp only [Fin.cons_succ]
      exact continuous_const
  have he (y : ℝ) : f y ∈ Γ n (s.card + 1) ↔ OnBranch n (y ::ₘ s) d := by
    rw [show f y = diagonalPair (Fin.cons y r) d from rfl, diagonal_mem hm,
      List.ofFn_cons, ← Multiset.cons_coe, hr]
  let S := f ⁻¹' Γ n (s.card + 1)
  have hb : BddBelow S := ⟨0, fun y hy => ((he y).mp hy).eigen_nonneg
    (Multiset.mem_cons_self _ _)⟩
  have hg := matrixForm_direction hm
  have hc : IsClosed S := hg.isClosed_cone.preimage hf
  let z := sInf S
  have hz : z ∈ S := hc.csInf_mem ⟨x, (he x).mpr h⟩ hb
  have hz' := (he z).mp hz
  refine ⟨z, hz', le_antisymm ?_ hz'.nonneg, fun y hy => csInf_le hb ((he y).mpr hy)⟩
  by_contra! hpos
  have hi : f z ∈ Garding.strict (matrixForm n) (identityDirection (s.card + 1)) := by
    intro t ht
    rcases ht.eq_or_lt with heq | ht
    · rw [← heq, zero_smul, add_zero]
      change 0 < matrixForm n (diagonalPair (Fin.cons z r) d)
      rwa [diagonal_value, List.ofFn_cons, ← Multiset.cons_coe, hr]
    · exact (show f z ∈ Γ n (s.card + 1) from hz) t ht
  have hopen := hg.isOpen_strict.preimage hf
  obtain ⟨y, hy, hyz⟩ := (((hopen.eventually_mem (x := z) hi).filter_mono
    (nhdsWithin_le_nhds (s := Iio z))).and (eventually_mem_nhdsWithin (s := Iio z))).exists
  exact (not_le.mpr (show y < z from hyz)) (csInf_le hb (Garding.strict_subset hy))

end OnBranch

end KneserPoulsen
