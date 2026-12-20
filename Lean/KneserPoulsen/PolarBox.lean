module

public import KneserPoulsen.ConcreteFrame

/-!
The parameter box for spherical coordinates

Only the open box needs to be injective. The exceptional set on the
sphere is contained in the last coordinate hyperplane.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace Matrix MeasureTheory WithLp
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

open Hyperbolic Radial Flat

namespace Stokes

open scoped Real

def openBox (a b : Fin n → ℝ) := univ.pi fun i => Ioo (a i) (b i)

theorem mem_openBox {a b x : Fin n → ℝ} : x ∈ openBox a b ↔ ∀ i, a i < x i ∧ x i < b i :=
  mem_univ_pi

theorem openBox_measurable (a b : Fin n → ℝ) : MeasurableSet (openBox a b) :=
  MeasurableSet.pi (Set.to_countable _) fun _ _ => measurableSet_Ioo

theorem openBox_ae (a b : Fin n → ℝ) : openBox a b =ᵐ[volume] Icc a b :=
  Measure.univ_pi_Ioo_ae_eq_Icc

theorem head_mem_openBox {r s t : ℝ} {a b x : Fin n → ℝ} :
    head t x ∈ openBox (head r a) (head s b) ↔ t ∈ Ioo r s ∧ x ∈ openBox a b := by
  simp only [mem_openBox, Fin.forall_fin_succ, head_zero, head_succ, mem_Ioo]

theorem head_translate (t : ℝ) (x : Fin n → ℝ) (j : Fin n) (s : ℝ) :
    head t x + s • basisVector j.succ = head t (x + s • basisVector j) := by
  ext i
  cases i using Fin.cases <;> simp [basisVector, Pi.single_apply, Ne.symm (Fin.succ_ne_zero _)]

theorem head_increment (t : ℝ) (x : Fin n → ℝ) (s : ℝ) :
    head t x + s • basisVector 0 = head (t+s) x := by
  ext i
  cases i using Fin.cases <;> simp [basisVector]

theorem head_eta (x : Fin (n+1) → ℝ) : head (x 0) (x ∘ Fin.succ) = x := by
  ext i
  cases i using Fin.cases <;> simp

structure PolarBox (n : ℕ) where
  a : Fin n → ℝ
  b : Fin n → ℝ
  le : a ≤ b
  point : (Fin n → ℝ) → Sphere n
  smooth : ContDiff ℝ ∞ (Subtype.val ∘ point)
  boundary : Boundary point a b
  nonneg : ∀ x ∈ openBox a b, 0 ≤ roundJacobian point x
  inj : InjOn point (openBox a b)
  covers : ∀ x : Sphere n, x.val (Fin.last n) ≠ 0 → x ∈ point '' openBox a b

namespace PolarBox

variable (P : PolarBox n)

theorem continuous_point : Continuous P.point :=
  continuous_induced_rng.mpr P.smooth.continuous

theorem continuous_vectors (i : Fin n) : Continuous (fun y => angularVectors P.point y i) :=
  (P.smooth.continuous_fderiv (by simp)).clm_apply continuous_const

theorem continuous_jacobian : Continuous (roundJacobian P.point) := by
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  cases i using Fin.cases with
  | zero =>
    simp only [radialRows, of_apply, Fin.cons_zero]
    exact (PiLp.continuous_apply _ _ _).comp P.smooth.continuous
  | succ i =>
    simp only [radialRows, of_apply, Fin.cons_succ]
    exact (PiLp.continuous_apply _ _ _).comp (P.continuous_vectors i)

end PolarBox
end Stokes
end KneserPoulsen
