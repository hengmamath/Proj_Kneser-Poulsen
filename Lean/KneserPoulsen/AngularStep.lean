module

public import KneserPoulsen.SphereStep
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
Angular derivatives for one additional angle

The polar derivative has first coordinate −sin t, while all other
derivatives have first coordinate zero.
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

def suspend (p : (Fin n → ℝ) → Sphere n) (y : Fin (n+1) → ℝ) :=
  latitude (y 0) (p (y ∘ Fin.succ))

variable {p : (Fin n → ℝ) → Sphere n}

theorem suspend_head (p : (Fin n → ℝ) → Sphere n) (t : ℝ) (y : Fin n → ℝ) :
    suspend p (head t y) = latitude t (p y) := by simp [suspend]

theorem suspend_smooth (h : ContDiff ℝ ∞ (Subtype.val ∘ p)) :
    ContDiff ℝ ∞ (Subtype.val ∘ suspend p) := by
  have ht : ContDiff ℝ ∞ (fun x : Fin (n+1) → ℝ => x ∘ Fin.succ) :=
    contDiff_pi.mpr fun i => contDiff_apply ℝ (fun _ : Fin (n+1) => ℝ) i.succ
  have hc : ContDiff ℝ ∞ (fun x : Fin (n+1) → ℝ => x 0) := contDiff_apply ℝ _ _
  exact prepend.contDiff.comp (hc.cos.prodMk (hc.sin.smul (h.comp ht)))

theorem suspend_first (h : ContDiff ℝ ∞ (Subtype.val ∘ p)) (t : ℝ) (y : Fin n → ℝ) :
    angularVectors (suspend p) (head t y) 0 =
      prepend (-Real.sin t, Real.cos t • (p y).val) := by
  have hd := directional ((suspend_smooth h).differentiable (by simp) (head t y)) (basisVector 0)
  simp only [Function.comp_apply, head_increment, suspend_head] at hd
  have ha := (hasDerivAt_id' (0:ℝ)).const_add t
  have hb := prepend.hasFDerivAt.comp_hasDerivAt (0:ℝ)
    (ha.cos.prodMk (ha.sin.smul_const (p y).val))
  have he := hd.unique hb
  simpa only [angularVectors, add_zero, mul_one] using he

theorem suspend_succ (h : ContDiff ℝ ∞ (Subtype.val ∘ p)) (t : ℝ) (y : Fin n → ℝ)
    (i : Fin n) :
    angularVectors (suspend p) (head t y) i.succ =
      prepend (0, Real.sin t • angularVectors p y i) := by
  have hd := directional ((suspend_smooth h).differentiable (by simp) (head t y))
    (basisVector i.succ)
  simp only [Function.comp_apply, head_translate, suspend_head] at hd
  have ha := directional (h.differentiable (by simp) y) (basisVector i)
  have hb := prepend.hasFDerivAt.comp_hasDerivAt (0:ℝ)
    ((hasDerivAt_const (0:ℝ) (Real.cos t)).prodMk (ha.const_smul (Real.sin t)))
  exact hd.unique hb

theorem scaled_rows_det (a s : ℝ) (x : Space (n+1)) (V : Fin n → Space (n+1)) :
    (radialRows (a • x) (fun i => s • V i)).det = a * (s ^ n * (radialRows x V).det) := by
  rw [radialRows_det _ V _ (s • (1 : Matrix (Fin n) (Fin n) ℝ))
    (by intro i; simp [Matrix.one_apply]), Matrix.det_smul, det_one, Fintype.card_fin, mul_one]
  have he : (radialRows (a • x) V).det = a * (radialRows x V).det := by
    rw [det_succ_row_zero, det_succ_row_zero (radialRows x V), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hm : (radialRows (a • x) V).submatrix Fin.succ i.succAbove =
        (radialRows x V).submatrix Fin.succ i.succAbove := by
      ext j k
      simp [radialRows]
    rw [hm]
    simp only [radialRows, of_apply, Fin.cons_zero, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [he, mul_left_comm]

end Stokes
end KneserPoulsen
