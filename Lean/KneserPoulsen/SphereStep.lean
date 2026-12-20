module

public import KneserPoulsen.PolarIntegral

/-!
Adding one polar angle

The head coordinate is cos t. The tail has norm sin t on [0, π],
so the inverse on the open interval is determined by arccos.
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

def prependLinear : (ℝ × Space n) →ₗ[ℝ] Space (n+1) where
  toFun z := toLp 2 (head z.1 z.2.ofLp)
  map_add' := by
    intro x y
    ext i
    cases i using Fin.cases <;> simp
  map_smul' := by
    intro a x
    ext i
    cases i using Fin.cases <;> simp

def prepend : (ℝ × Space n) →L[ℝ] Space (n+1) := prependLinear.toContinuousLinearMap

@[simp] theorem prepend_zero (a : ℝ) (v : Space n) : prepend (a,v) 0 = a := rfl

@[simp] theorem prepend_succ (a : ℝ) (v : Space n) (i : Fin n) :
    prepend (a,v) i.succ = v i := head_succ a v.ofLp i

def tailVector (x : Space (n+1)) : Space n := toLp 2 (fun i => x i.succ)

theorem prepend_tail (x : Space (n+1)) : prepend (x 0, tailVector x) = x := by
  ext i
  cases i using Fin.cases <;> simp [tailVector]

theorem tail_prepend (a : ℝ) (x : Space n) : tailVector (prepend (a,x)) = x := by
  ext i
  simp [tailVector]

theorem norm_prepend (a : ℝ) (v : Space n) : ‖prepend (a,v)‖ ^ 2 = a^2 + ‖v‖^2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, EuclideanSpace.norm_sq_eq]
  simp

theorem split_norm (x : Sphere (n+1)) :
    x.val 0 ^ 2 + ‖tailVector x.val‖ ^ 2 = 1 := by
  rw [← norm_prepend, prepend_tail, norm_eq_of_mem_sphere, one_pow]

def latitude (t : ℝ) (x : Sphere n) : Sphere (n+1) :=
  ⟨prepend (Real.cos t, Real.sin t • x.val), mem_sphere_zero_iff_norm.mpr (by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [norm_prepend, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs, sq_abs,
      Real.cos_sq_add_sin_sq, one_pow])⟩

theorem latitude_injective {t s : ℝ} {x y : Sphere n} (ht : t ∈ Ioo 0 π) (hs : s ∈ Ioo 0 π)
    (h : latitude t x = latitude s y) : t = s ∧ x = y := by
  have he : t = s := Real.injOn_cos (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self hs)
    (congrArg (fun z => z.val 0) h)
  subst s
  have hh := congrArg (fun z : Sphere (n+1) => tailVector z.val) h
  simp only [latitude, tail_prepend] at hh
  exact ⟨rfl, Subtype.ext (smul_right_injective _ (Real.sin_pos_of_mem_Ioo ht).ne' hh)⟩

theorem latitude_covers (x : Sphere (n+1)) (hx : x.val (Fin.last (n+1)) ≠ 0) :
    ∃ t ∈ Ioo 0 π, ∃ y : Sphere n, y.val (Fin.last n) ≠ 0 ∧ latitude t y = x := by
  have hn : tailVector x.val (Fin.last n) ≠ 0 := hx
  have ht : tailVector x.val ≠ 0 := by
    intro h
    rw [h] at hn
    exact hn rfl
  have hp := norm_pos_iff.mpr ht
  have he := split_norm x
  have h₁ : -1 < x.val 0 := by nlinarith
  have h₂ : x.val 0 < 1 := by nlinarith
  refine ⟨Real.arccos (x.val 0), ⟨Real.arccos_pos.mpr h₂, Real.arccos_lt_pi.mpr h₁⟩,
    direction (tailVector x.val), ?_, ?_⟩
  · rw [direction_val ht, NormedSpace.normalize, PiLp.smul_apply, smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero hp.ne') hn
  apply Subtype.ext
  simp only [latitude, Real.cos_arccos h₁.le h₂.le, Real.sin_arccos,
    show 1 - x.val 0 ^ 2 = ‖tailVector x.val‖ ^ 2 by linarith,
    Real.sqrt_sq hp.le, direction_val ht, norm_smul_normalize, prepend_tail]

end Stokes
end KneserPoulsen
