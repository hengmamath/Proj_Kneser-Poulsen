module

public import KneserPoulsen.RayDensity

/-!
# The compactified ambient ray

Put τ = t / (1-t). The denominator divided by 1+τ remains positive up
to both endpoints. Dimension n+1 gives the nonnegative exponent n after
including the Jacobian.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology ContDiff Matrix.Norms.L2Operator

namespace KneserPoulsen

open Garding Matrix

variable {n : ℕ} {γ ε d t : ℝ}

namespace Ray

variable {a x y l r b : ℝ}

def radicand (d l t : ℝ) : ℝ :=
  d^2 * (1-t)^2 + 2*l*t*(1-t) + t^2

def compactIntegrand (n : ℕ) (d l b t : ℝ) : ℝ :=
  (1-t)^n * quotient (n+1) (d*(1-t) + b*t) (Real.sqrt (radicand d l t))

theorem radicand_pos (h : |l| < d) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < radicand d l t := by
  have he : radicand d l t = (d^2 - l^2) * (1-t)^2 + (l*(1-t) + t)^2 := by
    unfold radicand
    ring
  rw [he]
  rcases ht.2.eq_or_lt with rfl | ht'
  · simp
  have hd : 0 < d^2 - l^2 := sub_pos.mpr (sq_lt_sq.mpr (h.trans_le (le_abs_self d)))
  exact add_pos_of_pos_of_nonneg (mul_pos hd (pow_pos (sub_pos.mpr ht') 2)) (sq_nonneg _)

theorem radicand_continuous {Y : Type*} [TopologicalSpace Y] {d l t : Y → ℝ}
    (hd : Continuous d) (hl : Continuous l) (ht : Continuous t) :
    Continuous (fun z => radicand (d z) (l z) (t z)) := by
  unfold radicand
  fun_prop

theorem compactIntegrand_continuousOn (n : ℕ) {Y : Type*} [TopologicalSpace Y] {s : Set Y}
    {d l b t : Y → ℝ} (hd : Continuous d) (hl : Continuous l)
    (hb : Continuous b) (ht : Continuous t)
    (h : ∀ z ∈ s, |l z| < d z) (hs : ∀ z ∈ s, t z ∈ Icc (0 : ℝ) 1) :
    ContinuousOn (fun z => compactIntegrand n (d z) (l z) (b z) (t z)) s := by
  have hr := (radicand_continuous hd hl ht).sqrt
  have hn (z) (hz : z ∈ s) := (Real.sqrt_pos.mpr (radicand_pos (h z hz) (hs z hz))).ne'
  have hx := ((hd.mul ((continuous_const (y := (1 : ℝ))).sub ht)).add (hb.mul ht)).continuousOn.div
    hr.continuousOn hn
  have hp := (equalEigenvalues (n+1) (n+1) 1).continuous.comp_continuousOn hx
  exact (((continuous_const (y := (1 : ℝ))).sub ht).pow n).continuousOn.mul
    (hp.div (hr.pow (n+1+1)).continuousOn fun z hz => pow_ne_zero _ (hn z hz))

theorem compactIntegrand_continuous (n : ℕ) (b : ℝ) (h : |l| < d) :
    ContinuousOn (compactIntegrand n d l b) (Icc 0 1) :=
  compactIntegrand_continuousOn n continuous_const continuous_const continuous_const
    continuous_id (fun _ _ => h) (fun _ ht => ht)

theorem radicand_param_deriv (d l b t a : ℝ) :
    HasDerivAt (fun r => radicand (d+r) (l+b*r) t)
      (2 * ((1-t) * ((d+a)*(1-t) + b*t))) a := by
  have h := ((((hasDerivAt_id' a).const_add d).fun_pow 2).mul_const ((1-t)^2)).add
    (((((hasDerivAt_id' a).const_mul b).const_add l).const_mul 2).mul_const t |>.mul_const (1-t))
  unfold radicand
  convert h.add_const (t^2) using 1
  norm_num
  ring

theorem compactIntegrand_deriv (n : ℕ) (d l b : ℝ) (h : |l+b*a| < d+a)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun r => compactIntegrand n (d+r) (l+b*r) b t)
      (-(2*(n+1 : ℕ)+1 : ℝ) * compactIntegrand (n+1) (d+a) (l+b*a) b t) a := by
  have hr := radicand_pos h ht
  let f := fun r => (d+r)*(1-t) + b*t
  let g := fun r => Real.sqrt (radicand (d+r) (l+b*r) t)
  have hf : HasDerivAt f (1-t) a := by
    simpa only [one_mul] using (((hasDerivAt_id' a).const_add d).mul_const (1-t)).add_const (b*t)
  have hg : HasDerivAt g ((1-t) * f a / g a) a := by
    have hs := (radicand_param_deriv d l b t a).sqrt hr.ne'
    rw [mul_div_mul_left _ _ (two_ne_zero (α := ℝ))] at hs
    exact hs
  have he := (quotient_deriv (n+1) hf hg (Real.sqrt_pos.mpr hr)).const_mul ((1-t)^n)
  unfold compactIntegrand
  convert he using 1
  rw [pow_succ]
  unfold f g
  ring

end Ray
end KneserPoulsen
