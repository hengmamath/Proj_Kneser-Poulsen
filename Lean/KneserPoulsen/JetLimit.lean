module

public import KneserPoulsen.RaisedLimit

/-!
§10.3. Convergence of the normalized geometric data

The limiting height has value one, with zero first and second derivatives.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace Matrix 
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

open Hyperbolic Radial Flat

open StrictSupport

namespace RegularSupport

variable {u : Space (n+1) → ℝ} {p θ : Space (n+1)}

open Filter
open scoped Filter

open scoped MatrixOrder Matrix.Norms.L2Operator
open Garding

section

variable {ι : Type} {l : Filter ι} {a : ι → ℝ} {x : ι → FirstJet n}

theorem first_limit (ha : Tendsto a l atTop) (h₀ : ∀ j, x j 0 = a j)
    (hd : ∀ i : Fin n, Tendsto (fun j => x j i.succ / a j) l (𝓝 0)) :
    Tendsto (fun j => (a j)⁻¹ • x j) l (𝓝 (EuclideanSpace.single 0 1)) := by
  have h : Tendsto (fun j => ((a j)⁻¹ • x j).ofLp) l
      (𝓝 (EuclideanSpace.single (0 : Fin (n+1)) (1:ℝ)).ofLp) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    cases i using Fin.cases with
    | zero =>
      simp only [PiLp.smul_apply, smul_eq_mul, h₀, EuclideanSpace.single, PiLp.single_apply,
        ite_true]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [ha.eventually (eventually_gt_atTop 0)] with j hj
      exact (inv_mul_cancel₀ hj.ne').symm
    | succ i =>
      simp only [PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.single_apply,
        ite_eq_right (Fin.succ_ne_zero i), ← div_eq_inv_mul]
      exact hd i
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin (n+1) => ℝ)).tendsto _).comp h

theorem length_limit (ha : Tendsto a l atTop)
    (hx : Tendsto (fun j => (a j)⁻¹ • x j) l (𝓝 (EuclideanSpace.single 0 1))) :
    Tendsto (fun j => jetLength (x j) / a j) l (𝓝 1) := by
  have h := ((ha.inv_tendsto_atTop.pow 2).add (hx.norm.pow 2)).sqrt
  simp at h
  refine h.congr' ?_
  filter_upwards [ha.eventually (eventually_gt_atTop 0)] with j hj
  rw [← inv_pow, norm_smul_of_nonneg (inv_pos.mpr hj).le, mul_pow, ← mul_one_add, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (inv_pos.mpr hj).le, jetLength, div_eq_inv_mul]

theorem jet_limit {U : ι → HeightJet n} {W : ι → Matrix (Fin n) (Fin n) ℝ}
    (ha : Tendsto a l atTop) (h₀ : ∀ j, (U j).1 0 = a j)
    (hd : ∀ i : Fin n, Tendsto (fun j => (U j).1 i.succ / a j) l (𝓝 0))
    (he : ∀ j, (U j).2.val + (U j).1 0 • (1 : Matrix (Fin n) (Fin n) ℝ) = W j)
    (hw : Tendsto (fun j => (a j)⁻¹ • W j) l (𝓝 1)) :
    Tendsto (fun j => (a j)⁻¹ • U j) l (𝓝 (EuclideanSpace.single 0 1, 0)) := by
  have hh : Tendsto (fun j => (a j)⁻¹ • (U j).2) l (𝓝 0) := by
    apply tendsto_subtype_rng.mpr
    change Tendsto (fun j => (a j)⁻¹ • (U j).2.val) l (𝓝 0)
    have h := hw.sub_const 1
    rw [sub_self] at h
    refine h.congr' ?_
    filter_upwards [ha.eventually (eventually_gt_atTop 0)] with j hj
    rw [← he, h₀, smul_add, inv_smul_smul₀ hj.ne', add_sub_cancel_right]
  exact (first_limit (x := fun j => (U j).1) ha h₀ hd).prodMk_nhds hh

end
end RegularSupport
end KneserPoulsen
