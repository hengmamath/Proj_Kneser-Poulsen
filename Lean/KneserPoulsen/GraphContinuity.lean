module

public import KneserPoulsen.GraphPolynomial

/-!
Continuity of graph densities and weak continuity with respect to the derivative, in any basis.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology ContDiff Matrix.Norms.L2Operator

namespace KneserPoulsen

open Garding Matrix

variable {n : ℕ} {γ ε d t : ℝ}

open MeasureTheory WeakJacobian
open scoped NNReal

namespace GraphPolynomial

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {U : Matrix ι ι ℝ} {V : Matrix ι (Fin n) ℝ} {D : Matrix (Fin n) (Fin n) ℝ}


variable {X : Type*} [TopologicalSpace X]

theorem continuous_coefficient {u : X → Matrix ι ι ℝ}
    {v : X → Matrix ι (Fin n) ℝ} {D : X → Matrix (Fin n) (Fin n) ℝ}
    (hu : Continuous u) (hv : Continuous v) (hd : Continuous D) (k : ℕ) :
    Continuous (fun x => coefficient (u x) (v x) (D x) k) := by
  apply continuous_finsetSum
  intro i _
  apply continuous_const.mul
  apply Continuous.matrix_det
  apply continuous_matrix
  intro a b
  cases a with
  | inl a =>
    cases b with
    | inl b => exact hu.matrix_elem a b
    | inr b => exact hv.matrix_elem a b
  | inr a =>
    cases b with
    | inl b => exact hv.matrix_conjTranspose.matrix_elem a b
    | inr b => exact continuous_const.sub (hd.matrix_elem a b)

theorem continuous_numerator {u : X → Matrix ι ι ℝ}
    {v : X → Matrix ι (Fin n) ℝ} {D : X → Matrix (Fin n) (Fin n) ℝ} {l : X → ℝ}
    (hu : Continuous u) (hv : Continuous v) (hD : Continuous D) (hl : Continuous l) :
    Continuous (fun x => numerator (u x) (v x) (D x) (l x)) :=
  continuous_finsetSum _ fun _ _ => (continuous_const.mul (hl.pow _)).mul
    (continuous_const.mul (continuous_coefficient hu hv hD _))

theorem continuousOn_density {s : Set X} {u : X → Matrix ι ι ℝ}
    {v : X → Matrix ι (Fin n) ℝ} {D : X → Matrix (Fin n) (Fin n) ℝ} {l g e : X → ℝ}
    (hu : ContinuousOn u s) (hv : ContinuousOn v s) (hD : ContinuousOn D s)
    (hl : ContinuousOn l s) (hg : ContinuousOn g s) (he : ContinuousOn e s)
    (hp : ∀ x ∈ s, l x ≠ 0) :
    ContinuousOn (fun x => density (u x) (v x) (D x) (l x) (g x) (e x)) s := by
  rw [continuousOn_iff_continuous_domRestrict] at hu hv hD hl hg he ⊢
  exact ((hg.div (hl.pow _) (fun a => pow_ne_zero _ (hp _ a.property))).mul
    (continuous_numerator hu hv hD hl)).sub (he.mul hu.matrix_det)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (m : Measure E) [m.IsAddHaarMeasure]
  (K : ℝ≥0) (b : Module.Basis ι ℝ E)

theorem stable_coefficient (k : ℕ) :
    Stable m K (fun A => coefficient (LinearMap.toMatrix b b A.toLinearMap) V D k) :=
  stable_sum _ fun i _ => (stable_block m K b V Vᴴ (Matrix.scalar (Fin n) (i:ℝ)-D)).smul _

theorem stable_numerator :
    Stable m K (fun A => numerator (LinearMap.toMatrix b b A.toLinearMap) V D d) :=
  stable_sum _ fun k _ => ((stable_coefficient (V := V) (D := D) m K b (2*k)).smul _).smul _

theorem stable_density :
    Stable m K (fun A => density (LinearMap.toMatrix b b A.toLinearMap) V D d γ ε) := by
  have h := (stable_numerator (V := V) (D := D) (d := d) m K b).smul (γ/d^(2*n+1))
  have hh := h.add ((stable_det m K).smul (-ε))
  have he (A : E →L[ℝ] E) : (LinearMap.toMatrix b b A.toLinearMap).det = A.det :=
    LinearMap.det_toMatrix b _
  simpa only [density,he,neg_mul,sub_eq_add_neg] using hh

end GraphPolynomial
end KneserPoulsen
