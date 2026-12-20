module

public import KneserPoulsen.HyperbolicPolynomial
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Constructing homogeneous forms from matrix entries

All line degree bounds allow cancellation of the leading term. This
includes the singular direction in which a minor vanishes.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology

namespace KneserPoulsen.Garding

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
variable {m : ℕ} {P : E → ℝ} {e v x y : E}

namespace Form

variable {n : ℕ} {Q : E → ℝ} {ι : Type*}

theorem linear (hc : Continuous P) (ha : ∀ x y, P (x + y) = P x + P y)
    (hs : ∀ (t : ℝ) x, P (t • x) = t * P x) : Form 1 P := by
  refine ⟨hc, fun t x => by rw [pow_one, hs], ?_⟩
  intro x v
  refine ⟨C (P x) + C (P v) * X, natDegree_add_le_of_degree_le (by simp)
    ((natDegree_C_mul_le _ _).trans (by simp)), ?_, ?_⟩
  · simp
  · intro t
    rw [eval_add, eval_C, eval_mul, eval_X, eval_C, ha, hs, mul_comm]

theorem const (a : ℝ) : Form 0 (fun _ : E => a) := by
  refine ⟨continuous_const, fun _ _ => by simp, fun _ _ => ⟨C a, ?_, ?_, ?_⟩⟩ <;> simp

theorem zero (m : ℕ) : Form m (fun _ : E => 0) := by
  refine ⟨continuous_const, fun _ _ => by simp, fun _ _ => ⟨0, ?_, ?_, ?_⟩⟩ <;> simp

theorem add (hp : Form m P) (hq : Form m Q) : Form m (fun x => P x + Q x) := by
  refine ⟨hp.continuous.add hq.continuous, ?_, ?_⟩
  · intro t x
    rw [hp.homogeneous, hq.homogeneous, mul_add]
  · intro x v
    obtain ⟨p, hd, hc, he⟩ := hp.line x v
    obtain ⟨q, hd', hc', he'⟩ := hq.line x v
    exact ⟨p + q, natDegree_add_le_of_degree_le hd hd', by rw [coeff_add, hc, hc'],
      fun t => by rw [eval_add, he, he']⟩

theorem mul (hp : Form m P) (hq : Form n Q) : Form (m + n) (fun x => P x * Q x) := by
  refine ⟨hp.continuous.mul hq.continuous, ?_, ?_⟩
  · intro t x
    rw [hp.homogeneous, hq.homogeneous, pow_add, mul_mul_mul_comm]
  · intro x v
    obtain ⟨p, hd, hc, he⟩ := hp.line x v
    obtain ⟨q, hd', hc', he'⟩ := hq.line x v
    exact ⟨p * q, natDegree_mul_le.trans (Nat.add_le_add hd hd'),
      by rw [coeff_mul_add_eq_of_natDegree_le hd hd', hc, hc'],
      fun t => by rw [eval_mul, he, he']⟩

theorem const_mul (a : ℝ) (hp : Form m P) : Form m (fun x => a * P x) := by
  simpa only [zero_add] using (const a).mul hp

theorem pow (hp : Form 1 P) (m : ℕ) : Form m (fun x => P x ^ m) := by
  induction m with
  | zero => simpa only [pow_zero] using (const (E := E) 1)
  | succ m ih => simpa only [pow_succ] using ih.mul hp

theorem sum {s : Finset ι} {f : ι → E → ℝ} (h : ∀ i ∈ s, Form m (f i)) :
    Form m (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (E := E) m)
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem prod_linear {s : Finset ι} {f : ι → E → ℝ} (h : ∀ i ∈ s, Form 1 (f i)) :
    Form s.card (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (E := E) 1)
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi, Nat.add_comm]
    simp_rw [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem det [Fintype ι] [DecidableEq ι] {T : E → Matrix ι ι ℝ}
    (h : ∀ i j, Form 1 (fun x => T x i j)) :
    Form (Fintype.card ι) (fun x => (T x).det) := by
  simp_rw [Matrix.det_apply']
  refine sum fun σ _ => const_mul _ ?_
  simpa only [Finset.card_univ] using prod_linear
    (s := Finset.univ) (fun i _ => h (σ i) i)

theorem charpoly_coeff [Fintype ι] [DecidableEq ι] {T : E → Matrix ι ι ℝ}
    (h : ∀ i j, Form 1 (fun x => T x i j)) {j : ℕ} (hj : j ≤ Fintype.card ι) :
    Form (Fintype.card ι - j) (fun x => (T x).charpoly.coeff j) := by
  have he (x : E) := Matrix.charpoly_coeff_eq_sum_minors (T x) (Fintype.card ι - j)
    (Nat.sub_le _ _)
  simp only [Nat.sub_sub_self hj] at he
  simp_rw [he]
  refine const_mul _ (sum fun s hs => ?_)
  have hcard : Fintype.card s = Fintype.card ι - j :=
    (Fintype.card_coe s).trans (Finset.mem_powersetCard.mp hs).2
  rw [← hcard]
  exact det fun i j => h i j

end Form

end KneserPoulsen.Garding
