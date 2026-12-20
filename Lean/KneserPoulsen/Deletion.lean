module

public import KneserPoulsen.DiagonalCone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deleting any number of eigenvalues

The change under an increment of a single coordinate is exactly the
increment times the polynomial with that coordinate deleted. Comparing
arbitrarily large increments at two shifts makes the deleted polynomial
nondecreasing. It is monic, so it cannot vanish on an open interval.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology

namespace KneserPoulsen

variable {m n : ℕ} {d x y t : ℝ} {s : Multiset ℝ}

theorem eigenPolynomial_add (n : ℕ) (s : Multiset ℝ) (d x a : ℝ) :
    eigenPolynomial n ((x + a) ::ₘ s) d =
      eigenPolynomial n (x ::ₘ s) d + a * eigenPolynomial n s d := by
  simp only [eigenPolynomial, Polar.form_affine]
  ring

theorem eigenPolynomial_diff (n : ℕ) (s : Multiset ℝ) (d x y : ℝ) :
    eigenPolynomial n (y ::ₘ s) d - eigenPolynomial n (x ::ₘ s) d =
      (y - x) * eigenPolynomial n s d := by
  simp only [eigenPolynomial, Polar.form_affine]
  ring

theorem eigenPolynomial_partial (n : ℕ) (s : Multiset ℝ) (d x : ℝ) :
    HasDerivAt (fun a : ℝ => eigenPolynomial n (a ::ₘ s) d) (eigenPolynomial n s d) x := by
  simp only [eigenPolynomial, Polar.form_affine]
  simpa using ((hasDerivAt_id' x).mul_const (Polar.form (legendreWeight n d) s)).add_const
    (Polar.form (Polar.shift (legendreWeight n d)) s)

theorem shift_add_coordinate (n : ℕ) (s : Multiset ℝ) (d x a t : ℝ) :
    (eigenvalueShift n ((x + a) ::ₘ s) d).eval t =
      (eigenvalueShift n (x ::ₘ s) d).eval t + a * (eigenvalueShift n s d).eval t := by
  simp only [eigenvalueShift_eval, Multiset.map_cons, ← add_assoc t x a, eigenPolynomial_add]

@[simp] theorem shift_eval_zero (n : ℕ) (s : Multiset ℝ) (d : ℝ) :
    (eigenvalueShift n s d).eval 0 = eigenPolynomial n s d := by
  simp [eigenvalueShift_eval]

theorem shift_eval_add (n : ℕ) (s : Multiset ℝ) (d a t : ℝ) :
    (eigenvalueShift n (s.map (fun x => a + x)) d).eval t =
      (eigenvalueShift n s d).eval (t + a) := by
  simp only [eigenvalueShift_eval, Multiset.map_map, Function.comp_def, add_assoc]

namespace OnBranch

theorem shift_mono (h : OnBranch n s d) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (eigenvalueShift n s d).eval a ≤ (eigenvalueShift n s d).eval b := by
  have he := ((h.shift ha).1.shift (sub_nonneg.mpr hab)).2
  rw [shift_eval_add, sub_add_cancel, ← eigenvalueShift_eval] at he
  exact he

theorem partial_nonneg (h : OnBranch n (x ::ₘ s) d) : 0 ≤ eigenPolynomial n s d := by
  have ha := (h.increase (le_add_of_nonneg_right (show (0 : ℝ) ≤ 1 from zero_le_one))).2
  rwa [eigenPolynomial_add, one_mul, le_add_iff_nonneg_right] at ha

theorem partial_mono (h : OnBranch n (x ::ₘ s) d) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (eigenvalueShift n s d).eval a ≤ (eigenvalueShift n s d).eval b := by
  let p := eigenvalueShift n (x ::ₘ s) d
  let q := eigenvalueShift n s d
  by_contra! hlt
  have hd : 0 < q.eval a - q.eval b := sub_pos.mpr hlt
  obtain ⟨k, hk, hk'⟩ := exists_gt (max 0 ((p.eval b - p.eval a) / (q.eval a - q.eval b)))
    |>.imp fun _ h => max_lt_iff.mp h
  have hc := (div_lt_iff₀ hd).mp hk'
  have hle := (h.increase (le_add_of_nonneg_right hk.le)).1.shift_mono ha hab
  rw [shift_add_coordinate, shift_add_coordinate] at hle
  change p.eval a + k * q.eval a ≤ p.eval b + k * q.eval b at hle
  linarith

theorem delete (h : OnBranch n (x ::ₘ s) d) : OnBranch n s d := by
  have hcard := h.1
  rw [Multiset.card_cons] at hcard
  have hm : s.card ≤ n := by omega
  refine ⟨hm, ?_⟩
  intro t ht
  obtain ⟨a, ha, hn⟩ := (Set.Ioo_infinite ht).exists_notMem_finset
    (eigenvalueShift n s d).roots.toFinset
  have hne : (eigenvalueShift n s d).eval a ≠ 0 := fun he =>
    hn (Multiset.mem_toFinset.mpr ((mem_roots (eigenvalueShift_roots hm d).1.ne_zero).mpr he))
  have hle := h.partial_mono le_rfl ha.1.le
  rw [shift_eval_zero] at hle
  exact (lt_of_le_of_ne (h.partial_nonneg.trans hle) hne.symm).trans_le
    (h.partial_mono ha.1.le ha.2.le)

theorem submultiset (h : OnBranch n s d) {u : Multiset ℝ} (hu : u ≤ s) :
    OnBranch n u d := by
  obtain ⟨v, rfl⟩ := Multiset.le_iff_exists_add.mp hu
  clear hu
  induction v using Multiset.induction_on with
  | empty => simpa using h
  | cons a v ih =>
    rw [Multiset.add_cons] at h
    exact ih h.delete

end OnBranch

end KneserPoulsen
