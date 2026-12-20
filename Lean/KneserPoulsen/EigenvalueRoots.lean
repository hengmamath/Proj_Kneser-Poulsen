module

public import KneserPoulsen.Polarization
import Mathlib.Tactic.Linarith

/-!
# Lemma 2.1. Real roots for arbitrary eigenvalues

All eigenvalues are shifted by the same real variable. The form is monic
in that variable. Real coefficients and upper half-plane stability give
a factorization into real linear factors, with multiplicities.
-/

@[expose] public section
noncomputable section
open Polynomial Complex
open scoped Polynomial

namespace KneserPoulsen

namespace Polar

def translated (a : ℕ → ℝ) (s : Multiset ℝ) : ℝ[X] :=
  form (fun j => C (a j)) (s.map (fun x => X + C x))

theorem translated_cons (a : ℕ → ℝ) (x : ℝ) (s : Multiset ℝ) :
    translated a (x ::ₘ s) = (X + C x) * translated a s + translated (shift a) s := by
  unfold translated
  rw [Multiset.map_cons, form_affine]
  rfl

theorem translated_degree_le (a : ℕ → ℝ) (s : Multiset ℝ) :
    (translated a s).natDegree ≤ s.card := by
  induction s using Multiset.induction_on generalizing a with
  | empty => simp [translated]
  | cons x s ih =>
    rw [translated_cons, Multiset.card_cons]
    refine natDegree_add_le_of_degree_le (natDegree_mul_le.trans ?_)
      ((ih _).trans (Nat.le_succ _))
    rw [natDegree_X_add_C, Nat.add_comm 1]
    exact Nat.succ_le_succ (ih a)

theorem translated_monic {a : ℕ → ℝ} (ha : a 0 = 1) (s : Multiset ℝ) :
    (translated a s).Monic ∧ (translated a s).natDegree = s.card := by
  induction s using Multiset.induction_on with
  | empty => simp [translated, ha]
  | cons x s ih =>
    have hd := (monic_X_add_C x).natDegree_mul ih.1
    rw [natDegree_X_add_C, ih.2, Nat.add_comm] at hd
    have hlt : (translated (shift a) s).natDegree < ((X + C x) * translated a s).natDegree :=
      (translated_degree_le _ _).trans_lt (hd.symm ▸ Nat.lt_succ_self s.card)
    rw [translated_cons, Multiset.card_cons]
    exact ⟨((monic_X_add_C x).mul ih.1).add_of_left (degree_lt_degree hlt),
      (natDegree_add_eq_left_of_natDegree_lt hlt).trans hd⟩

theorem translated_eval₂ {R : Type} [CommRing R] (a : ℕ → ℝ) (s : Multiset ℝ)
    (f : ℝ →+* R) (z : R) :
    (translated a s).eval₂ f z = form (fun j => f (a j)) (s.map (fun x => z + f x)) := by
  induction s using Multiset.induction_on generalizing a with
  | empty => simp [translated]
  | cons x s ih =>
    rw [translated_cons, eval₂_add, eval₂_mul, eval₂_add, eval₂_X, eval₂_C, ih, ih,
      Multiset.map_cons, form_affine]
    rfl

theorem real_splits_of_upper {p : ℝ[X]}
    (h : ∀ z : ℂ, 0 < z.im → (p.map Complex.ofRealHom).eval z ≠ 0) : p.Splits := by
  refine Splits.of_splits_map Complex.ofRealHom (IsAlgClosed.splits _) fun z hz => ?_
  have he : (p.map Complex.ofRealHom).eval z = 0 := isRoot_of_mem_roots hz
  have hm : (starRingEnd ℂ).comp Complex.ofRealHom = Complex.ofRealHom := by
    ext r
    exact Complex.conj_ofReal r
  have hc : (p.map Complex.ofRealHom).eval ((starRingEnd ℂ) z) = 0 := by
    have hc' := eval₂_at_apply (p := p.map Complex.ofRealHom) (starRingEnd ℂ) z
    rw [eval₂_eq_eval_map, map_map, hm, he, map_zero] at hc'
    exact hc'
  have him : z.im = 0 := by
    have hp := le_of_not_gt (fun ht => h z ht he)
    have hn := le_of_not_gt (fun ht => h _ ht hc)
    rw [conj_im] at hn
    linarith
  exact ⟨z.re, Complex.ext (Complex.ofReal_re _) ((Complex.ofReal_im _).trans him.symm)⟩

end Polar

def eigenvalueShift (n : ℕ) (s : Multiset ℝ) (d : ℝ) : ℝ[X] :=
  Polar.translated (legendreWeight n d) s

theorem eigenvalueShift_eval (n : ℕ) (s : Multiset ℝ) (d t : ℝ) :
    (eigenvalueShift n s d).eval t = eigenPolynomial n (s.map (fun x => t + x)) d := by
  simpa [eigenvalueShift, eigenPolynomial] using
    Polar.translated_eval₂ (legendreWeight n d) s (RingHom.id ℝ) t

theorem eigenvalueShift_splits {n : ℕ} {s : Multiset ℝ} (hm : s.card ≤ n) (d : ℝ) :
    (eigenvalueShift n s d).Splits := by
  apply Polar.real_splits_of_upper
  intro z hz
  rw [eigenvalueShift, eval_map, Polar.translated_eval₂]
  apply Polar.stable_legendre d (by simpa)
  intro w hw
  obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp hw
  simpa using hz

theorem eigenvalueShift_roots {n : ℕ} {s : Multiset ℝ} (hm : s.card ≤ n) (d : ℝ) :
    (eigenvalueShift n s d).Monic ∧ (eigenvalueShift n s d).natDegree = s.card ∧
      (eigenvalueShift n s d).roots.card = s.card := by
  obtain ⟨h, hd⟩ := Polar.translated_monic (legendreWeight_zero n d) s
  exact ⟨h, hd, (splits_iff_card_roots.mp (eigenvalueShift_splits hm d)).trans hd⟩

end KneserPoulsen
