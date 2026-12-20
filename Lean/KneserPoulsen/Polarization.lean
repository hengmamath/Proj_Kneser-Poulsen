module

public import KneserPoulsen.LegendreRoots
public import KneserPoulsen.UpperPlane
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lemma 2.1. Separating the variables

Each step fixes one variable in the open upper half-plane. The degree
of the remaining diagonal polynomial may drop. Its upper bound suffices.
-/

public section
open Polynomial Complex
open scoped Polynomial

namespace KneserPoulsen.Polar

theorem map_form {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (a : ℕ → R) (s : Multiset R) : f (form a s) = form (fun j => f (a j)) (s.map f) := by
  induction s using Multiset.induction_on generalizing a with
  | empty => simp
  | cons w s ih =>
    rw [Multiset.map_cons, form_affine, form_affine, map_add, map_mul, ih, ih]
    rfl

theorem map_diagonal {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (a : ℕ → R) (m : ℕ) :
    (diagonal a m).map f = diagonal (fun j => f (a j)) m := by
  induction m generalizing a with
  | zero => simp [diagonal]
  | succ m ih =>
    rw [diagonal_succ, diagonal_succ, Polynomial.map_add, Polynomial.map_mul, map_X,
      ih, ih]
    rfl

theorem diagonal_polarization (a : ℕ → ℂ) (m : ℕ) (z w : ℂ) :
    (diagonal (fixVar a w) m).eval z = (diagonal a (m + 1)).eval z +
      (w - z) / ((m + 1 : ℕ) : ℂ) * (diagonal a (m + 1)).derivative.eval z := by
  rw [diagonal_fix, derivative_diagonal, diagonal_succ]
  simp only [eval_add, eval_mul, eval_C, eval_X, eval_natCast]
  have hn : ((m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  field_simp
  ring

theorem independent_variables (a : ℕ → ℂ) (s : Multiset ℂ)
    (hs : ∀ w ∈ s, 0 < w.im)
    (h : ∀ z : ℂ, 0 < z.im → (diagonal a s.card).eval z ≠ 0) :
    form a s ≠ 0 := by
  induction s using Multiset.induction_on generalizing a with
  | empty =>
    have hI := h I (by simp)
    simpa [diagonal] using hI
  | cons w s ih =>
    rw [form_cons]
    rw [Multiset.card_cons] at h
    apply ih _ (fun u hu => hs u (Multiset.mem_cons_of_mem hu))
    intro z hz
    rw [diagonal_polarization]
    exact polarize_nonzero (Nat.succ_pos _) (degree_le _ _) h hz (hs w (Multiset.mem_cons_self _ _))

theorem stable_of_splits {a : ℕ → ℝ} {s : Multiset ℂ} (hs : ∀ z ∈ s, 0 < z.im)
    (hd : (diagonal a s.card).Splits) (hn : diagonal a s.card ≠ 0) :
    form (fun j => (a j : ℂ)) s ≠ 0 := by
  apply independent_variables _ _ hs
  intro z hz he
  have hr : ((diagonal a s.card).map Complex.ofRealHom).IsRoot z := by
    rw [map_diagonal]
    exact he
  obtain ⟨x, rfl⟩ := hd.mem_range_of_isRoot hn hr
  simp at hz

theorem stable_legendre {n : ℕ} (d : ℝ) {s : Multiset ℂ}
    (hm : s.card ≤ n) (hs : ∀ z ∈ s, 0 < z.im) :
    form (fun j => (legendreWeight n d j : ℂ)) s ≠ 0 :=
  stable_of_splits hs (equalEigenvalues_splits hm d) (monic_equalEigenvalues _ _ _).ne_zero

end KneserPoulsen.Polar
