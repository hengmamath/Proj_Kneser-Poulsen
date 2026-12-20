module

public import KneserPoulsen.DensitySamples

/-!
A smooth finite-dimensional expression along a rescaling and a fixed variation.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology ContDiff Matrix.Norms.L2Operator

namespace KneserPoulsen

open Garding Matrix

variable {n : ℕ} {γ ε d t : ℝ}

open scoped RealInnerProductSpace

variable {B : Matrix (Fin n) (Fin n) ℝ} {u v w : HeightJet n} {L α β ρ : ℝ}


namespace DensitySamples

abbrev Data (n : ℕ) := Samples n × FirstJet n × FirstJet n

def data (B : Matrix (Fin n) (Fin n) ℝ) (γ q : ℝ) (u w : HeightJet n) : Data n :=
  ((γ / q) • samples (jetMatrix B u) (jetMatrix B w), u.1, w.1)

def profile (a : ℝ) (x : Data n) (t : ℝ) :=
  let c := 1+t*a
  let d := jetLength (x.2.1 + t • (a • x.2.1 + x.2.2))
  c^n / d^(2*n+1) * interpolate x.1 (t/c) (d/c)

theorem density_eq (B : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) {q : ℝ} (hq : 0 < q)
    (u w : HeightJet n) (a t : ℝ) (ht : 1+t*a ≠ 0) :
    jetDensity B γ (u + t • (a • u + w)) = q * profile a (data B γ q u w) t := by
  have he := scaled_value (jetMatrix B u) (jetMatrix B w) t
    (jetLength (u + t • (a • u + w)).1) (1+t*a) ht
  have hm : jetMatrix B (u + t • (a • u + w)) =
      (1+t*a) • jetMatrix B u + t • jetMatrix B w := by
    simp only [map_add, map_smul, smul_add, smul_smul, add_smul, one_smul, add_assoc]
  rw [jetDensity, jetPair, hm, ← he]
  simp only [profile, data, interpolate_smul, Prod.fst_add, Prod.smul_fst]
  field_simp

theorem smooth_eval {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : X} {g : X → ℝ} (hg : ContDiffAt ℝ ∞ g x) (p : ℝ[X]) :
    ContDiffAt ℝ ∞ (fun y => p.eval (g y)) x := by
  simp_rw [eval_eq_sum_range]
  exact ContDiffAt.sum fun _ _ => contDiffAt_const.mul (hg.pow _)

theorem smooth_interpolate {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : X} {c : X → Samples n} {s d : X → ℝ}
    (hc : ContDiffAt ℝ ∞ c x) (hs : ContDiffAt ℝ ∞ s x) (hd : ContDiffAt ℝ ∞ d x) :
    ContDiffAt ℝ ∞ (fun y => interpolate (c y) (s y) (d y)) x := by
  refine ContDiffAt.sum fun i _ => ContDiffAt.mul ?_ (smooth_eval hs _)
  refine ContDiffAt.sum fun j _ => ContDiffAt.mul ?_ (smooth_eval hd _)
  exact (contDiff_apply ℝ (fun _ : Fin (n+1) => ℝ) j).comp_contDiffAt _
    ((contDiff_apply ℝ (fun _ : Fin (n+1) => Fin (n+1) → ℝ) i).comp_contDiffAt _ hc)

theorem smooth_distance {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : X} {f g : X → FirstJet n} {t : X → ℝ} (a : ℝ)
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (ht : ContDiffAt ℝ ∞ t x) :
    ContDiffAt ℝ ∞ (fun y => jetLength (f y + t y • (a • f y + g y))) x :=
  by
    have hh : ContDiffAt ℝ ∞ (fun y => f y + t y • (a • f y + g y)) x :=
      hf.add (ht.smul (((show ContDiffAt ℝ ∞ (fun _ : X => a) x from contDiffAt_const).smul hf).add hg))
    unfold jetLength
    apply ContDiffAt.sqrt
    · exact contDiffAt_const.add (hh.norm_sq ℝ)
    · positivity

theorem smooth_profile (a : ℝ) (x : Data n) (t : ℝ) (ht : 1+t*a ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : Data n × ℝ => profile a p.1 p.2) (x,t) := by
  have hc : ContDiffAt ℝ ∞ (fun p : Data n × ℝ => 1+p.2*a) (x,t) :=
    contDiffAt_const.add (contDiffAt_snd.mul contDiffAt_const)
  have hd : ContDiffAt ℝ ∞ (fun p : Data n × ℝ =>
      jetLength (p.1.2.1 + p.2 • (a • p.1.2.1 + p.1.2.2))) (x,t) :=
    smooth_distance a contDiffAt_fst.snd.fst contDiffAt_fst.snd.snd contDiffAt_snd
  refine ((hc.pow _).div (hd.pow _) (pow_ne_zero _ (jetLength_pos _).ne')).mul ?_
  exact smooth_interpolate contDiffAt_fst.fst (contDiffAt_snd.div hc ht) (hd.div hc ht)

end DensitySamples
end KneserPoulsen
