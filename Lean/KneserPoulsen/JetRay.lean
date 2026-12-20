module

public import KneserPoulsen.SmoothDensity
public import KneserPoulsen.RaySubstitution

/-!
# General rays in the space of height data

The compactification extends smoothly through infinity whenever the
direction has nonzero first-order data. No admissibility or sign
condition on the starting jet is needed.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology ContDiff Matrix.Norms.L2Operator

namespace KneserPoulsen

open Garding Matrix

variable {n : ℕ} {γ ε d t : ℝ}

namespace Ray

open MeasureTheory

def compactJet (B : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) (u v : HeightJet n) (t : ℝ) : ℝ :=
  (1-t)^(n-1) * scaledDensity B γ (1-t) ((1-t) • u + t • v)

theorem compactJet_pos (u v : HeightJet n) (hv : v.1 ≠ 0) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < (1-t)^2 + ‖((1-t) • u + t • v).1‖^2 := by
  rcases ht.2.eq_or_lt with rfl | hl
  · simpa using pow_pos (norm_pos_iff.mpr hv) 2
  · exact add_pos_of_pos_of_nonneg (pow_pos (sub_pos.mpr hl) 2) (sq_nonneg _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    {B : E → Matrix (Fin n) (Fin n) ℝ} {u v : E → HeightJet n} {w a : E → ℝ}

theorem smooth_compactJet (hB : ContDiffAt ℝ ∞ B x) (hw : ContDiffAt ℝ ∞ w x)
    (hu : ContDiffAt ℝ ∞ u x) (hv : ContDiffAt ℝ ∞ v x)
    (ha : ContDiffAt ℝ ∞ a x) (hn : (v x).1 ≠ 0) (ht : a x ∈ Icc (0 : ℝ) 1) :
    ContDiffAt ℝ ∞ (fun y => compactJet (B y) (w y) (u y) (v y) (a y)) x := by
  have h := (contDiffAt_const (c := (1 : ℝ))).sub ha
  exact (h.pow (n-1)).mul (smooth_scaledDensity hB hw h
    ((h.smul hu).add (ha.smul hv)) (compactJet_pos _ _ hn ht))

section
variable (D : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) (U V : HeightJet n)

theorem compactJet_continuous (hv : V.1 ≠ 0) :
    ContinuousOn (compactJet D γ U V) (Icc 0 1) := by
  intro t ht
  exact (smooth_compactJet (contDiffAt_const (c := D)) (contDiffAt_const (c := γ))
    (contDiffAt_const (c := U)) (contDiffAt_const (c := V)) contDiffAt_id hv ht).continuousAt.continuousWithinAt

theorem compactJet_eq (hn : 0 < n) (ht : 0 < t) :
    1 / (1+t)^2 * compactJet D γ U V (fraction t) = jetDensity D γ (U + t • V) := by
  have he : 1 - fraction t = (1+t)⁻¹ := by unfold fraction; field_simp; ring
  have hf : (1+t)⁻¹ • U + fraction t • V = (1+t)⁻¹ • (U + t • V) := by
    rw [smul_add, smul_smul, fraction, div_eq_inv_mul]
  rw [compactJet, he, hf, scaledDensity_smul _ _ _ (by positivity),
    one_div, ← inv_pow, ← mul_assoc, ← pow_add, show 2+(n-1) = n+1 by omega]
  exact mul_div_cancel₀ _ (by positivity)

theorem jet_integral (hn : 0 < n) (hv : V.1 ≠ 0) :
    IntegrableOn (fun t : ℝ => jetDensity D γ (U + t • V)) (Ioi 0) volume ∧
      (∫ t in Ioi (0 : ℝ), jetDensity D γ (U + t • V)) =
        ∫ t in (0 : ℝ)..1, compactJet D γ U V t := by
  have hi : IntervalIntegrable (compactJet D γ U V) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact compactJet_continuous D γ U V hv
  exact substitute hi (fun _ ht => compactJet_eq D γ U V hn ht)

end

theorem smooth_jet_integral {s : Set E} (hn : 0 < n) (hs : IsOpen s)
    (hB : ContDiffOn ℝ ∞ B s) (hw : ContDiffOn ℝ ∞ w s)
    (hu : ContDiffOn ℝ ∞ u s) (hv : ContDiffOn ℝ ∞ v s) (hne : ∀ x ∈ s, (v x).1 ≠ 0) :
    ContDiffOn ℝ ∞ (fun x => ∫ t in Ioi (0 : ℝ), jetDensity (B x) (w x) (u x + t • v x)) s := by
  let F := fun x t => compactJet (B x) (w x) (u x) (v x) t
  have hc : ContDiffOn ℝ ∞ (Function.uncurry F) (s ×ˢ uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    rintro ⟨y,t⟩ ⟨hy,ht⟩
    have hf : ContDiffAt ℝ ∞ (@Prod.fst E ℝ) (y,t) := contDiffAt_fst
    exact (smooth_compactJet ((hB.contDiffAt (hs.mem_nhds hy)).comp _ hf)
      ((hw.contDiffAt (hs.mem_nhds hy)).comp _ hf)
      ((hu.contDiffAt (hs.mem_nhds hy)).comp _ hf)
      ((hv.contDiffAt (hs.mem_nhds hy)).comp _ hf)
      contDiffAt_snd (hne _ hy) ht).contDiffWithinAt
  apply (hc.parametric_intervalIntegral (μ := volume) hs).congr
  intro y hy
  exact (jet_integral _ _ _ _ hn (hne y hy)).2

end Ray
end KneserPoulsen
