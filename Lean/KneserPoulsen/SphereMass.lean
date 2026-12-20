module

public import KneserPoulsen.SingleCap

/-!
§7.2. Heights of unbounded negative depth and uniform mass after a fixed translation.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped ENNReal

namespace SmoothShifts

variable (P : SmoothShifts n)

def minRatio (s : C(Sphere n, ℝ)) : ℝ := sInf (range (fun x => s x / P.z x))

theorem minRatio_spec (s : C(Sphere n, ℝ)) :
    (∃ x, P.minRatio s = s x / P.z x) ∧ ∀ y, P.minRatio s ≤ s y / P.z y := by
  have : Nonempty (Sphere n) := (NormedSpace.sphere_nonempty.mpr zero_le_one).coe_sort
  obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (s.continuous.div P.z.continuous (fun y => (P.positive y).ne')).continuousOn
  have h : IsLeast (range (fun y => s y / P.z y)) (s x / P.z x) :=
    ⟨mem_range_self _, by rintro _ ⟨y,rfl⟩; exact hx (mem_univ _)⟩
  exact ⟨⟨x, h.csInf_eq⟩, fun y => h.csInf_eq.trans_le (hx (mem_univ y))⟩

theorem deep {s : ℕ → C(Sphere n, ℝ)} {B : C(Sphere n, ℝ) → ℝ}
    (hc : ∀ i x, capFraction n (s i x) ≤ B (s i))
    (ht : Tendsto (fun i => P.minRatio (s i)) atTop atBot) :
    1 ≤ liminf (fun i => ENNReal.ofReal (B (s i))) atTop := by
  obtain ⟨b,hb,he⟩ := P.z_floor
  choose x hx using fun i => (P.minRatio_spec (s i)).1
  have h : Tendsto (fun i => s i (x i)) atTop atBot := by
    apply tendsto_atBot.2
    intro a
    filter_upwards [ht.eventually (eventually_le_atBot (min 0 (a / b)))] with i hi
    have ha := (le_div_iff₀ hb).mp (hi.trans (min_le_right _ _))
    have hg := mul_le_mul_of_nonpos_left (he (x i)) (hi.trans (min_le_left _ _))
    rw [hx, div_mul_cancel₀ _ (P.positive _).ne'] at hg
    rw [hx] at ha
    exact hg.trans ha
  have hn := P.dimension
  have he' := (ENNReal.tendsto_ofReal ((tendsto_capFraction_atBot (n := n) (by omega)).comp h)).liminf_eq
  rw [ENNReal.ofReal_one] at he'
  exact he'.symm.trans_le (liminf_le_liminf (Eventually.of_forall fun i =>
    ENNReal.ofReal_le_ofReal (hc i (x i))))

theorem shallow {B mass : C(Sphere n, ℝ) → ℝ}
    (h : ShiftMass (closure P.admissible) B mass P.z)
    (hcap : ∀ s ∈ closure P.admissible, ∀ θ, capFraction n (s θ) ≤ B s) (K : ℝ) :
    ∃ t c : ℝ, 0 < t ∧ 0 < c ∧ ∀ s ∈ closure P.admissible, |P.minRatio s| ≤ K →
      c ≤ mass (s + t • P.z) := by
  let C := capFraction n (|K| * ‖P.z‖)
  have hn : 0 < n := by have := P.dimension; omega
  have hc : 0 < C := capFraction_pos hn _
  obtain ⟨u, hu, hub⟩ := h.small_tail _ (half_pos hc)
  let t := 1 + u + |K|
  have ht : 0 < t := by unfold t; positivity
  have hL := h.nonneg
  have hp : 0 < t * (1 + t * h.L) ^ (2 * n + 1) := by positivity
  refine ⟨t, (C / 2) / (t * (1 + t * h.L) ^ (2 * n + 1)), ht, div_pos (half_pos hc) hp, ?_⟩
  intro s hs hK
  obtain ⟨⟨y,hy⟩,hm⟩ := P.minRatio_spec s
  obtain ⟨h₁,h₂⟩ := abs_le.mp (hK.trans (le_abs_self K))
  have hle : B (s + t • P.z) ≤ B (P.z + u • P.z) := by
    refine h.order _ (P.shift_closure (subset_closure P.z_mem) hu.le)
      _ (P.shift_closure hs ht.le) fun x => ?_
    change P.z x + u * P.z x ≤ s x + (1 + u + |K|) * P.z x
    linarith [(le_div_iff₀ (P.positive x)).mp (h₁.trans (hm x))]
  have h₃ : C ≤ B s := by
    have hh := (div_le_iff₀ (P.positive y)).mp (hy.symm.trans_le h₂)
    have hz := (Real.le_norm_self _).trans (P.z.norm_coe_le_norm y)
    exact (capFraction_antitone hn (hh.trans
      (mul_le_mul_of_nonneg_left hz (abs_nonneg _)))).trans (hcap s hs y)
  rw [div_le_iff₀ hp, mul_comm (mass _)]
  exact (show C / 2 ≤ B s - B (s + t • P.z) by linarith).trans (h.drop_bound hs ht)

end SmoothShifts

open Flat StrictSupport

theorem lemma_7_2 {u : Space (n+1) → ℝ} {p : Space (n+1)}
    (hu : StrictSupport u) (hp : ‖p‖ < 1) (hg : Separated u p) (hn : 2 ≤ n) :
    let P := hu.model hp hg hn
    (∀ s : ℕ → C(Sphere n, ℝ), (∀ i, s i ∈ closure P.admissible) →
      Tendsto (fun i => P.minRatio (s i)) atTop atBot →
      1 ≤ liminf (fun i => ENNReal.ofReal (P.B (dVg u) (s i))) atTop) ∧
    ∀ K : ℝ, ∃ t c : ℝ, 0 < t ∧ 0 < c ∧
      ∀ s ∈ closure P.admissible, |P.minRatio s| ≤ K → c ≤ P.mass (dVg u) (s + t • P.z) := by
  let P := hu.model hp hg hn
  exact ⟨fun _ hs => P.deep (fun i => lemma_7_1 hu hp hg hn (hs i)),
    P.shallow (hu.model_shifts hp hg hn) (fun _ => lemma_7_1 hu hp hg hn)⟩

end KneserPoulsen
