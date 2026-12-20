module

public import KneserPoulsen.DensityCorrection
public import KneserPoulsen.ShiftMass
public import KneserPoulsen.HeightBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# §8.4. A uniform lower bound at the boundary

The data below distinguish the variational statements of §8.1–3 from
the ensuing argument by contradiction. The time direction and the n+2
spatial and scaling directions are common to all positive lower bounds.
-/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology

namespace KneserPoulsen

/-- The analytic input for the boundary threshold. The real sequence ε is
a sequence of positive density bounds, independent of the shrinkage in §10.
The functions mass, c, D represent the two integrals with weight z in
Lemma 8.2 and the constants c_t, C_t. -/
structure ThresholdData (n : ℕ) where
  A : Set C(Sphere n, ℝ)
  B : C(Sphere n, ℝ) → ℝ
  J : C(Sphere n, ℝ) →L[ℝ] ℝ
  z : C(Sphere n, ℝ)
  positive : ∀ θ, 0 < z θ
  ε : ℕ → ℝ
  density_pos : ∀ k, 0 < ε k
  density_zero : Tendsto ε atTop (𝓝 0)
  C : ℕ → Set C(Sphere n, ℝ)
  compact_ball : ∀ k, ∀ r : ℝ, 0 < r → IsCompact (C k ∩ Metric.closedBall 0 r)
  z_mem : ∀ k, z ∈ C k
  subset : ∀ k, C k ⊆ A
  continuous : ContinuousOn B A
  single_cap : ∀ s ∈ A, ∀ θ, capFraction n (s θ) ≤ B s
  upper_bound : UpperBoundControlsNorm A
  maximum_test : MaximumTest C ε
  mass : C(Sphere n, ℝ) → ℝ
  shifts : ShiftMass A B mass z
  c : ℝ → ℝ
  D : ℝ → ℝ
  c_pos : ∀ t, 0 < t → 0 < c t
  e₀ : EuclideanSpace ℝ (Fin (n + 3))
  e : Fin (n + 2) → EuclideanSpace ℝ (Fin (n + 3))

namespace ThresholdData

variable {n : ℕ} (P : ThresholdData n)

theorem norm_bound :
    ∃ K : ℝ, ∀ k, ∀ s ∈ P.C k, ‖s‖ ≤ K * P.ε k ^ ((-1 : ℝ) / ((n : ℝ) + 1)) :=
  norm_bound_of_maximum_test P.density_pos P.maximum_test P.subset P.upper_bound

theorem compact (k : ℕ) : IsCompact (P.C k) := by
  obtain ⟨_, h⟩ := P.norm_bound
  exact compact_of_bounded_heights (P.compact_ball k) (h k)

def Bε (k : ℕ) : C(Sphere n, ℝ) → ℝ := correctedCost P.B P.J (P.ε k)

/-- Conditions at a positive-density boundary minimizer. In the manuscript
stationarity, the unshifted mass, and the trace formula follow from the
full critical measure identity. No exclusion of a plane is assumed. -/
def Critical (k : ℕ) (s : C(Sphere n, ℝ)) : Prop :=
  P.mass s = P.ε k * P.J P.z ∧
  ∃ G : EuclideanSpace ℝ (Fin (n + 3)) → C(Sphere n, ℝ),
    Continuous G ∧ G 0 = s ∧ (∀ r : ℝ, G (r • P.e₀) = s + r • P.z) ∧
    (∀ᶠ x in 𝓝 0, G x ∈ frontier (obstacles (P.C k)) →
      ProjectedBelow (P.C k) (P.Bε k) (G x) (P.Bε k (G x))) ∧
    let F := fun x => -P.Bε k (G x)
    let M := fderiv ℝ (fderiv ℝ F) 0
    ContDiffAt ℝ 2 F 0 ∧ fderiv ℝ F 0 = 0 ∧
    -M P.e₀ P.e₀ + (∑ i, M (P.e i) (P.e i)) = -((n : ℝ) + 1) * (P.ε k * P.J s) ∧
    ∀ t : ℝ, 0 < t →
      RowBound M P.e₀ P.e (P.c t * P.mass (s + t • P.z) - P.D t * P.mass s)

theorem exists_minimum (k : ℕ) :
    ∃ s ∈ boundaryHeights (P.C k), IsMinOn (P.Bε k) (boundaryHeights (P.C k)) s := by
  have hne : (P.C k).Nonempty := ⟨P.z, P.z_mem k⟩
  have hθ : Nonempty (Sphere n) := (NormedSpace.sphere_nonempty.mpr zero_le_one).coe_sort
  exact exists_boundary_minimum (P.compact k) hne (Classical.choice hθ)
    ((P.continuous.mono (P.subset k)).add
      (continuous_const.mul P.J.continuous).continuousOn)

/-- The trace inequality gives a direct upper bound for the mixed
lower estimate, with no bound on any individual Hessian entry. -/
theorem mixed_le_correction {k : ℕ} {s : C(Sphere n, ℝ)}
    (hs : s ∈ boundaryHeights (P.C k)) (hm : IsMinOn (P.Bε k) (boundaryHeights (P.C k)) s)
    (hcrit : P.Critical k s) {t : ℝ} (ht : 0 < t) :
    P.c t * P.mass (s + t • P.z) ≤ ((n : ℝ) + 1) * |P.ε k * P.J s| +
      P.D t * (P.ε k * P.J P.z) := by
  obtain ⟨hmass, G, hG, h₀, he, hproj, hF, hzero, htrace, hrow⟩ := hcrit
  rw [← hmass]
  by_cases hp : 0 < P.c t * P.mass (s + t • P.z) - P.D t * P.mass s
  · have h := signedTrace_at_minimizer (P.compact k) hm hs P.positive hG h₀ he hproj
      (fun _ => rfl) hF hzero hp (hrow t ht)
    rw [htrace] at h
    linarith [mul_le_mul_of_nonneg_left (le_abs_self (P.ε k * P.J s))
      (by positivity : 0 ≤ (n : ℝ) + 1)]
  have hnn : 0 ≤ ((n : ℝ) + 1) * |P.ε k * P.J s| := by positivity
  linarith

/-- The threshold as an eventual lower bound for every boundary height.
This avoids extracting a sequence of minimizers with convergent costs. -/
theorem threshold (hn : 0 < n)
    (hcrit : ∀ k, ∀ s ∈ boundaryHeights (P.C k),
      IsMinOn (P.Bε k) (boundaryHeights (P.C k)) s → P.Critical k s)
    (b : ℝ) (hb : b < 1) :
    ∀ᶠ k in atTop, ∀ s ∈ boundaryHeights (P.C k), b ≤ P.Bε k s := by
  obtain ⟨b', hbb', hb'⟩ := exists_between hb
  obtain ⟨M, hM⟩ := depth_bound_of_cap hn hb'
  obtain ⟨t, m, ht, hm, hshallow⟩ := P.shifts.shallow hn P.positive
    (P.subset 0 (P.z_mem 0)) P.single_cap M
  have hc := P.c_pos t ht
  have hp := mul_pos hc hm
  have hd : 0 < (n : ℝ) + 1 := by positivity
  obtain ⟨K, hK⟩ := P.norm_bound
  have hsmall := uniform_small_correction hn P.J P.density_pos P.density_zero hK
    (lt_min (sub_pos.mpr hbb') (div_pos (half_pos hp) hd))
  have hlim := (P.density_zero.mul_const (P.J P.z)).const_mul (P.D t)
  rw [zero_mul, mul_zero] at hlim
  filter_upwards [hsmall, hlim.eventually (gt_mem_nhds (half_pos hp))] with k hk hkt
  obtain ⟨s, hs, hmin⟩ := P.exists_minimum k
  have hbs : b ≤ P.Bε k s := by
    by_contra! hlow
    have hsc := P.subset k hs.1
    obtain ⟨h₁, h₂⟩ := lt_min_iff.mp (hk s hs.1)
    have hcost : P.B s ≤ b' := by
      change P.B s + P.ε k * P.J s < b at hlow
      linarith [(abs_lt.mp h₁).1]
    have hdepth (θ) : M ≤ s θ := hM _ ((P.single_cap s hsc θ).trans hcost)
    have hnot : ∃ θ, s θ ≤ P.z θ := by
      by_contra! h
      exact (boundaryHeights_iff.mp hs).2 ⟨P.z, P.z_mem k, h⟩
    have hleft := mul_le_mul_of_nonneg_left (hshallow s hsc hdepth hnot) hc.le
    have hright := P.mixed_le_correction hs hmin (hcrit k s hs hmin) ht
    have hcorr := (lt_div_iff₀ hd).mp h₂
    linarith
  exact fun _ hx => hbs.trans (hmin hx)

end ThresholdData
end KneserPoulsen
