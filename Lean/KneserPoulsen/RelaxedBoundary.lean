module

public import KneserPoulsen.RelaxedCost

/-!
The boundary projection input follows by raising the obstacle and mixing the lower height with the geometric time height.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace MeasureTheory
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

open Hyperbolic Radial Flat

namespace StrictSupport

variable {u : Space (n+1) → ℝ} {p θ : Space (n+1)}

variable (hu : StrictSupport u) (hp : ‖p‖ < 1) (hg : Separated u p) (hn : 2 ≤ n)
  {s : C(Sphere n, ℝ)}



variable {ε b d : ℝ}

def projectionLaw (ε b : ℝ) : Prop :=
  let := hu.volume_finite
  (hu.model hp hg hn).ProjectionLaw (dVg u) ε b

def recoveryLaw (ε b : ℝ) : Prop :=
  let := hu.volume_finite
  (hu.model hp hg hn).RecoveryLaw (dVg u) ε b

theorem boundary_of_projection (hε : 0 ≤ ε)
    (he : ε < (hu.model hp hg hn).minDensity (hu.model hp hg hn).z)
    (hproj : hu.projectionLaw hp hg hn ε b)
    (hd₀ : 0 ≤ d) (hdb : d < b) (hs : s ∈ (hu.model hp hg hn).relaxedClass ε d) :
    let := hu.volume_finite
    let M := hu.model hp hg hn
    BoundaryInput (M.closedClass ε)
      (correctedCost (M.B (dVg u)) (heightIntegral (dVg u)) ε) M.z s := by
  let := hu.volume_finite
  let M := hu.model hp hg hn
  have hl := hu.model_linear hp hg hn
  have hv := hu.lineVariation hp hg hn
  have hb := hu.model_firstBound hp hg hn
  have hd : Dense M.smooth := hu.dense_heights
  have hf := hu.regular_frames hp hg hn
  have h₁ : (1 : C(Sphere n, ℝ)) ∈ M.smooth := hu.one_mem
  constructor
  · have h := M.derivative_relaxed (dVg u) hf hl hv hd hε hs h₁
    simpa only [zero_smul,add_zero] using! (h.continuousAt.continuousWithinAt (s := Ioi 0)).tendsto
  have h := M.stable_add hf hl hb hε hdb ‖s‖ h₁
  filter_upwards [mem_nhdsWithin_of_mem_nhds h] with δ hδ k hk r hr hkv
  obtain ⟨η,hη,hk'⟩ := hu.mixed_margin hp hg hn hε he hk hr
  have hproj' := hproj 0 b le_rfl (hd₀.trans hdb.le) le_rfl η hη _
    (by rw [zero_sub]; exact hk') _ (hδ s hs le_rfl) hkv
  rwa [M.relaxedClass_zero] at hproj'

theorem boundary_eventually (hb₀ : 0 < b)
    (hproj : ∀ k, hu.projectionLaw hp hg hn ((hu.model hp hg hn).level k) b)
    (hs : s ∈ closure (hu.model hp hg hn).admissible) :
    let M := hu.model hp hg hn
    ∀ᶠ k in atTop, ∀ t ∈ Icc (0:ℝ) 1,
      BoundaryInput (M.closedClass (M.level k)) (hu.levelCost hp hg hn k) M.z (s+t • M.z) := by
  let M := hu.model hp hg hn
  have hl := hu.model_linear hp hg hn
  have hf := hu.regular_frames hp hg hn
  have hb := hu.model_firstBound hp hg hn
  filter_upwards [M.stable_floor hf hl hb (half_pos hb₀) (‖s‖+‖M.z‖)] with k hk t ht
  refine hu.boundary_of_projection hp hg hn (M.level_pos k).le (M.level_lt k) (hproj k)
    (half_pos hb₀).le (half_lt_self hb₀) (hk _ (M.shift_closure hs ht.1) ?_)
  refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
  exact mul_le_of_le_one_left (norm_nonneg _) ht.2

open Observer

theorem trial_projection (hb₀ : 0 < b) (hproj : hu.projectionLaw hp hg hn 0 b)
    (hs : s ∈ closure (hu.model hp hg hn).admissible) (i : ℕ)
    {k : C(Sphere n, ℝ)} (hk : k ∈ (hu.model hp hg hn).closedClass ((hu.model hp hg hn).level i))
    (L : Parameters n →L[ℝ] C(Sphere n, ℝ)) (hL : ∀ x, L x ∈ (hu.model hp hg hn).smooth) :
    let M := hu.model hp hg hn
    ∀ᶠ x in 𝓝 0, ∀ r ∈ Ioo (0:ℝ) 1, (1-r) • k + r • M.z ≤ s + (scalar n x • s + L x) →
      ProjectionData (closure M.admissible) (M.B (dVg u)) ((1-r) • k + r • M.z)
        (s + (scalar n x • s + L x)) := by
  let M := hu.model hp hg hn
  have hl := hu.model_linear hp hg hn
  have hf := hu.regular_frames hp hg hn
  have hb := hu.model_firstBound hp hg hn
  let := hu.volume_finite
  have hs' : s ∈ M.relaxedClass 0 0 := by simpa
  have hk' : k ∈ M.closedClass 0 := M.closedClass_anti (M.level_pos i).le hk
  let T := (scalar n).smulRight s + L
  have hx := M.stable_family hf hl hb (le_refl 0) hb₀ hs' (T := T) (A := scalar n)
    (fun _ => rfl) hL
  filter_upwards [hx] with x hx r hr hkv
  obtain ⟨η,hη,hm⟩ := hu.mixed_margin hp hg hn le_rfl (M.strictClass_floor M.z_strict).1 hk' hr
  have hh := hproj 0 b le_rfl hb₀.le le_rfl η hη _ (by rw [zero_sub]; exact hm) _ hx hkv
  have hcost : correctedCost (M.B (dVg u)) (heightIntegral (dVg u)) 0 = M.B (dVg u) := by
    funext f
    simp [correctedCost]
  rw [M.relaxedClass_zero,hcost] at hh
  exact hh

end StrictSupport
end KneserPoulsen
