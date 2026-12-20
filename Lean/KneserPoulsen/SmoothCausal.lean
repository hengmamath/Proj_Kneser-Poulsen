module

public import KneserPoulsen.CausalBounds

/-!
§8.1. Uniform mixed lower bound on smooth admissible heights.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace MeasureTheory Matrix
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

open Hyperbolic Radial Flat

namespace StrictSupport

variable {u : Space (n+1) → ℝ} {p θ : Space (n+1)}

open scoped Matrix.Norms.L2Operator
open Garding
variable (hu : StrictSupport u) (hp : ‖p‖ < 1) (hg : Separated u p) (hn : 2 ≤ n)
  {s : C(Sphere n, ℝ)}


theorem causal_pointwise {t : ℝ} (ht : 0 < t) :
    let M := hu.model hp hg hn
    ∃ c D : ℝ, 0 < c ∧ ∀ f ∈ M.admissible, ∀ (y : Space (n+1)) (a : ℝ),
      ‖y‖^2 + a^2 ≤ 1 → ∀ x,
      c*M.raw (f + t • M.z) x - D*M.raw f x ≤
        M.linearization f (hu.causalHeight (timeAxis p) y + a • f) x := by
  let M := hu.model hp hg hn
  obtain ⟨b,R,hb,he⟩ := causal_bounds_aux hu.normal_continuous (timeAxis p)
  obtain ⟨c,D,hc,hp'⟩ := causal_comparison hn (R := R)
    (mul_nonneg ht.le (show 0 ≤ M.lengthBound from norm_nonneg _)) hb
  refine ⟨c,D,hc,fun f hf y a ha x => ?_⟩
  have hy : ‖y‖ ≤ 1 := le_of_sq_le_sq (by linarith [sq_nonneg a]) one_pos.le
  have ha' : a ≤ 1 := le_of_sq_le_sq (by linarith [sq_nonneg ‖y‖]) one_pos.le
  have hshift : jetSize (M.frame x) (t • M.jet M.z x) ≤ t*M.lengthBound := by
    rw [jetSize_smul,abs_of_pos ht,jetSize_ambient hn (M.ambient x)]
    exact mul_le_mul_of_nonneg_left (M.length_le x) ht.le
  change c * M.raw (f+t • M.z) x - D * M.raw f x ≤ M.linearization _ _ _
  rw [SmoothShifts.raw,M.shift_jet _ hf.1 _ ht.le,SmoothShifts.linearization,
    (hu.model_linear hp hg hn).jet_line _ (hu.causalHeight_mem _ _) _ hf.1]
  exact hp' _ _ _ _ _ _ _ (M.factor x) (hf.2 x) hshift (he y hy x)
    (hu.translation_normal_matrix _ _ x (hu.basisAt x)) ha'
    (hu.causal_jet _ _ x (hu.basisAt x) ha)

theorem smooth_causal {t : ℝ} (ht : 0 < t) :
    let M := hu.model hp hg hn
    ∃ c D : ℝ, 0 < c ∧ ∀ f ∈ M.admissible, ∀ (y : Space (n+1)) (a : ℝ),
      ‖y‖^2 + a^2 ≤ 1 →
      c*M.smoothMass (dVg u) (f + t • M.z) - D*M.smoothMass (dVg u) f ≤
        M.mixed (dVg u) f (hu.causalHeight (timeAxis p) y + a • f) M.z := by
  let := hu.volume_finite
  let M := hu.model hp hg hn
  have hl := hu.model_linear hp hg hn
  obtain ⟨c,D,hc,he⟩ := hu.causal_pointwise hp hg hn ht
  refine ⟨c,D,hc,fun f hf y a ha => ?_⟩
  have hk := hl.line _ (hu.causalHeight_mem (timeAxis p) y) _ hf.1 a
  have hi := M.integrable_density (dVg u) (M.shift hf ht.le).1
  have hj := M.integrable_density (dVg u) hf.1
  have hm := hu.dVg_integrable
    (M.z.continuous.mul (hu.model_linearization_continuous hp hg hn hf.1 hk))
  refine le_trans ?_ (integral_mono ((hi.const_mul c).sub (hj.const_mul D)) hm (fun x => ?_))
  · simp only [Pi.sub_apply]
    rw [integral_sub (hi.const_mul _) (hj.const_mul _),integral_const_mul,integral_const_mul]
    exact le_rfl
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (he f hf y a ha x) (M.positive x).le)
    change c * (M.z x * M.raw (f+t • M.z) x) - D * (M.z x * M.raw f x) ≤ _
    exact le_of_eq (by ring)
end StrictSupport
end KneserPoulsen
