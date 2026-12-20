module

public import KneserPoulsen.TraceContinuity

/-!
§6.4. Weighted trace and positive-direction inequalities on the smooth class.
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


variable {α β : ℝ} {a : C(Sphere n, ℝ)}

theorem continuous_ratio : Continuous (hu.model hp hg hn).ratio := by
  let M := hu.model hp hg hn
  exact M.z.continuous.div M.continuous_length (fun _ => (jetLength_pos _).ne')

include hu in
theorem dVg_integrable {g : Sphere n → ℝ} (hh : Continuous g) :
    Integrable g (dVg u) := by
  let := hu.volume_finite
  exact hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def length (hu : StrictSupport u) (a : C(Sphere n, ℝ)) (x : Sphere n) :=
  jetLength ((hu.basisAt x).jet (extension u a)).1

theorem abs_le_length (ha : a ∈ heights u) (x : Sphere n) : |a x| ≤ hu.length a x := by
  have he := first_coordinate_bound ((hu.basisAt x).jet (extension u a)).1
  rw [hu.jet_height ha] at he
  exact le_of_sq_le_sq (by rw [sq_abs,length]; linarith) (jetLength_pos _).le

def CurvatureBound (hu : StrictSupport u) (a : C(Sphere n, ℝ)) (β : ℝ) : Prop :=
  ∀ x : Sphere n,
    let D := hu.basisAt x
    (D.heightForm (extension u a) - (β * hu.length a x) • D.second).PosSemidef

theorem jet_curvature (ha : a ∈ heights u) (hβ : hu.CurvatureBound a β) (x : Sphere n) :
    let M := hu.model hp hg hn
    ((jetMatrix (M.frame x) (M.jet a x)).val -
      (β*jetLength (M.jet a x).1) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
  let D := hu.basisAt x
  change ((jetMatrix D.frame (D.jet (extension u a))).val -
    (β*hu.length a x) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef
  have he := (hβ x).conjTranspose_mul_mul_same D.frame
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    D.frame_eq hu (norm_eq_of_mem_sphere x)] at he
  rw [D.jetMatrix_eq hu (ne_zero_of_mem_unit_sphere x) ha]
  exact he

variable (hα : IsGreatest {x : ℝ | (equalEigenvalues n n 1).IsRoot x} α)

include hα

theorem smooth_weight (hs : s ∈ (hu.model hp hg hn).admissible) :
    let M := hu.model hp hg hn
    (∫ x, M.ratio x * (1+s x ^ 2) * M.traceDensity s x ∂dVg u) ≤
      weightConstant n α * M.smoothCost (dVg u) s := by
  let := hu.volume_finite
  let M := hu.model hp hg hn
  have hl := hu.model_linear hp hg hn
  obtain ⟨_,hi,he⟩ := hu.model_cost_integrable hp hg hn hs.1
  change _ ≤ weightConstant n α * M.smoothCost (dVg u) s
  rw [he, ← integral_const_mul]
  exact integral_mono (hu.dVg_integrable (((hu.continuous_ratio hp hg hn).mul
    (continuous_const.add (s.continuous.pow 2))).mul (hu.model_trace_continuous hp hg hn hs.1)))
    (hi.const_mul _) (M.local_trace_weight hα hl (hu.model_firstBound hp hg hn) hs)

theorem smooth_positive (hs : s ∈ (hu.model hp hg hn).admissible)
    (ha : a ∈ heights u) (hβ : hu.CurvatureBound a β)
    (k : C(Sphere n, ℝ)) (hk : ∀ x, 0 ≤ k x) :
    let M := hu.model hp hg hn
    (β-α) * (∫ x, k x * hu.length a x * M.traceDensity s x ∂dVg u) -
      (2*(n:ℝ)+1) * (∫ x, k x * hu.length a x * M.raw s x ∂dVg u) ≤
      M.mixed (dVg u) s a k := by
  let M := hu.model hp hg hn
  have hf : Continuous (fun x => k x * hu.length a x) := k.continuous.mul (hu.length_continuous ha)
  have ht := hu.dVg_integrable (hf.mul (hu.model_trace_continuous hp hg hn hs.1))
  have hd := hu.dVg_integrable (hf.mul (M.continuous_density _ hs.1))
  have hi := hu.dVg_integrable (k.continuous.mul (hu.model_linearization_continuous hp hg hn hs.1 ha))
  intro P
  refine le_trans ?_ (integral_mono ((ht.const_mul (β-α)).sub (hd.const_mul (2*(n:ℝ)+1)))
    hi (fun x => ?_))
  · simp only [Pi.sub_apply]
    rw [integral_sub (ht.const_mul _) (hd.const_mul _),integral_const_mul,integral_const_mul]
    exact le_rfl
  · have hl := jetLinearization_positive hα (M.factor x) (hs.2 x) (hu.jet_curvature hp hg hn ha hβ x)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (hk x))
    change (β-α) * (k x * hu.length a x * M.traceDensity s x) -
      (2*(n:ℝ)+1) * (k x * hu.length a x * M.raw s x) ≤
        k x * ((β-α)*hu.length a x*M.traceDensity s x - (2*(n:ℝ)+1)*hu.length a x*M.raw s x)
    exact le_of_eq (by ring)
end StrictSupport
end KneserPoulsen
