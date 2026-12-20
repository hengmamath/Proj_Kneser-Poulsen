module

public import KneserPoulsen.HessianVariation

/-!
The trace coefficient is the linearized density in the pointwise normal translation direction.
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

variable (hu : StrictSupport u)

def normalDirection (e : OrthonormalBasis (Fin (n+1)) ℝ (Space (n+1))) :
    Fin (n+2) → C(Sphere n, ℝ) :=
  Fin.cases (hu.translation 0 1) (fun i => hu.translation (e i) 0)

def normalCoefficient (hu : StrictSupport u)
    (e : OrthonormalBasis (Fin (n+1)) ℝ (Space (n+1))) : Fin (n+2) → C(Sphere n, ℝ) :=
  Fin.cases ⟨fun x => κ (N u x.val),continuous_κ.comp hu.normal_continuous⟩
    (fun i => ⟨fun x => ⟪N u x.val,e i⟫,hu.normal_continuous.inner continuous_const⟩)

theorem normalDirection_mem (e : OrthonormalBasis (Fin (n+1)) ℝ (Space (n+1)))
    (i : Fin (n+2)) : hu.normalDirection e i ∈ heights u := by
  cases i using Fin.cases with
  | zero => exact hu.translation_mem 0 1
  | succ i => exact hu.translation_mem (e i) 0

theorem normal_expansion (e : OrthonormalBasis (Fin (n+1)) ℝ (Space (n+1))) (x : Sphere n) :
    hu.translation (N u x.val) (κ (N u x.val)) =
      ∑ i, hu.normalCoefficient e i x • hu.normalDirection e i := by
  ext y
  rw [hu.translation_apply,Fin.sum_univ_succ]
  simp only [normalCoefficient,normalDirection,Fin.cases_zero,Fin.cases_succ,
    _root_.add_apply,_root_.sum_apply,_root_.smul_apply,ContinuousMap.coe_mk,smul_eq_mul,
    hu.translation_apply,inner_zero_left,zero_mul,one_mul,sub_zero,zero_sub,mul_neg,
    Finset.sum_neg_distrib]
  rw [e.sum_inner_mul_inner,sub_eq_add_neg]

variable (hp : ‖p‖ < 1) (hg : Separated u p) (hn : 2 ≤ n)
  {s : C(Sphere n, ℝ)}


theorem trace_normal (s : C(Sphere n, ℝ)) (x : Sphere n) :
    let M := hu.model hp hg hn
    M.traceDensity s x = M.linearization s (hu.translation (N u x.val) (κ (N u x.val))) x := by
  let M := hu.model hp hg hn
  let v := N u x.val
  have h₁ : (M.jet (hu.translation v (κ v)) x).1 = 0 := by
    change ((hu.basisAt x).jet _).1 = _
    rw [hu.translation_normal_first]
    change (hu.basisAt x).basis.repr (-rest v v (κ v)) = _
    rw [rest,boostLinear_self,sub_self,neg_zero,map_zero]
  have h₂ : jetMatrix (M.frame x) (M.jet (hu.translation v (κ v)) x) =
      (identityDirection n).1 := by
    have he : time v v (κ v) = 1 := by
      rw [time,real_inner_self_eq_norm_sq]
      nlinarith [κ_sq v]
    exact (hu.translation_normal_matrix v (κ v) x (hu.basisAt x)).trans
      (show time v v (κ v) • (identityDirection n).1 = _ by rw [he,one_smul])
  change jetTrace (M.frame x) (M.γ x) (M.jet s x) =
    jetLinearization (M.frame x) (M.γ x) (M.jet s x) (M.jet (hu.translation v (κ v)) x)
  rw [jetLinearization_formula _ _ _ _ (ρ := 0) (by rw [h₁,inner_zero_right,zero_div]),h₂,
    zero_div,mul_zero,zero_mul,sub_zero]
  rfl

theorem trace_expansion (s : C(Sphere n, ℝ)) (x : Sphere n)
    (e : OrthonormalBasis (Fin (n+1)) ℝ (Space (n+1))) :
    let M := hu.model hp hg hn
    M.traceDensity s x =
      ∑ i, hu.normalCoefficient e i x * M.linearization s (hu.normalDirection e i) x := by
  intro M
  have hl := hu.model_linear hp hg hn
  obtain ⟨L,hL⟩ := M.linearization_agree hl s x
  rw [hu.trace_normal hp hg hn,← hL _ (hu.translation_mem _ _),hu.normal_expansion e,map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_smul,hL _ (hu.normalDirection_mem _ _),smul_eq_mul]

theorem integral_trace_expansion (hs : s ∈ heights u) (k : C(Sphere n, ℝ))
    (e : OrthonormalBasis (Fin (n+1)) ℝ (Space (n+1))) :
    let M := hu.model hp hg hn
    (∫ x, k x * M.traceDensity s x ∂dVg u) =
      ∑ i, M.mixed (dVg u) s (hu.normalDirection e i) (k * hu.normalCoefficient e i) := by
  intro M
  have he (x) : k x * M.traceDensity s x = ∑ i, (k * hu.normalCoefficient e i) x *
      M.linearization s (hu.normalDirection e i) x := by
    rw [hu.trace_expansion hp hg hn s x e,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
  simp_rw [he]
  exact integral_finsetSum _ (fun i _ => hu.mixed_integrable hp hg hn hs
    (hu.normalDirection_mem e i) (k * hu.normalCoefficient e i))

end StrictSupport
end KneserPoulsen
