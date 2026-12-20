module

public import KneserPoulsen.ParameterAxes

/-!
The coefficient ball for the mixed row consists precisely of the allowed causal perturbations.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

open Hyperbolic Radial Flat

namespace StrictSupport

variable {u : Space (n+1) → ℝ} {p θ : Space (n+1)}

variable (hu : StrictSupport u)

def rowVector (a : Fin (n+2) → ℝ) : Space (n+3) :=
  EuclideanSpace.single 0 1 + ∑ i, a i • EuclideanSpace.single i.succ 1

theorem rowVector_coord (a : Fin (n+2) → ℝ) (j : Fin (n+3)) :
    rowVector a j = (EuclideanSpace.single 0 1 : Space (n+3)) j +
      ∑ i, a i * (EuclideanSpace.single i.succ 1 : Space (n+3)) j := by
  have he (x : Space (n+3)) : x j = EuclideanSpace.proj j x := rfl
  simp only [he,rowVector,map_add,map_sum,map_smul,smul_eq_mul]

theorem rowVector_time (a : Fin (n+2) → ℝ) : rowVector a 0 = 1 := by
  simp [rowVector_coord,EuclideanSpace.single]

theorem rowVector_succ (a : Fin (n+2) → ℝ) (i : Fin (n+2)) : rowVector a i.succ = a i := by
  simp [rowVector_coord,EuclideanSpace.single,PiLp.single_apply]

theorem rowVector_norm (a : Fin (n+2) → ℝ) :
    ‖spatialPart (rowVector a)‖ ^ 2 + (parameterScale n (rowVector a))^2 =
      ∑ i, a i ^ 2 := by
  rw [Fin.sum_univ_castSucc,EuclideanSpace.norm_sq_eq]
  simp [spatialPart,parameterScale,rowVector_succ,Real.norm_eq_abs]
  exact congrArg (fun x : ℝ => x^2) (rowVector_succ a (Fin.last (n+1)))

theorem parameter_causal (c : Space (n+1)) (a : Fin (n+2) → ℝ) :
    hu.parameterHeight c (rowVector a) = hu.causalHeight c (spatialPart (rowVector a)) := by
  rw [hu.parameterHeight_def,rowVector_time,one_smul,hu.causalHeight_eq]

def parameterMap (c : Space (n+1)) (s : C(Sphere n, ℝ)) : Space (n+3) →L[ℝ] C(Sphere n, ℝ) :=
  (parameterScale n).smulRight s + hu.parameterHeight c

theorem parameterMap_def (c : Space (n+1)) (s : C(Sphere n, ℝ)) (v : Space (n+3)) :
    hu.parameterMap c s v = parameterScale n v • s + hu.parameterHeight c v := rfl

theorem parameterMap_time (c : Space (n+1)) (s : C(Sphere n, ℝ)) :
    hu.parameterMap c s (EuclideanSpace.single 0 1) = hu.ambientHeight c := by
  rw [hu.parameterMap_def,(hu.parameter_time c).1,(hu.parameter_time c).2,zero_smul,zero_add]

theorem parameterMap_space (c : Space (n+1)) (s : C(Sphere n, ℝ)) (i : Fin (n+1)) :
    hu.parameterMap c s (EuclideanSpace.single i.castSucc.succ 1) =
      hu.spatialHeight c (EuclideanSpace.basisFun (Fin (n+1)) ℝ i) := by
  rw [hu.parameterMap_def,(hu.parameter_space c i).1,(hu.parameter_space c i).2,zero_smul,zero_add]

theorem parameterMap_last (c : Space (n+1)) (s : C(Sphere n, ℝ)) :
    hu.parameterMap c s (EuclideanSpace.single (Fin.last (n+1)).succ 1) = s := by
  rw [hu.parameterMap_def,(hu.parameter_last c).1,(hu.parameter_last c).2,one_smul,add_zero]

end StrictSupport
end KneserPoulsen
