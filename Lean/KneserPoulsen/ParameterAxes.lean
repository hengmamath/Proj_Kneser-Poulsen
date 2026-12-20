module

public import KneserPoulsen.ExtendedTrace

/-!
The time axis first, the n+1 spatial axes next, and the positive dilation axis last.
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

def parameterScale (n : ℕ) : Space (n+3) →L[ℝ] ℝ :=
  EuclideanSpace.proj (Fin.last (n+1)).succ

def spatialPart (x : Space (n+3)) : Space (n+1) :=
  WithLp.toLp 2 (fun i => x i.castSucc.succ)

theorem spatialPart_zero : spatialPart (0 : Space (n+3)) = 0 := by ext; rfl

def parameterHeight (c : Space (n+1)) : Space (n+3) →L[ℝ] C(Sphere n, ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => x 0 • hu.ambientHeight c + hu.spatialHeight c (spatialPart x)
      map_add' := fun x y => by
        have he : spatialPart (x+y) = spatialPart x + spatialPart y := by ext; rfl
        ext z
        simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul,PiLp.add_apply,he,
          hu.spatialHeight_apply,inner_add_left]
        ring
      map_smul' := fun a x => by
        have he : spatialPart (a • x) = a • spatialPart x := by ext; rfl
        ext z
        simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul,PiLp.smul_apply,he,
          hu.spatialHeight_apply,real_inner_smul_left,RingHom.id_apply]
        ring }

theorem parameterHeight_def (c : Space (n+1)) (x : Space (n+3)) :
    hu.parameterHeight c x = x 0 • hu.ambientHeight c + hu.spatialHeight c (spatialPart x) := rfl

theorem spatialHeight_zero (c : Space (n+1)) : hu.spatialHeight c 0 = 0 := by
  ext x
  simp [hu.spatialHeight_apply]

theorem parameter_time (c : Space (n+1)) :
    parameterScale n (EuclideanSpace.single 0 1) = 0 ∧
      hu.parameterHeight c (EuclideanSpace.single 0 1) = hu.ambientHeight c := by
  have he : spatialPart (EuclideanSpace.single 0 1 : Space (n+3)) = 0 := by
    ext
    simp [spatialPart,EuclideanSpace.single]
  rw [hu.parameterHeight_def,he,hu.spatialHeight_zero]
  simp [parameterScale,EuclideanSpace.single]

theorem parameter_space (c : Space (n+1)) (i : Fin (n+1)) :
    parameterScale n (EuclideanSpace.single i.castSucc.succ 1) = 0 ∧
      hu.parameterHeight c (EuclideanSpace.single i.castSucc.succ 1) =
        hu.spatialHeight c (EuclideanSpace.basisFun (Fin (n+1)) ℝ i) := by
  have he : spatialPart (EuclideanSpace.single i.castSucc.succ 1 : Space (n+3)) =
      EuclideanSpace.single i 1 := by
    ext j
    simp [spatialPart,EuclideanSpace.single,PiLp.single_apply]
  rw [hu.parameterHeight_def,he]
  simp [parameterScale,EuclideanSpace.single,EuclideanSpace.basisFun_apply,
    Fin.castSucc_ne_last]

theorem parameter_last (c : Space (n+1)) :
    parameterScale n (EuclideanSpace.single (Fin.last (n+1)).succ 1) = 1 ∧
      hu.parameterHeight c (EuclideanSpace.single (Fin.last (n+1)).succ 1) = 0 := by
  have he : spatialPart (EuclideanSpace.single (Fin.last (n+1)).succ 1 : Space (n+3)) = 0 := by
    ext i
    simp [spatialPart,EuclideanSpace.single,Fin.castSucc_ne_last]
  rw [hu.parameterHeight_def,he,hu.spatialHeight_zero]
  simp [parameterScale,EuclideanSpace.single]

end StrictSupport
end KneserPoulsen
