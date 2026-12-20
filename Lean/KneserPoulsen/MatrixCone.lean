module

public import KneserPoulsen.MatrixRoots
public import KneserPoulsen.Forms
public import KneserPoulsen.ConeConcavity

/-!
# Lemma 2.2 for the matrix polynomial of §2.1

The ambient space is the product of real symmetric matrices and the
real line. The cone includes its boundary and the homogeneity scales
the matrix and scalar together.
-/

@[expose] public section
noncomputable section
open Polynomial Matrix Set KneserPoulsen.Garding
open scoped Polynomial Topology

namespace KneserPoulsen

variable {n m : ℕ}

theorem matrixPolynomial_form {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (n : ℕ) {T : E → Matrix (Fin m) (Fin m) ℝ} {d : E → ℝ}
    (hT : ∀ i j, Form 1 (fun x => T x i j)) (hd : Form 1 d) :
    Form m (fun x => matrixPolynomial n (T x) (d x)) := by
  unfold matrixPolynomial
  refine Form.sum fun k hk => ?_
  rw [Finset.mem_range] at hk
  have hk' : 2 * k ≤ Fintype.card (Fin m) := by rw [Fintype.card_fin]; omega
  have hc := Form.charpoly_coeff hT hk'
  rw [Fintype.card_fin] at hc
  have h := (Form.const_mul (c n k) (hd.pow (2 * k))).mul
    (Form.const_mul ((-1 : ℝ) ^ (m - 2 * k)) hc)
  rw [Nat.add_sub_of_le (show 2 * k ≤ m by omega)] at h
  exact h

def symmetricMatrices (m : ℕ) : Submodule ℝ (Matrix (Fin m) (Fin m) ℝ) where
  carrier := {T | T.IsSymm}
  zero_mem' := isSymm_zero
  add_mem' := fun hA hB => IsSymm.add hA hB
  smul_mem' := fun a _ hA => IsSymm.smul hA a

def identityDirection (m : ℕ) : symmetricMatrices m × ℝ := (⟨1, isSymm_one⟩, 0)

def matrixForm (n : ℕ) (x : symmetricMatrices m × ℝ) : ℝ :=
  matrixPolynomial n x.1.val x.2

def Γ (n m : ℕ) : Set (symmetricMatrices m × ℝ) :=
  cone (matrixForm n) (identityDirection m)

theorem matrixForm_shift (n : ℕ) (x : symmetricMatrices m × ℝ) (t : ℝ) :
    matrixForm n (x + t • identityDirection m) = matrixPolynomial n (x.1.val + t • 1) x.2 := by
  change matrixPolynomial n (x.1.val + t • 1) (x.2 + t • (0 : ℝ)) = _
  rw [smul_zero, add_zero]

theorem matrixForm_identity (n m : ℕ) : matrixForm n (identityDirection m) = 1 := by
  change matrixPolynomial n (1 : Matrix (Fin m) (Fin m) ℝ) 0 = 1
  rw [matrixPolynomial_det, det_one]

theorem matrixForm_direction (hm : m ≤ n) :
    Direction m (matrixForm n) (identityDirection m) := by
  refine ⟨?_, by rw [matrixForm_identity]; exact one_pos, ?_⟩
  · apply matrixPolynomial_form n
    · intro i j
      exact Form.linear ((continuous_subtypeVal.comp continuous_fst).matrix_elem i j)
        (fun _ _ => rfl) (fun _ _ => rfl)
    · exact Form.linear continuous_snd (fun _ _ => rfl) (fun _ _ => rfl)
  · intro x
    obtain ⟨p, hp, hd, hc, he⟩ := (lemma_2_1 hm).2 x.1.val x.1.property x.2
    refine ⟨p, hp, hd, splits_iff_card_roots.mpr (hc.trans hd.symm), ?_⟩
    intro t
    rw [matrixForm_identity, one_mul, he, matrixForm_shift]

theorem mem_Γ {x : symmetricMatrices m × ℝ} :
    x ∈ Γ n m ↔ ∀ t : ℝ, 0 < t → 0 < matrixPolynomial n (x.1.val + t • 1) x.2 := by
  simp [Γ, cone, matrixForm_shift]

theorem mem_Γ_iff_no_positive_root (hm : m ≤ n) {x : symmetricMatrices m × ℝ} :
    x ∈ Γ n m ↔ ∀ t : ℝ, 0 < t → matrixPolynomial n (x.1.val + t • 1) x.2 ≠ 0 := by
  rw [Γ, (matrixForm_direction hm).no_positive_root]
  simp_rw [matrixForm_shift]

theorem mem_interior_Γ (hm : m ≤ n) {x : symmetricMatrices m × ℝ} :
    x ∈ interior (Γ n m) ↔ ∀ t : ℝ, 0 ≤ t → 0 < matrixPolynomial n (x.1.val + t • 1) x.2 := by
  rw [Γ, (matrixForm_direction hm).interior_cone]
  simp [strict, matrixForm_shift]

theorem closure_interior_Γ (hm : m ≤ n) : closure (interior (Γ n m)) = Γ n m := by
  rw [Γ, (matrixForm_direction hm).interior_cone, (matrixForm_direction hm).closure_strict]

/-- All claims of Lemma 2.2, with closedness included explicitly. -/
theorem lemma_2_2 (hm : 0 < m) (hmn : m ≤ n) :
    IsClosed (Γ n m) ∧ Convex ℝ (Γ n m) ∧ (0 : symmetricMatrices m × ℝ) ∈ Γ n m ∧
    (∀ x ∈ Γ n m, ∀ a : ℝ, 0 ≤ a → a • x ∈ Γ n m) ∧
    (∀ x ∈ Γ n m, 0 ≤ matrixForm n x ∧ 0 ≤ matrixForm n x ^ (m : ℝ)⁻¹) ∧
    (∀ x ∈ Γ n m, ∀ a : ℝ, 0 ≤ a →
      matrixForm n (a • x) ^ (m : ℝ)⁻¹ = a * matrixForm n x ^ (m : ℝ)⁻¹) ∧
    ConcaveOn ℝ (Γ n m) (fun x => matrixForm n x ^ (m : ℝ)⁻¹) ∧
    ∀ x ∈ Γ n m, ∀ y ∈ Γ n m, x + y ∈ Γ n m ∧
      matrixForm n x ^ (m : ℝ)⁻¹ + matrixForm n y ^ (m : ℝ)⁻¹ ≤
        matrixForm n (x + y) ^ (m : ℝ)⁻¹ := by
  have h := matrixForm_direction hmn
  exact ⟨h.isClosed_cone, h.convex, h.zero_mem, fun _ hx _ ha => h.scale hx ha,
    fun _ hx => ⟨h.nonneg hx, Real.rpow_nonneg (h.nonneg hx) _⟩,
    fun _ hx _ ha => h.root_homogeneous hm hx ha, h.concave hm,
    fun _ hx _ hy => ⟨h.add hx hy, h.superadditive hm hx hy⟩⟩

end KneserPoulsen
