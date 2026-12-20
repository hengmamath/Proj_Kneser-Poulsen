module

public import KneserPoulsen.RelaxationSign

/-!
# Comparing nearby singular controls without an upper Hessian bound

Work locally at each orthogonal basis. If it diagonalizes the limit,
each positive weight admits a uniform relative lower estimate nearby.
Zero weights require only nonnegativity. If the basis fails to diagonalize
the limit, it cannot be a diagonalizing basis for nearby data either.
Compactness makes these neighborhoods uniform over all bases.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology ContDiff Matrix.Norms.L2Operator

namespace KneserPoulsen

open Garding Matrix

variable {n : ℕ} {γ ε d t : ℝ}

variable {A B C : Matrix (Fin n) (Fin n) ℝ} {x : FirstJet n} {H K : symmetricMatrices n}
  {u v : HeightJet n}

theorem eventually_forall_compact {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {a : X} {s : Set Y} (hs : IsCompact s) {P : X → Y → Prop}
    (h : ∀ b ∈ s, ∀ᶠ z : X × Y in 𝓝 (a, b), P z.1 z.2) :
    ∀ᶠ x in 𝓝 a, ∀ y ∈ s, P x y := by
  let W := {z : X × Y | P z.1 z.2}
  have hW : {a} ×ˢ s ⊆ interior W := by
    rintro ⟨x, y⟩ ⟨rfl : x = a, hy⟩
    exact mem_interior_iff_mem_nhds.mpr (h y hy)
  obtain ⟨U, V, hU, _, hu, hv, hsub⟩ :=
    generalized_tube_lemma isCompact_singleton hs isOpen_interior hW
  filter_upwards [hU.eventually_mem (hu (mem_singleton a))] with x hx
  intro y hy
  exact interior_subset (hsub (show (x, y) ∈ U ×ˢ V from ⟨hx, hv hy⟩))

theorem eventually_forall_of_compactSpace {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [CompactSpace Y] {a : X} {P : X → Y → Prop}
    (h : ∀ b : Y, ∀ᶠ z : X × Y in 𝓝 (a, b), P z.1 z.2) :
    ∀ᶠ x in 𝓝 a, ∀ y, P x y := by
  simpa only [forall_mem_univ] using
    eventually_forall_compact (P := P) isCompact_univ (a := a) (fun b _ => h b)

theorem basis_lower_comparison (hC : C.PosSemidef) {r : ℝ} (hr : r < 1) :
    ∀ᶠ A in 𝓝 C, ∀ U : unitary (Matrix (Fin n) (Fin n) ℝ), A.PosSemidef →
      U.valᴴ * A * U.val = Matrix.diagonal (U.valᴴ * A * U.val).diag →
      ∃ V : unitary (Matrix (Fin n) (Fin n) ℝ),
        (U.valᴴ * A * U.val - r • (V.valᴴ * C * V.val)).PosSemidef := by
  let F := fun z : Matrix (Fin n) (Fin n) ℝ × unitary (Matrix (Fin n) (Fin n) ℝ) =>
    z.2.valᴴ * z.1 * z.2.val
  have hf : Continuous F :=
    ((continuous_subtypeVal.comp continuous_snd).matrix_conjTranspose.matrix_mul
      continuous_fst).matrix_mul (continuous_subtypeVal.comp continuous_snd)
  apply eventually_forall_of_compactSpace
  intro U
  by_cases he : F (C, U) = Matrix.diagonal (F (C, U)).diag
  · have hp : (F (C, U)).PosSemidef := hC.conjTranspose_mul_mul_same U.val
    have ha : ∀ᶠ z in 𝓝 (C, U), ∀ i, z.1.PosSemidef →
        r * F (C,U) i i ≤ F z i i := by
      apply eventually_all.mpr
      intro i
      have hn : 0 ≤ F (C,U) i i := hp.diag_nonneg
      rcases hn.eq_or_lt with hz | hpos
      · exact Eventually.of_forall fun z hz' => by
          rw [← hz, mul_zero]
          exact (hz'.conjTranspose_mul_mul_same z.2.val).diag_nonneg
      · have hl := mul_lt_of_lt_one_left hpos hr
        filter_upwards [(hf.matrix_elem i i).continuousAt.eventually_const_lt hl] with z hz
        exact fun _ => hz.le
    filter_upwards [ha] with z hz
    intro hA hd
    refine ⟨U, ?_⟩
    change (F z - r • F (C, U)).PosSemidef
    change F z = Matrix.diagonal (F z).diag at hd
    rw [hd, he, ← diagonal_smul, diagonal_sub, posSemidef_diagonal_iff]
    exact fun i => sub_nonneg.mpr (hz i hA)
  · have hs := isClosed_eq hf hf.matrix_diag.matrix_diagonal
    filter_upwards [hs.isOpen_compl.eventually_mem he] with z hz
    exact fun _ h => (hz h).elim

theorem diagonalize_posSemidef (hA : A.PosSemidef) :
    ∃ U : unitary (Matrix (Fin n) (Fin n) ℝ),
      U.valᴴ * A * U.val = Matrix.diagonal (U.valᴴ * A * U.val).diag := by
  let U := hA.isHermitian.eigenvectorUnitary
  have hU : U.valᴴ * U.val = 1 := U.property.1
  have he : U.valᴴ * A * U.val = Matrix.diagonal hA.isHermitian.eigenvalues := by
    have hs : A = U.val * Matrix.diagonal hA.isHermitian.eigenvalues * U.valᴴ := by
      simpa only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id,
        Function.id_comp, Matrix.star_eq_conjTranspose] using hA.isHermitian.spectral_theorem
    conv_lhs => rw [hs]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, Matrix.one_mul,
      Matrix.mul_assoc, hU, Matrix.mul_one]
  exact ⟨U, by rw [he, diag_diagonal]⟩

theorem trace_rotate (C U T : Matrix (Fin n) (Fin n) ℝ) :
    (C * (Uᴴ * T * U)).trace = (U * C * Uᴴ * T).trace := by
  rw [trace_mul_cycle']
  simp only [Matrix.mul_assoc]

theorem nearby_trace_comparison (hC : C.PosSemidef) {r : ℝ} (hr : r < 1) :
    ∀ᶠ A in 𝓝 C, A.PosSemidef →
      ∃ D : Matrix (Fin n) (Fin n) ℝ, D * Dᴴ = 1 ∧ Dᴴ * D = 1 ∧
        ∀ T : symmetricMatrices n, T.val.PosSemidef →
          r * pairing C (congrSymm D T) ≤ pairing A T := by
  filter_upwards [basis_lower_comparison hC hr] with A hA
  intro hp
  obtain ⟨U, hU⟩ := diagonalize_posSemidef hp
  obtain ⟨V, hV⟩ := hA U hp hU
  have hu : U.val * U.valᴴ = 1 := U.property.2
  have hu' : U.valᴴ * U.val = 1 := U.property.1
  have hv : V.val * V.valᴴ = 1 := V.property.2
  have hv' : V.valᴴ * V.val = 1 := V.property.1
  let D := U.val * V.valᴴ
  have hd : Dᴴ = V.val * U.valᴴ := by
    unfold D
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
  refine ⟨D, ?_, ?_, ?_⟩
  · rw [hd]
    unfold D
    rw [← Matrix.mul_assoc, Matrix.mul_assoc U.val, hv', Matrix.mul_one, hu]
  · rw [hd]
    unfold D
    rw [← Matrix.mul_assoc, Matrix.mul_assoc V.val, hu', Matrix.mul_one, hv]
  · intro T hT
    have hb := hV.mul_mul_conjTranspose_same U.val
    have he : (A - r • (D * C * Dᴴ)).PosSemidef := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        ← Matrix.mul_assoc U.val (U.valᴴ * A), ← Matrix.mul_assoc U.val U.valᴴ, hu,
        Matrix.one_mul, Matrix.mul_assoc A, hu, Matrix.mul_one] at hb
      rw [hd]
      unfold D
      simpa only [Matrix.mul_assoc] using hb
    have h := trace_pair_nonneg he hT
    rw [Matrix.sub_mul, trace_sub, Matrix.smul_mul, trace_smul, smul_eq_mul, sub_nonneg] at h
    rw [pairing_val, congrSymm_val, trace_rotate]
    exact h

end KneserPoulsen
