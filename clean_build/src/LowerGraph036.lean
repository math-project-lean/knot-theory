import CorePiece

noncomputable section
namespace Knot036.Tail

open Set
open scoped NNReal

set_option Elab.async false
set_option debug.skipKernelTC false
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 11000

/-- A bounded linear map on a dense core extends to the completed source. -/
theorem core_extend {ι X Y : Type*}
    [AddCommGroup ι] [Module ℝ ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (a : ι →ₗ[ℝ] X) (b : ι →ₗ[ℝ] Y) (ha : DenseRange a) (C : ℝ)
    (hb : ∀ i, ‖b i‖ ≤ C * ‖a i‖) :
    ∃ T : X →L[ℝ] Y, ∀ i, T (a i) = b i := by
  let joint : ι → X × Y := fun i => (a i, b i)
  let G : Submodule ℝ (X × Y) := {
    carrier := Set.range joint
    zero_mem' := ⟨0, Prod.ext (map_zero a) (map_zero b)⟩
    add_mem' := by
      rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
      exact ⟨i + j, Prod.ext (map_add a i j) (map_add b i j)⟩
    smul_mem' := by
      rintro r _ ⟨i, rfl⟩
      exact ⟨r • i, Prod.ext (map_smul a r i) (map_smul b r i)⟩
  }
  let P := G.topologicalClosure
  letI : CompleteSpace P := G.isClosed_topologicalClosure.isComplete.completeSpace_coe
  let pX : P →L[ℝ] X := (ContinuousLinearMap.fst ℝ X Y).comp P.subtypeL
  let pY : P →L[ℝ] Y := (ContinuousLinearMap.snd ℝ X Y).comp P.subtypeL
  let point (i : ι) : P :=
    ⟨joint i, G.le_topologicalClosure (show joint i ∈ G from ⟨i, rfl⟩)⟩
  have hNormX : Continuous (fun p : X × Y => ‖p.1‖) := continuous_fst.norm
  have hNormY : Continuous (fun p : X × Y => ‖p.2‖) := continuous_snd.norm
  have hControl : closure (Set.range joint) ⊆ {p : X × Y | ‖p.2‖ ≤ C * ‖p.1‖} :=
    closure_minimal (by rintro _ ⟨i, rfl⟩; exact hb i)
      (isClosed_le hNormY (continuous_const.mul hNormX))
  let K : ℝ≥0 := ⟨max 1 C, zero_le_one.trans (le_max_left 1 C)⟩
  have hBound (p : P) : ‖p‖ ≤ (K : ℝ) * ‖pX p‖ := by
    change max ‖(p : X × Y).1‖ ‖(p : X × Y).2‖ ≤ max 1 C * ‖(p : X × Y).1‖
    refine max_le ?_ ((hControl p.property).trans ?_)
    · simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (le_max_left 1 C) (norm_nonneg (p : X × Y).1)
    · exact mul_le_mul_of_nonneg_right (le_max_right 1 C) (norm_nonneg (p : X × Y).1)
  have hRange : Set.range a ⊆ Set.range pX := by
    rintro _ ⟨i, rfl⟩
    exact ⟨point i, rfl⟩
  have hAnti := pX.antilipschitz_of_bound hBound
  have hClosed := hAnti.isClosed_range pX.uniformContinuous
  have hSurj : Function.Surjective pX := by
    intro x
    have hx := closure_mono hRange (ha x)
    rw [hClosed.closure_eq] at hx
    exact hx
  let eX : P ≃L[ℝ] X := ContinuousLinearEquiv.ofBijective pX
    (LinearMap.ker_eq_bot.mpr hAnti.injective) (LinearMap.range_eq_top.mpr hSurj)
  refine ⟨pY.comp eX.symm.toContinuousLinearMap, fun i => ?_⟩
  have hX : eX (point i) = a i := rfl
  change pY (eX.symm (a i)) = b i
  calc
    _ = pY (eX.symm (eX (point i))) := congrArg (fun x => pY (eX.symm x)) hX.symm
    _ = pY (point i) := congrArg pY (eX.symm_apply_apply (point i))
    _ = b i := rfl

/-- One-sided bounds extend a pair of core maps to a commuting graph square. -/
theorem lower_graph {ι κ ι' κ' : Type*}
    [AddCommGroup ι] [Module ℝ ι] [AddCommGroup κ] [Module ℝ κ]
    [AddCommGroup ι'] [Module ℝ ι'] [AddCommGroup κ'] [Module ℝ κ']
    (A : Knot036.Excision.Piece ι κ) (B : Knot036.Excision.Piece ι' κ')
    (U : ι →ₗ[ℝ] ι') (V : κ →ₗ[ℝ] κ') (K : ℝ) (hK : 0 ≤ K)
    (hu : ∀ a, ‖B.J (B.src (U a))‖ ≤ K * ‖A.J (A.src a)‖)
    (hv : ∀ b, ‖B.tgt (V b)‖ ≤ K * ‖A.tgt b‖)
    (hd : ∀ a, B.d (U a) = V (A.d a)) :
    ∃ P : A.X →L[ℝ] B.X, ∃ Q : A.Y →L[ℝ] B.Y,
      (∀ a, P (A.src a) = B.src (U a)) ∧
      (∀ b, Q (A.tgt b) = B.tgt (V b)) ∧
      ∀ x, B.D (P x) = Q (A.D x) := by
  obtain ⟨Q, hQ⟩ := core_extend A.tgt (B.tgt.comp V) A.target_dense K hv
  have hCore (a : ι) : B.D (B.src (U a)) = Q (A.D (A.src a)) := by
    rw [A.read, B.read, hd, hQ]
    rfl
  have hBound (a : ι) :
      ‖(B.src.comp U) a‖ ≤ ((K + 0) * ‖A.J‖ + ‖Q‖ * ‖A.D‖) * ‖A.src a‖ :=
    Knot036.Excision.graph_bound A.J A.D B.J B.D Q (c := K) (m := 0) hK le_rfl
      (A.src a) (B.src (U a)) (B.control _) (hu a)
      (by rw [hCore, sub_self, norm_zero, zero_mul])
  obtain ⟨P, hP⟩ := core_extend A.src (B.src.comp U) A.source_dense _ hBound
  refine ⟨P, Q, hP, hQ, fun x => ?_⟩
  have hAgree : Set.range A.src ⊆ {s | B.D (P s) = Q (A.D s)} := by
    rintro _ ⟨a, rfl⟩
    change B.D (P (A.src a)) = Q (A.D (A.src a))
    exact (congrArg B.D (hP a)).trans (hCore a)
  exact closure_minimal hAgree (isClosed_eq (B.D.continuous.comp P.continuous)
    (Q.continuous.comp A.D.continuous)) (A.source_dense x)

#print axioms core_extend
#print axioms lower_graph

end Knot036.Tail
end
