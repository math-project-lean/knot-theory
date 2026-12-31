import KnotHolonomy.ProofExecution20261113.TheFredholmComplementAndActualCokernelLiftGiveAStableMixedRightInverse

noncomputable section
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.ProofExecution20261113.TheFredholmComplementAndActualCokernelLiftGiveAStableMixedRightInverse
open scoped InnerProductSpace BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 16500000
set_option maxRecDepth 14000

namespace KnotHolonomy.ProofExecution20261113.OriginalFinitePhysicalDirectionsSupplyTheSameStableMixedParameterLift

universe u v

section

variable {X : Type u} {Y : Type v}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

private theorem mixedSum (D : X × Perturbation →L[ℝ] Y) (x : X) (p : Perturbation) :
    D (x, p) = D.comp (ContinuousLinearMap.inl ℝ X Perturbation) x +
      D.comp (ContinuousLinearMap.inr ℝ X Perturbation) p := by
  change D (x, p) = D (x, 0) + D (0, p)
  rw [← map_add]
  simp

/-- All finite coefficients act in the same parameter space, including the empty sum. -/
private theorem realizeTest (D : X × Perturbation →L[ℝ] Y) :
    let A := D.comp (ContinuousLinearMap.inl ℝ X Perturbation)
    let B := D.comp (ContinuousLinearMap.inr ℝ X Perturbation)
    ∀ (m : ℕ) (Q : Fin m → Y),
      (∀ y, ∃ (v : X) (c : Fin m → ℝ), y = A v + ∑ i, c i • Q i) →
      (∀ i, ∃ p : Perturbation, B p = Q i) →
      Function.Surjective D := by
  intro A B m Q hspan hreal
  choose p hp using hreal
  intro y
  obtain ⟨v, c, hy⟩ := hspan y
  refine ⟨(v, ∑ i, c i • p i), ?_⟩
  calc
    D (v, ∑ i, c i • p i) = A v + B (∑ i, c i • p i) := mixedSum D _ _
    _ = A v + ∑ i, c i • Q i := by simp only [map_sum, map_smul, hp]
    _ = y := hy.symm

variable [CompleteSpace Y]

/-- Projecting away the first block leaves a surjective map on the actual
parameter space. No closed range hypothesis is needed for this step. -/
private theorem projectedOnto (D : X × Perturbation →L[ℝ] Y)
    (hs : Function.Surjective D) :
    let A := D.comp (ContinuousLinearMap.inl ℝ X Perturbation)
    let B := D.comp (ContinuousLinearMap.inr ℝ X Perturbation)
    let C := A.rangeᗮ
    Function.Surjective (C.orthogonalProjectionOnto.comp B) := by
  intro A B C z
  obtain ⟨⟨x, p⟩, he⟩ := hs (z : Y)
  have hzero : C.orthogonalProjectionOnto (A x) = 0 :=
    A.range.orthogonalProjectionOnto_orthogonal_apply_eq_zero
      (show A x ∈ A.range from ⟨x, rfl⟩)
  have hsplit : A x + B p = (z : Y) := (mixedSum D x p).symm.trans he
  refine ⟨p, ?_⟩
  calc
    C.orthogonalProjectionOnto (B p) =
        C.orthogonalProjectionOnto (A x + B p) := by rw [map_add, hzero, zero_add]
    _ = C.orthogonalProjectionOnto (z : Y) := congrArg C.orthogonalProjectionOnto hsplit
    _ = z := by simp

/-- Use the finite dimension of the local cokernel. Its dimension may change
when the mixed operator moves, so the section is chosen afresh at each point. -/
private theorem liftAt [CompleteSpace X] (D : X × Perturbation →L[ℝ] Y)
    (hs : Function.Surjective D) :
    let A := D.comp (ContinuousLinearMap.inl ℝ X Perturbation)
    let B := D.comp (ContinuousLinearMap.inr ℝ X Perturbation)
    let C := A.rangeᗮ
    A.IsFredholm → FiniteDimensional ℝ C ∧
      ∃ T : C →L[ℝ] Perturbation, ∀ z : C, C.orthogonalProjectionOnto (B (T z)) = z := by
  intro A B C hf
  let hd : FiniteDimensional ℝ C :=
    (the_actual_fredholm_orthogonal_complement_and_a_cokernel_lift_split_the_mixed_derivative_stably
      X Y D hf).1
  let L := C.orthogonalProjectionOnto.comp B
  have htop : L.range = ⊤ := L.range_eq_top_of_surjective (projectedOnto D hs)
  obtain ⟨T, hT⟩ := L.exists_rightInverse_of_surjective htop
  refine ⟨hd, T, ?_⟩
  intro z
  exact DFunLike.congr_fun hT z

end

theorem finite_physical_directions_supply_the_same_stable_mixed_parameter_lift :
  ∀ (X₁ : Type u) [NormedAddCommGroup X₁] [InnerProductSpace ℝ X₁] [CompleteSpace X₁]
      (Y₁ : Type v) [NormedAddCommGroup Y₁] [InnerProductSpace ℝ Y₁] [CompleteSpace Y₁]
      (D₁ : X₁ × Perturbation →L[ℝ] Y₁),
      let A₁ := D₁.comp (ContinuousLinearMap.inl ℝ X₁ Perturbation)
      let B₁ := D₁.comp (ContinuousLinearMap.inr ℝ X₁ Perturbation)
      let _Ck := A₁.rangeᗮ
      A₁.IsFredholm →
      ∀ (m : ℕ) (Q : Fin m → Y₁),
      (∀ y, ∃ (v : X₁) (c : Fin m → ℝ), y = A₁ v + ∑ i, c i • Q i) →
      (∀ i, ∃ p : Perturbation, B₁ p = Q i) →
      ∃ δ : ℝ, 0 < δ ∧ ∀ D₂ : X₁ × Perturbation →L[ℝ] Y₁, ‖D₂ - D₁‖ < δ →
        Function.Surjective D₂ ∧ ∃ U₂ : Y₁ →L[ℝ] X₁ × Perturbation,
          D₂.comp U₂ = ContinuousLinearMap.id ℝ Y₁ ∧
          (let A₂ := D₂.comp (ContinuousLinearMap.inl ℝ X₁ Perturbation)
           let B₂ := D₂.comp (ContinuousLinearMap.inr ℝ X₁ Perturbation)
           let Ck₂ := A₂.rangeᗮ
           A₂.IsFredholm → FiniteDimensional ℝ Ck₂ ∧
             ∃ T : Ck₂ →L[ℝ] Perturbation,
               ∀ z : Ck₂, Ck₂.orthogonalProjectionOnto (B₂ (T z)) = z) := by
  intro X₁ _ _ _ Y₁ _ _ _ D₁ A₁ B₁ Ck hf m Q hspan hreal
  have hs := realizeTest D₁ m Q hspan hreal
  have hsection : ∃ T : Ck →L[ℝ] Perturbation,
      ∀ z : Ck, Ck.orthogonalProjectionOnto (B₁ (T z)) = z := (liftAt D₁ hs hf).2
  obtain ⟨T, hT⟩ := hsection
  have hcenter :=
    the_actual_fredholm_orthogonal_complement_and_a_cokernel_lift_split_the_mixed_derivative_stably
      X₁ Y₁ D₁ hf
  obtain ⟨e, U, _, _, _, _, _, δ, hδ, hnear⟩ := hcenter.2.2 T hT
  refine ⟨δ, hδ, ?_⟩
  intro D₂ hclose
  obtain ⟨U₂, hu, hsurj, _⟩ := hnear D₂ hclose
  exact ⟨hsurj, U₂, hu, liftAt D₂ hsurj⟩

private theorem checkedExpected :
  ∀ (X₁ : Type u) [NormedAddCommGroup X₁] [InnerProductSpace ℝ X₁] [CompleteSpace X₁]
      (Y₁ : Type v) [NormedAddCommGroup Y₁] [InnerProductSpace ℝ Y₁] [CompleteSpace Y₁]
      (D₁ : X₁ × Perturbation →L[ℝ] Y₁),
      let A₁ := D₁.comp (ContinuousLinearMap.inl ℝ X₁ Perturbation)
      let B₁ := D₁.comp (ContinuousLinearMap.inr ℝ X₁ Perturbation)
      let _Ck := A₁.rangeᗮ
      A₁.IsFredholm →
      ∀ (m : ℕ) (Q : Fin m → Y₁),
      (∀ y, ∃ (v : X₁) (c : Fin m → ℝ), y = A₁ v + ∑ i, c i • Q i) →
      (∀ i, ∃ p : Perturbation, B₁ p = Q i) →
      ∃ δ : ℝ, 0 < δ ∧ ∀ D₂ : X₁ × Perturbation →L[ℝ] Y₁, ‖D₂ - D₁‖ < δ →
        Function.Surjective D₂ ∧ ∃ U₂ : Y₁ →L[ℝ] X₁ × Perturbation,
          D₂.comp U₂ = ContinuousLinearMap.id ℝ Y₁ ∧
          (let A₂ := D₂.comp (ContinuousLinearMap.inl ℝ X₁ Perturbation)
           let B₂ := D₂.comp (ContinuousLinearMap.inr ℝ X₁ Perturbation)
           let Ck₂ := A₂.rangeᗮ
           A₂.IsFredholm → FiniteDimensional ℝ Ck₂ ∧
             ∃ T : Ck₂ →L[ℝ] Perturbation,
               ∀ z : Ck₂, Ck₂.orthogonalProjectionOnto (B₂ (T z)) = z) := finite_physical_directions_supply_the_same_stable_mixed_parameter_lift.{u,v}

end KnotHolonomy.ProofExecution20261113.OriginalFinitePhysicalDirectionsSupplyTheSameStableMixedParameterLift
