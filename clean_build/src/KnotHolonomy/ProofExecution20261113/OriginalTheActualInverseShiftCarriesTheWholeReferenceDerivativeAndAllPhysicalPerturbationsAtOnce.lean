import KnotHolonomy.ProofExecution20261113.OriginalAFullMeasureAffineLawOnAnActualInverseWindowFixesEveryLiftedDirection

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ContDiff NNReal ENNReal BigOperators Matrix Matrix.Norms.Elementwise Pointwise
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (E4 V)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
set_option maxRecDepth 25000
set_option maxHeartbeats 22000000
set_option synthInstance.maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket the_original_adjoint_rows_read_the_same_unitary_matrix)
open KnotHolonomy.Dots.SharedGeometry hiding E4
set_option maxRecDepth 44000
set_option maxHeartbeats 49000000
set_option synthInstance.maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
open OriginalAFullMeasureAffineLawOnAnActualInverseWindowFixesEveryLiftedDirection

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualInverseShiftCarriesTheWholeReferenceDerivativeAndAllPhysicalPerturbationsAtOnce

private theorem matrix_reading_is_bounded :
    ∃ L : V →L[ℝ] Matrix2, ∀ x, L x = matrixRead x := by
  let R := ASDAdjoint.AdjointFiber.endInclusion ASDSectors.SU2Model
  let entry := fun (i j : Fin 2) (A : ASDAdjoint.EndModel) =>
    A (EuclideanSpace.basisFun (Fin 2) ℂ j) i
  let T : V →ₗ[ℝ] Matrix2 :=
    { toFun := matrixRead
      map_add' := by
        intro x y
        funext i j
        exact congrArg (entry i j) (map_add R x y)
      map_smul' := by
        intro r x
        funext i j
        exact congrArg (entry i j) (map_smul R r x) }
  exact ⟨T.toContinuousLinearMap, fun _ => rfl⟩

/-- Apply the product rule to the frame as an operator on the section.
The operator derivative is evaluated on the section value, while the
unchanged operator acts on the derivative of the section. -/
private theorem evaluated_section_derivative
    (P : E4 → V →L[ℝ] V) (s : E4 → V)
    (z v : E4)
    (hP : DifferentiableAt ℝ P z)
    (hs : DifferentiableAt ℝ s z) :
    DifferentiableAt ℝ (fun w => P w (s w)) z ∧
      fderiv ℝ (fun w => P w (s w)) z v =
        P z (fderiv ℝ s z v) + (fderiv ℝ P z v) (s z) := by
  have hprod : HasFDerivAt (fun w => P w (s w))
      ((P z).comp (fderiv ℝ s z) + (fderiv ℝ P z).flip (s z)) z :=
    hP.hasFDerivAt.clm_apply hs.hasFDerivAt
  refine ⟨hprod.differentiableAt, ?_⟩
  rw [hprod.fderiv]
  rfl

/-- The commutator in the frame derivative has the opposite order
from the one contributed by the shift in the reference row. -/
private theorem cancel_reference_shift
    (τ : V ≃ₗᵢ[ℝ] V) (r₁ shift y dy : V)
    (hcov : ∀ x y, τ (bracket x y) = bracket (τ x) (τ y)) :
    τ dy + bracket (τ y) shift + bracket (τ r₁ + shift) (τ y) =
      τ (dy + bracket r₁ y) := by
  obtain ⟨hinj, _, hadd, hbr, _⟩ :=
    the_original_adjoint_rows_read_the_same_unitary_matrix
  rw [map_add τ, hcov]
  apply hinj
  simp only [hadd, hbr, mul_add, add_mul]
  abel

/-- Use one reference for the section and all increments. The derivative
of the frame is prescribed on every fiber value at this point. -/
private theorem transported_section
    (P : E4 → V →L[ℝ] V) (τ : E4 → V ≃ₗᵢ[ℝ] V)
    (z v : E4) (r₁ shift : V)
    (heval : ∀ w y, P w y = τ w y)
    (hP : DifferentiableAt ℝ P z)
    (hshift : ∀ y, (fderiv ℝ P z v) y = bracket (τ z y) shift)
    (hcov : ∀ x y, τ z (bracket x y) = bracket (τ z x) (τ z y))
    (s : E4 → V) (hs : DifferentiableAt ℝ s z) :
    let h := fun w => τ w (s w)
    DifferentiableAt ℝ h z ∧
      fderiv ℝ h z v + bracket (τ z r₁ + shift) (h z) =
        τ z (fderiv ℝ s z v + bracket r₁ (s z)) := by
  intro h
  have hh : h = fun w => P w (s w) := by
    funext w
    exact (heval w (s w)).symm
  obtain ⟨hd, hv⟩ := evaluated_section_derivative P s z v hP hs
  rw [hh]
  refine ⟨hd, ?_⟩
  rw [hv, hshift, heval]
  change _ + bracket (τ z r₁ + shift) (P z (s z)) = _
  rw [heval]
  exact cancel_reference_shift (τ z) r₁ shift (s z) (fderiv ℝ s z v) hcov

/-- Reading the physical row commutes with the real velocity contraction.
The shift joins the transported reference before the increment is added. -/
private theorem physical_row_with_increment
    (τ : V ≃ₗᵢ[ℝ] V) (r₁ shift d b : V)
    (u : E4) (C : Fin 4 → V)
    (ha : (∑ j : Fin 4, u j • C j) = τ b + shift)
    (hb : b = r₁ + d) :
    (∑ j : Fin 4, u j • matrixRead (C j)) =
      matrixRead ((τ r₁ + shift) + τ d) := by
  obtain ⟨Q, hQ⟩ := matrix_reading_is_bounded
  have hsplit : (∑ j : Fin 4, u j • C j) = (τ r₁ + shift) + τ d := by
    rw [ha, hb, map_add, add_right_comm]
  calc
    (∑ j : Fin 4, u j • matrixRead (C j)) =
        ∑ j : Fin 4, u j • Q (C j) := by simp only [hQ]
    _ = Q (∑ j : Fin 4, u j • C j) := by simp only [map_sum, map_smul]
    _ = _ := by rw [hsplit, hQ]

theorem every_lifted_velocity_has_one_reference_for_all_smooth_section_derivatives_and_every_perturbed_matrix_row :
  ∀ (D : Set E4) (H G F : E4 → E4) (L : E4 ≃L[ℝ] E4) (t : ℝ) (c : E4)
    (φ : E4 → V ≃ₗᵢ[ℝ] V) (r : Fin 4 → E4 → V)
    (A B : ℕ → Fin 4 → E4 → V),
    let e := S4StereographicMetric.basis
    let T := fun u => (φ u).toContinuousLinearEquiv.toContinuousLinearMap
    let σ := fun z => φ (G z)
    let b := fun n z (v : E4) => ∑ j : Fin 4, v j • B n j z
    IsOpen D → ContDiffOn ℝ ∞ H D → ContDiffOn ℝ ∞ G D →
    (∀ z ∈ D, G z = L (L.symm c + t • H z)) →
    (∀ z ∈ D, F (G z) = z) →
    (∀ z ∈ D, ContDiffAt ℝ ∞ F (G z)) →
    (∀ z ∈ D, ContDiffAt ℝ ∞ T (G z)) →
    (∀ i, ContinuousOn (fun z => r i (G z)) D) →
    (∀ n i, ContinuousOn (fun z => A n i (H z)) D ∧ ContinuousOn (B n i) D) →
    (∀ᵐ z ∂(volume : Measure E4).restrict D,
      (∃ M : Matrix2, star M * M = 1 ∧ M * star M = 1 ∧
        ∀ y : V, matrixRead (σ z y) = M * matrixRead y * star M) ∧
      (∀ i y, (fderiv ℝ T (G z) (e i)) y = bracket (σ z y) (r i (G z))) ∧
      ∀ n j, A n j (H z) = t • ∑ i : Fin 4, (L (e j)) i •
        (σ z (∑ k : Fin 4, (fderiv ℝ F (G z) (e i)) k • B n k z) + r i (G z))) →
    ∀ z ∈ D, ∀ v : E4, ∀ (r₁ : V) (d : ℕ → V),
      (∀ n, b n z v = r₁ + d n) →
      ∃ r₀ : V,
        (∀ s : E4 → V, DifferentiableAt ℝ s z →
          let h := fun w => σ w (s w)
          DifferentiableAt ℝ h z ∧
          fderiv ℝ h z v + bracket r₀ (h z) = σ z (fderiv ℝ s z v + bracket r₁ (s z))) ∧
        ∀ n, (∑ j : Fin 4, (fderiv ℝ H z v) j • matrixRead (A n j (H z))) =
          matrixRead (r₀ + σ z (d n)) := by
  intro D H G F L t c φ r A B e T σ b ho hH hG haff hinv hF hT hr hAB hfull
    z hz v r₁ d hb
  let shift : V := ∑ i : Fin 4, (fderiv ℝ G z v) i • r i (G z)
  let P : E4 → V →L[ℝ] V := fun w => T (G w)
  have hP : DifferentiableAt ℝ P z :=
    ((hT z hz).comp z (hG.contDiffAt (ho.mem_nhds hz))).differentiableAt (by simp)
  obtain ⟨ha, hshift, hcov⟩ :=
    the_affine_rows_and_their_frame_derivative_hold_at_each_point_for_every_lifted_velocity_on_the_inverse_window
      D H G F L t c φ r A B ho hH hG haff hinv hF hT hr hAB hfull z hz v
  refine ⟨σ z r₁ + shift, ?_, ?_⟩
  · exact transported_section P σ z v r₁ shift (fun _ _ => rfl) hP hshift hcov
  · intro n
    exact physical_row_with_increment (σ z) r₁ shift (d n) (b n z v)
      (fderiv ℝ H z v) (fun j => A n j (H z)) (ha n) (hb n)

end KnotHolonomy.ProofExecution20261113.OriginalTheActualInverseShiftCarriesTheWholeReferenceDerivativeAndAllPhysicalPerturbationsAtOnce
