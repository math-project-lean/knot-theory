import KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3HasItsActualPhysicalWeightedNeumannInverse
import KnotHolonomy.ProofExecution20261113.AdjointUnitaryConjugation
import KnotHolonomy.Dots.Development.GaugeGeometry.GaugeCurvature

noncomputable section
open Set MeasureTheory Matrix
open scoped _root_.Topology ENNReal BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature

open KnotHolonomy.FullContracts20261013
open ASDSectors (SU2Model)
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (E4 V Gram metricTwoSquare)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open private conjugateLinearEquiv conjugate_norm from
  KnotHolonomy.ProofExecution20261113.AdjointUnitaryConjugation

abbrev matrixRead := ASDAdjoint.modelMatrix
abbrev bracket := OriginalASDDataToCoulombQuotient.originalModelCommutatorBilinear

def unitaryFrame (U : SU2) : SU2Model ≃ₗᵢ[ℂ] SU2Model := by
  let T : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
  have hU : (U : Matrix2) ∈ unitary Matrix2 := U.property.1
  refine Unitary.linearIsometryEquiv ⟨T (U : Matrix2), ?_⟩
  refine ⟨?_, ?_⟩
  · rw [← map_star, ← map_mul, Unitary.star_mul_self_of_mem hU, map_one]
  · rw [← map_star, ← map_mul, Unitary.mul_star_self_of_mem hU, map_one]

def actualAd (U : SU2) : V ≃ₗᵢ[ℝ] V :=
  { toLinearEquiv := conjugateLinearEquiv (unitaryFrame U)
    norm_map' := conjugate_norm (unitaryFrame U) }

def curvatureRow (A : Fin 4 → V) (J : Fin 4 → Fin 4 → V) (i j : Fin 4) : V :=
  J i j - J j i + bracket (A i) (A j)

def transformedValue (U : SU2) (A : V) (P : Matrix2) : Matrix2 :=
  (U : Matrix2) * matrixRead A * (((U⁻¹ : SU2) : Matrix2)) - P * (((U⁻¹ : SU2) : Matrix2))

def transformedDerivative (U : SU2) (A J : V) (Pₖ Pᵢ K : Matrix2) : Matrix2 :=
  let G := (U : Matrix2)
  let Q := (((U⁻¹ : SU2) : Matrix2))
  (Pₖ * matrixRead A + G * matrixRead J) * Q +
    (G * matrixRead A) * (-(Q * Pₖ * Q)) -
    (K * Q + Pᵢ * (-(Q * Pₖ * Q)))

def actualGaugeRows (U : SU2) (A : Fin 4 → V) (J : Fin 4 → Fin 4 → V)
    (P : Fin 4 → Matrix2) (K : Fin 4 → Fin 4 → Matrix2)
    (a : Fin 4 → V) (j : Fin 4 → Fin 4 → V) : Prop :=
  (∀ k i, K k i = K i k) ∧
  (∀ i, matrixRead (a i) = transformedValue U (A i) (P i)) ∧
  ∀ k i, matrixRead (j k i) = transformedDerivative U (A i) (J k i) (P k) (P i) (K k i)

def ExpectedActualAdjointMatrixRead : Prop :=
  Function.Injective matrixRead ∧
    (∀ (A B : V), matrixRead (A - B) = matrixRead A - matrixRead B) ∧
    (∀ (A B : V), matrixRead (A + B) = matrixRead A + matrixRead B) ∧
    (∀ (A B : V), matrixRead (bracket A B) = matrixRead A * matrixRead B - matrixRead B * matrixRead A) ∧
    ∀ (U : SU2) (A : V),
      matrixRead (actualAd U A) = (U : Matrix2) * matrixRead A * (↑(U⁻¹ : SU2) : Matrix2)

def ExpectedSameGaugeJetCurvatureCovariance : Prop :=
  ∀ (U : SU2) (A : Fin 4 → V) (J : Fin 4 → Fin 4 → V)
    (P : Fin 4 → Matrix2) (K : Fin 4 → Fin 4 → Matrix2)
    (a : Fin 4 → V) (j : Fin 4 → Fin 4 → V),
    actualGaugeRows U A J P K a j →
    ∀ i k, curvatureRow a j i k = actualAd U (curvatureRow A J i k)

def ExpectedSameGaugeCurvaturePreservesPhysicalNorms : Prop :=
  ∀ (μ : Measure E4) (U : E4 → SU2) (A a : E4 → Fin 4 → V)
    (J j : E4 → Fin 4 → Fin 4 → V) (P : E4 → Fin 4 → Matrix2)
    (K : E4 → Fin 4 → Fin 4 → Matrix2) (H : E4 → Gram),
    (∀ᵐ x ∂μ, actualGaugeRows (U x) (A x) (J x) (P x) (K x) (a x) (j x)) →
    let F := fun x => curvatureRow (A x) (J x)
    let f := fun x => curvatureRow (a x) (j x)
    (∀ i k, (fun x => f x i k) =ᵐ[μ] fun x => actualAd (U x) (F x i k)) ∧
    (fun x => metricTwoSquare (H x) (f x)) =ᵐ[μ] (fun x => metricTwoSquare (H x) (F x)) ∧
    (∀ p : ℝ≥0∞, eLpNorm (fun x => Real.sqrt (metricTwoSquare (H x) (f x))) p μ =
      eLpNorm (fun x => Real.sqrt (metricTwoSquare (H x) (F x))) p μ) ∧
    ∀ i k : Fin 4,
      AEStronglyMeasurable (fun x => f x i k) μ →
      AEStronglyMeasurable (fun x => F x i k) μ →
      ∀ p : ℝ≥0∞, eLpNorm (fun x => f x i k) p μ = eLpNorm (fun x => F x i k) p μ

private abbrev matrixOperator : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) :=
  Matrix.toEuclideanCLM

private theorem matrixOperator_injective : Function.Injective (fun M : Matrix2 => matrixOperator M) :=
  matrixOperator.injective

private theorem matrixOperator_read (A : V) :
    matrixOperator (matrixRead A) = ASDAdjoint.AdjointFiber.toEnd SU2Model A := by
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis.ext
  intro j
  apply WithLp.ofLp_injective 2
  funext i
  change (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (matrixRead A) ((EuclideanSpace.basisFun (Fin 2) ℂ) j)).ofLp i =
    matrixRead A i j
  rw [Matrix.ofLp_toEuclideanCLM, EuclideanSpace.basisFun_apply, PiLp.ofLp_single,
    Matrix.mulVec_single_one]
  rfl

private theorem matrix_inverse_left (U : SU2) :
    (↑(U⁻¹ : SU2) : Matrix2) * (U : Matrix2) = 1 := by
  change ((U⁻¹ * U : SU2) : Matrix2) = 1
  simp

private theorem matrix_inverse_right (U : SU2) :
    (U : Matrix2) * (↑(U⁻¹ : SU2) : Matrix2) = 1 := by
  change ((U * U⁻¹ : SU2) : Matrix2) = 1
  simp

private theorem unitaryFrame_inverse_apply (U : SU2) (x : SU2Model) :
    (unitaryFrame U).symm x = matrixOperator (↑(U⁻¹ : SU2) : Matrix2) x := by
  apply (unitaryFrame U).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  change x = (matrixOperator (U : Matrix2) * matrixOperator (↑(U⁻¹ : SU2) : Matrix2)) x
  rw [← map_mul, matrix_inverse_right, map_one]
  rfl

private theorem matrixRead_actualAd (U : SU2) (A : V) :
    matrixRead (actualAd U A) = (U : Matrix2) * matrixRead A * (↑(U⁻¹ : SU2) : Matrix2) := by
  apply matrixOperator_injective
  change matrixOperator (matrixRead (actualAd U A)) =
    matrixOperator ((U : Matrix2) * matrixRead A * (↑(U⁻¹ : SU2) : Matrix2))
  rw [matrixOperator_read, map_mul, map_mul, matrixOperator_read]
  apply ContinuousLinearMap.ext
  intro x
  change (unitaryFrame U) (ASDAdjoint.AdjointFiber.toEnd SU2Model A ((unitaryFrame U).symm x)) =
    matrixOperator (U : Matrix2)
      (ASDAdjoint.AdjointFiber.toEnd SU2Model A (matrixOperator (↑(U⁻¹ : SU2) : Matrix2) x))
  rw [unitaryFrame_inverse_apply]
  rfl

theorem the_original_adjoint_rows_read_the_same_unitary_matrix :
    ExpectedActualAdjointMatrixRead := by
  refine ⟨?_, ?_, ?_, ?_, matrixRead_actualAd⟩
  · intro A B h
    apply Subtype.ext
    change ASDAdjoint.AdjointFiber.toEnd SU2Model A = ASDAdjoint.AdjointFiber.toEnd SU2Model B
    simpa only [matrixOperator_read] using congrArg matrixOperator h
  · intro A B
    apply matrixOperator_injective
    simpa only [map_sub, matrixOperator_read] using
      (show ASDAdjoint.AdjointFiber.toEnd SU2Model (A - B) =
        ASDAdjoint.AdjointFiber.toEnd SU2Model A - ASDAdjoint.AdjointFiber.toEnd SU2Model B from rfl)
  · intro A B
    apply matrixOperator_injective
    simpa only [map_add, matrixOperator_read] using
      (show ASDAdjoint.AdjointFiber.toEnd SU2Model (A + B) =
        ASDAdjoint.AdjointFiber.toEnd SU2Model A + ASDAdjoint.AdjointFiber.toEnd SU2Model B from rfl)
  · intro A B
    apply matrixOperator_injective
    simpa only [map_sub, map_mul, matrixOperator_read] using
      (show ASDAdjoint.AdjointFiber.toEnd SU2Model (bracket A B) =
        ASDAdjoint.AdjointFiber.toEnd SU2Model A * ASDAdjoint.AdjointFiber.toEnd SU2Model B -
          ASDAdjoint.AdjointFiber.toEnd SU2Model B * ASDAdjoint.AdjointFiber.toEnd SU2Model A from rfl)

theorem the_same_actual_gauge_jet_has_its_conjugate_curvature :
    ExpectedSameGaugeJetCurvatureCovariance := by
  intro U A J P K a j hRows i k
  obtain ⟨hInjective, hSub, hAdd, hBracket, hConj⟩ :=
    the_original_adjoint_rows_read_the_same_unitary_matrix
  obtain ⟨hSym, hValue, hDerivative⟩ := hRows
  apply hInjective
  rw [hConj]
  simp only [curvatureRow, hSub, hAdd, hBracket, hValue, hDerivative,
    transformedValue, transformedDerivative]
  rw [hSym k i]
  exact KnotHolonomy.Dots.Development.GaugeGeometry.gauge_curvature_algebra
    (U : Matrix2) (↑(U⁻¹ : SU2) : Matrix2) (P i) (P k) (matrixRead (A i)) (matrixRead (A k))
    (matrixRead (J i k)) (matrixRead (J k i)) (K i k) (matrix_inverse_left U)

private theorem metricTwoSquare_conjugate (U : SU2) (H : Gram) (F : Fin 4 → Fin 4 → V) :
    metricTwoSquare H (fun i k => actualAd U (F i k)) = metricTwoSquare H F := by
  simp only [metricTwoSquare, LinearIsometryEquiv.inner_map_map]

theorem the_same_weak_gauge_curvature_preserves_its_physical_norms :
    ExpectedSameGaugeCurvaturePreservesPhysicalNorms := by
  intro μ U A a J j P K H hRows F f
  have hCov :
      ∀ᵐ x ∂μ, ∀ i k, f x i k = actualAd (U x) (F x i k) :=
    hRows.mono fun x hx =>
      the_same_actual_gauge_jet_has_its_conjugate_curvature
        (U x) (A x) (J x) (P x) (K x) (a x) (j x) hx
  have hPhysical : (fun x => metricTwoSquare (H x) (f x)) =ᵐ[μ]
      (fun x => metricTwoSquare (H x) (F x)) := by
    filter_upwards [hCov] with x hx
    have hf : f x = fun i k => actualAd (U x) (F x i k) := funext fun i => funext (hx i)
    rw [hf, metricTwoSquare_conjugate]
  refine ⟨fun i k => hCov.mono fun x hx => hx i k, hPhysical, ?_, ?_⟩
  · intro p
    exact eLpNorm_congr_ae (hPhysical.mono fun _ hx => congrArg Real.sqrt hx)
  · intro i k hf hF p
    apply eLpNorm_congr_norm_ae hf hF
    filter_upwards [hCov] with x hx
    rw [hx i k, LinearIsometryEquiv.norm_map]

#print axioms the_original_adjoint_rows_read_the_same_unitary_matrix
#print axioms the_same_actual_gauge_jet_has_its_conjugate_curvature
#print axioms the_same_weak_gauge_curvature_preserves_its_physical_norms

end KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
