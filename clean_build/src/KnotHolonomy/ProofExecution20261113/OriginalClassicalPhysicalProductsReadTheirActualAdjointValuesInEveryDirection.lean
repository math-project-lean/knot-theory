import KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge
import KnotHolonomy.ProofExecution20261113.OriginalRelativeCoulombOverlapKeepsItsActualLimit
import KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapWindowsShareTheirActualSubsequence
import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Tactic.NoncommRing
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ContDiff NNReal ENNReal BigOperators Matrix Matrix.Norms.Elementwise Pointwise
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 Ball V)
open OriginalCoulombOverlapHasItsActualRelativeGauge
open OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets (direction)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 15000000
open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (μ)
open OriginalH1GaugeHasItsActualWeakSecondJet (GaugeSecondJet weakMatrixSecond)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000000
open scoped BoundedContinuousFunction
open OriginalRelativeCoulombOverlapKeepsItsActualLimit
open OriginalCoulombOverlapWindowsShareTheirActualSubsequence
open OriginalGoodBallCoulombHasItsSameHolderFields (WholeWeakRow)
set_option maxHeartbeats 34000000
set_option maxRecDepth 18000
set_option maxHeartbeats 56000000
open OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra (the_actual_adjoint_matrix_read_has_its_skew_trace_projection)
set_option maxHeartbeats 47000000
open OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra (the_actual_su2_matrix_algebra_has_its_real_continuous_maps)
set_option maxHeartbeats 68000000
open OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra (firstDet actualSpecialUnitaryVelocity the_same_special_unitary_transformed_matrix_has_its_actual_adjoint_value)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (transformedValue)
set_option maxHeartbeats 74000000

namespace KnotHolonomy.ProofExecution20261113.OriginalClassicalPhysicalProductsReadTheirActualAdjointValuesInEveryDirection

private theorem derivative_of_right_unitary_identity
    (X : Set E4) (P : E4 → Matrix2)
    (hX : IsOpen X) (hP : ContDiffOn ℝ 1 P X)
    (hU : ∀ y ∈ X, P y ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (z : E4) (hz : z ∈ X) (v : E4) :
    fderiv ℝ P z v * star (P z) +
      P z * star (fderiv ℝ P z v) = 0 := by
  obtain ⟨mulR, starR, _, hmul, hstar, _, _⟩ :=
    the_actual_su2_matrix_algebra_has_its_real_continuous_maps
  let L : E4 → Matrix2 →L[ℝ] Matrix2 := fun y => mulR (P y)
  let Q : E4 → Matrix2 := fun y => starR (P y)
  let F : E4 → Matrix2 := fun y => L y (Q y)
  have hn : X ∈ 𝓝 z :=
    hX.mem_nhds hz
  have hlocal : F =ᶠ[𝓝 z] (fun _ => (1 : Matrix2)) := by
    filter_upwards [hn] with y hy
    change mulR (P y) (starR (P y)) = 1
    rw [hmul, hstar]
    have hunit : P y ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
      (Matrix.mem_specialUnitaryGroup_iff.mp (hU y hy)).1
    exact hunit.2
  -- Only the germ at z is used, since the constraint need not hold off X.
  have hzF : fderiv ℝ F z = 0 := by
    calc
      fderiv ℝ F z = fderiv ℝ (fun _ : E4 => (1 : Matrix2)) z :=
        hlocal.fderiv_eq
      _ = 0 := by rw [fderiv_const_apply]
  have hdP : DifferentiableAt ℝ P z :=
    (hP.differentiableOn_one z hz).differentiableAt hn
  let D := fderiv ℝ P z
  have hdL : HasFDerivAt L (mulR.comp D) z :=
    mulR.hasFDerivAt.comp z hdP.hasFDerivAt
  have hdQ : HasFDerivAt Q (starR.comp D) z :=
    starR.hasFDerivAt.comp z hdP.hasFDerivAt
  have hdF :
      HasFDerivAt F
        ((L z).comp (starR.comp D) +
          (mulR.comp D).flip (Q z)) z :=
    hdL.clm_apply hdQ
  have hright :
      ((L z).comp (starR.comp D)) v =
        P z * star (D v) := by
    change mulR (P z) (starR (D v)) = _
    rw [hmul, hstar]
  have hleft :
      ((mulR.comp D).flip (Q z)) v =
        D v * star (P z) := by
    change mulR (D v) (starR (P z)) = _
    rw [hmul, hstar]
  calc
    D v * star (P z) + P z * star (D v) =
        P z * star (D v) + D v * star (P z) := add_comm _ _
    _ = fderiv ℝ F z v := by
      rw [hdF.fderiv, _root_.add_apply, hright, hleft]
    _ = 0 := by simp only [hzF, _root_.zero_apply]

private theorem derivative_of_special_determinant_identity
    (X : Set E4) (P : E4 → Matrix2)
    (hX : IsOpen X) (hP : ContDiffOn ℝ 1 P X)
    (hU : ∀ y ∈ X, P y ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (z : E4) (hz : z ∈ X) (v : E4) :
    firstDet (P z) (fderiv ℝ P z v) = 0 := by
  obtain ⟨_, _, detPairR, _, _, hpair, hdiag⟩ :=
    the_actual_su2_matrix_algebra_has_its_real_continuous_maps
  let L : E4 → Matrix2 →L[ℝ] ℂ := fun y => detPairR (P y)
  let F : E4 → ℂ := fun y => L y (P y)
  have hn : X ∈ 𝓝 z :=
    hX.mem_nhds hz
  have hlocal : F =ᶠ[𝓝 z] (fun _ => (2 : ℂ)) := by
    filter_upwards [hn] with y hy
    have hdet : (P y).det = 1 :=
      (Matrix.mem_specialUnitaryGroup_iff.mp (hU y hy)).2
    change detPairR (P y) (P y) = 2
    rw [hdiag, hdet, mul_one]
  -- Only the germ at z is used, since the constraint need not hold off X.
  have hzF : fderiv ℝ F z = 0 := by
    calc
      fderiv ℝ F z = fderiv ℝ (fun _ : E4 => (2 : ℂ)) z :=
        hlocal.fderiv_eq
      _ = 0 := by rw [fderiv_const_apply]
  let D := fderiv ℝ P z
  have hdP : DifferentiableAt ℝ P z :=
    (hP.differentiableOn_one z hz).differentiableAt hn
  have hdL : HasFDerivAt L (detPairR.comp D) z :=
    detPairR.hasFDerivAt.comp z hdP.hasFDerivAt
  have hdF :
      HasFDerivAt F
        ((L z).comp D + (detPairR.comp D).flip (P z)) z :=
    hdL.clm_apply hdP.hasFDerivAt
  have hright :
      ((L z).comp D) v = firstDet (P z) (D v) :=
    hpair (P z) (D v)
  have hleft :
      ((detPairR.comp D).flip (P z)) v =
        firstDet (D v) (P z) :=
    hpair (D v) (P z)
  have hsymm :
      firstDet (D v) (P z) = firstDet (P z) (D v) := by
    unfold firstDet
    ring
  have htwice : (2 : ℂ) * firstDet (P z) (D v) = 0 := by
    calc
      (2 : ℂ) * firstDet (P z) (D v) =
          firstDet (P z) (D v) + firstDet (D v) (P z) := by
        rw [hsymm, two_mul]
      _ = fderiv ℝ F z v := by
        rw [hdF.fderiv, _root_.add_apply, hright, hleft]
      _ = 0 := by simp only [hzF, _root_.zero_apply]
  exact (mul_eq_zero.mp htwice).resolve_left (by norm_num)

private theorem original_row_is_continuous
    (X : Set E4) (A : E4 → V) (P : E4 → Matrix2)
    (hX : IsOpen X) (hA : ContinuousOn A X)
    (hP : ContDiffOn ℝ 1 P X) (v : E4) :
    ContinuousOn
      (fun z => (P z * matrixRead (A z) - fderiv ℝ P z v) * star (P z)) X := by
  obtain ⟨mulR, starR, _, hmul, hstar, _, _⟩ :=
    the_actual_su2_matrix_algebra_has_its_real_continuous_maps
  obtain ⟨read, _, hread, _, _, _⟩ :=
    the_actual_adjoint_matrix_read_has_its_skew_trace_projection
  have hmulOn :
      ∀ F H : E4 → Matrix2, ContinuousOn F X → ContinuousOn H X →
        ContinuousOn (fun z => F z * H z) X := by
    intro F H hF hH
    have hL : ContinuousOn (fun z => mulR (F z)) X :=
      mulR.continuous.comp_continuousOn hF
    have heq : (fun z => F z * H z) =
        (fun z => mulR (F z) (H z)) := by
      funext z
      exact (hmul (F z) (H z)).symm
    have heval : ContinuousOn (fun z => mulR (F z) (H z)) X :=
      hL.clm_apply hH
    rw [heq]
    exact heval
  have hA' : ContinuousOn (fun z => matrixRead (A z)) X := by
    have hfun : matrixRead = (fun a => read a) := by
      funext a
      exact (hread a).symm
    rw [hfun]
    exact read.continuous.comp_continuousOn hA
  have hQ : ContinuousOn (fun z => star (P z)) X := by
    have heq : (fun z => star (P z)) = (fun z => starR (P z)) := by
      funext z
      exact (hstar (P z)).symm
    rw [heq]
    exact starR.continuous.comp_continuousOn hP.continuousOn
  have hd : ContinuousOn (fderiv ℝ P) X :=
    hP.continuousOn_fderiv_of_isOpen hX le_rfl
  have hdv : ContinuousOn (fun z => fderiv ℝ P z v) X :=
    hd.clm_apply (continuousOn_const (c := v))
  have hPA : ContinuousOn (fun z => P z * matrixRead (A z)) X :=
    hmulOn P _ hP.continuousOn hA'
  have hdiff :
      ContinuousOn (fun z => P z * matrixRead (A z) - fderiv ℝ P z v) X :=
    hPA.sub hdv
  exact hmulOn
    (fun z => P z * matrixRead (A z) - fderiv ℝ P z v)
    (fun z => star (P z))
    hdiff hQ

private theorem projected_row_recovers_its_matrix
    (read : V →L[ℝ] Matrix2) (project : Matrix2 →L[ℝ] V)
    (hread : ∀ a, read a = matrixRead a)
    (hid : project.comp read = ContinuousLinearMap.id ℝ V)
    (U : SU2) (a : V) (D : Matrix2)
    (hD : actualSpecialUnitaryVelocity U D) :
    let M := ((U : Matrix2) * matrixRead a - D) * star (U : Matrix2)
    matrixRead (project M) = M := by
  intro M
  obtain ⟨b, hb, _⟩ :=
    the_same_special_unitary_transformed_matrix_has_its_actual_adjoint_value
      U a D hD
  have hinv :
      (((U⁻¹ : SU2) : Matrix2)) = star (U : Matrix2) := rfl
  have hvalue : transformedValue U a D = M := by
    unfold transformedValue
    rw [hinv]
    exact (sub_mul ((U : Matrix2) * matrixRead a) D
      (star (U : Matrix2))).symm
  have hreadb : read b = M :=
    (hread b).trans (hb.trans hvalue)
  have hproject : project M = b := by
    calc
      project M = project (read b) := congrArg project hreadb.symm
      _ = (project.comp read) b := rfl
      _ = (ContinuousLinearMap.id ℝ V) b := by rw [hid]
      _ = b := rfl
  rw [hproject]
  exact hb.trans hvalue

theorem every_classical_special_unitary_comparison_has_the_original_adjoint_transform_and_the_literal_directional_equation :
  ∀ (X : Set E4) (A : Fin 4 → E4 → V) (P : E4 → Matrix2),
    let e := S4StereographicMetric.basis
    let row := fun (U : E4 → Matrix2) (F : Fin 4 → E4 → V) (j : Fin 4) (z : E4) =>
      (U z * matrixRead (F j z) - fderiv ℝ U z (e j)) * star (U z)
    IsOpen X → (∀ j, ContinuousOn (A j) X) → ContDiffOn ℝ 1 P X →
    (∀ z ∈ X, P z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
    ∃ B : Fin 4 → E4 → V,
      (∀ j, ContinuousOn (B j) X) ∧
      ∀ j z, z ∈ X → matrixRead (B j z) = row P A j z ∧
        fderiv ℝ P z (e j) + matrixRead (B j z) * P z = P z * matrixRead (A j z) := by
  intro X A P e row hX hA hP hU
  obtain ⟨read, project, hread, _, hid, _⟩ :=
    the_actual_adjoint_matrix_read_has_its_skew_trace_projection
  let B : Fin 4 → E4 → V := fun j z => project (row P A j z)
  have hcontinuous : ∀ j, ContinuousOn (B j) X := by
    intro j
    have hrow : ContinuousOn (row P A j) X :=
      original_row_is_continuous X (A j) P hX (hA j) hP (e j)
    have hcomp : ContinuousOn (project ∘ row P A j) X :=
      project.continuous.comp_continuousOn hrow
    exact hcomp
  refine ⟨B, hcontinuous, ?_⟩
  intro j z hz
  let U : SU2 := ⟨P z, hU z hz⟩
  let D := fderiv ℝ P z (e j)
  have hskew :
      D * star (P z) + P z * star D = 0 :=
    derivative_of_right_unitary_identity X P hX hP hU z hz (e j)
  have hdet :
      firstDet (P z) D = 0 :=
    derivative_of_special_determinant_identity X P hX hP hU z hz (e j)
  have hvelocity : actualSpecialUnitaryVelocity U D := by
    constructor
    · exact hskew
    · exact hdet
  have hmatrix : matrixRead (B j z) = row P A j z :=
    projected_row_recovers_its_matrix read project hread hid U (A j z) D hvelocity
  have hunit : P z ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    (Matrix.mem_specialUnitaryGroup_iff.mp (hU z hz)).1
  have hleft : star (P z) * P z = 1 := hunit.1
  -- Multiply by P on the right. This uses the other unitary identity.
  have hcancel :
      row P A j z * P z = P z * matrixRead (A j z) - D := by
    let M := P z * matrixRead (A j z) - D
    have hrow : row P A j z = M * star (P z) := rfl
    calc
      row P A j z * P z = M * star (P z) * P z :=
        congrArg (fun T : Matrix2 => T * P z) hrow
      _ = M * (star (P z) * P z) :=
        mul_assoc M (star (P z)) (P z)
      _ = M * 1 := by rw [hleft]
      _ = M := mul_one _
  refine ⟨hmatrix, ?_⟩
  calc
    D + matrixRead (B j z) * P z =
        D + row P A j z * P z := by rw [hmatrix]
    _ = D + (P z * matrixRead (A j z) - D) :=
      congrArg (fun T : Matrix2 => D + T) hcancel
    _ = P z * matrixRead (A j z) := by
      rw [add_comm, sub_add_cancel]

end KnotHolonomy.ProofExecution20261113.OriginalClassicalPhysicalProductsReadTheirActualAdjointValuesInEveryDirection
