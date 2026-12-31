import KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge
import KnotHolonomy.ProofExecution20261113.OriginalASDOrbifoldOverlapCarriesItsActualFullEndTransition
import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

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
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 24000000
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket the_original_adjoint_rows_read_the_same_unitary_matrix)
open ASDSectors (SU2Model)
private abbrev actualMatrixOperatorGroup : NormedAddCommGroup (Matrix2 →L[ℝ] Matrix2) :=
  ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] actualMatrixOperatorGroup

namespace KnotHolonomy.ProofExecution20261113.OriginalSmoothAdjointFramesSupplyTheActualMatrixTransportAndItsDerivative

open private matrixOperator matrixOperator_read from
  KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
open private pack realSkew imaginarySkew pack_identity extendCLM extendCLM_pack extendCLM_smooth from
  KnotHolonomy.ProofExecution20261113.OriginalASDOrbifoldOverlapCarriesItsActualFullEndTransition
open private identityEnd op_identity from
  KnotHolonomy.ProofExecution20261113.OriginalASDEndFrobeniusHasItsSmoothEquivariantSU2Retraction

private abbrev Model := ASDWeightedGauge.EndModel

private def asEnd : Matrix2 ≃ₗ[ℂ] Model :=
  matrixOperator.toAlgEquiv.toLinearEquiv.trans
    (ASDAdjoint.FrobeniusEnd.operatorEquiv SU2Model).symm.toLinearEquiv

private def intoEnd : Matrix2 →L[ℝ] Model :=
  (asEnd.toLinearMap.restrictScalars ℝ).toContinuousLinearMap

private def fromEnd : Model →L[ℝ] Matrix2 :=
  (asEnd.symm.toLinearMap.restrictScalars ℝ).toContinuousLinearMap

private def assemble (c : ℂ) (a b : V) : Matrix2 :=
  c • (1 : Matrix2) + matrixRead a + Complex.I • matrixRead b

private theorem read_in_end (a : V) :
    asEnd (matrixRead a) = (a.val : Model) := by
  apply (ASDAdjoint.FrobeniusEnd.operatorEquiv SU2Model).injective
  change matrixOperator (matrixRead a) = ASDAdjoint.AdjointFiber.toEnd SU2Model a
  exact matrixOperator_read a

private theorem assemble_in_end (c : ℂ) (a b : V) :
    asEnd (assemble c a b) = pack c a b := by
  have h1 : asEnd 1 = identityEnd := by
    apply (ASDAdjoint.FrobeniusEnd.operatorEquiv SU2Model).injective
    change matrixOperator 1 = _
    rw [map_one]
    exact op_identity.symm
  unfold assemble pack
  rw [map_add, map_add, map_smul, map_smul, h1, read_in_end, read_in_end]

private theorem all_matrices_assemble (D : Matrix2) :
    ∃ (c : ℂ) (a b : V), D = assemble c a b := by
  refine ⟨ASDAdjoint.FrobeniusEnd.trace SU2Model (asEnd D) / 2,
    realSkew (asEnd D), imaginarySkew (asEnd D), ?_⟩
  apply asEnd.injective
  rw [assemble_in_end]
  exact (pack_identity (asEnd D)).symm

private def transport (F : V →L[ℝ] V) : Matrix2 →L[ℝ] Matrix2 :=
  fromEnd.comp ((extendCLM F).comp intoEnd)

private theorem transport_assemble (F : V →L[ℝ] V) (c : ℂ) (a b : V) :
    transport F (assemble c a b) = assemble c (F a) (F b) := by
  change asEnd.symm (extendCLM F (asEnd (assemble c a b))) = _
  rw [assemble_in_end, extendCLM_pack, ← assemble_in_end, LinearEquiv.symm_apply_apply]

private def readLinear : V →L[ℝ] Matrix2 :=
  fromEnd.comp (ASDAdjoint.adjointSubmodule SU2Model).subtypeL

private theorem differentiate_assemble
    (T : E4 → Matrix2 →L[ℝ] Matrix2) (F : E4 → V →L[ℝ] V)
    (x u : E4) (hT : DifferentiableAt ℝ T x) (hF : DifferentiableAt ℝ F x)
    (c : ℂ) (a b : V)
    (h : ∀ y, T y (assemble c a b) = assemble c (F y a) (F y b)) :
    fderiv ℝ T x u (assemble c a b) =
      matrixRead (fderiv ℝ F x u a) + Complex.I • matrixRead (fderiv ℝ F x u b) := by
  have hread (z : V) : readLinear z = matrixRead z := by
    change asEnd.symm (z.val : Model) = _
    rw [← read_in_end, LinearEquiv.symm_apply_apply]
  let L := fun z : V => readLinear.comp (ContinuousLinearMap.apply ℝ V z)
  let ev := ContinuousLinearMap.apply ℝ Matrix2 (assemble c a b)
  have hleft : HasFDerivAt (fun y => T y (assemble c a b))
      (ev.comp (fderiv ℝ T x)) x :=
    ev.hasFDerivAt.comp x hT.hasFDerivAt
  have hd (z : V) : HasFDerivAt (fun y => matrixRead (F y z))
      ((L z).comp (fderiv ℝ F x)) x := by
    have he : (fun y => matrixRead (F y z)) = (L z) ∘ F := by
      funext y
      exact (hread (F y z)).symm
    rw [he]
    exact (L z).hasFDerivAt.comp x hF.hasFDerivAt
  have hright := ((hasFDerivAt_const (𝕜 := ℝ) (c • (1 : Matrix2)) x).add
    (hd a)).add ((hd b).const_smul Complex.I)
  rw [show (fun y => T y (assemble c a b)) =
    (fun y => assemble c (F y a) (F y b)) from funext h] at hleft
  have heq := hleft.unique hright
  have hu := DFunLike.congr_fun heq u
  change fderiv ℝ T x u (assemble c a b) =
    0 + readLinear (fderiv ℝ F x u a) + Complex.I • readLinear (fderiv ℝ F x u b) at hu
  rw [zero_add, hread, hread] at hu
  exact hu


theorem a_smooth_adjoint_frame_extends_to_all_complex_matrices_with_the_same_differentiated_commutator :
  ∀ (W : Set E4) (τ : E4 → V ≃ₗᵢ[ℝ] V),
    let F := fun x => (τ x).toContinuousLinearEquiv.toContinuousLinearMap
    let pack := fun (c : ℂ) (a b : V) =>
      c • (1 : Matrix2) + matrixRead a + Complex.I • matrixRead b
    IsOpen W → ContDiffOn ℝ ∞ F W →
    (∀ D : Matrix2, ∃ (c : ℂ) (a b : V), D = pack c a b) ∧
    ∃ T : E4 → Matrix2 →L[ℝ] Matrix2, ContDiffOn ℝ ∞ T W ∧
      (∀ x (a : V), T x (matrixRead a) = matrixRead (τ x a)) ∧
      (∀ x (c : ℂ) (a b : V), T x (pack c a b) = pack c (τ x a) (τ x b)) ∧
      ∀ x ∈ W, ∀ (u : E4) (r : V),
        (∀ a : V, (fderiv ℝ F x u) a = bracket (τ x a) r) →
        ∀ D : Matrix2, (fderiv ℝ T x u) D =
          T x D * matrixRead r - matrixRead r * T x D := by
  intro W τ F packM hW hF
  let T : E4 → Matrix2 →L[ℝ] Matrix2 := fun y => transport (F y)
  have hT : ContDiffOn ℝ ∞ T W := by
    have hmid : ContDiffOn ℝ ∞ (fun y => extendCLM (F y)) W :=
      extendCLM_smooth.comp_contDiffOn hF
    have hpre : ContDiffOn ℝ ∞ (fun _ : E4 => intoEnd) W := contDiffOn_const
    have hpost : ContDiffOn ℝ ∞ (fun _ : E4 => fromEnd) W := contDiffOn_const
    exact hpost.clm_comp (hmid.clm_comp hpre)
  have hpack (y : E4) (c : ℂ) (a b : V) :
      T y (assemble c a b) = assemble c (F y a) (F y b) :=
    transport_assemble (F y) c a b
  refine ⟨all_matrices_assemble, T, hT, ?_, hpack, ?_⟩
  · intro y a
    have hzero : matrixRead 0 = 0 := by
      have hsub := the_original_adjoint_rows_read_the_same_unitary_matrix.2.1 a a
      simpa only [sub_self] using hsub
    have h := hpack y 0 a 0
    simp only [assemble, zero_smul, zero_add, map_zero, hzero, smul_zero, add_zero] at h
    exact h
  · intro x hx u r hbr D
    obtain ⟨c, a, b, rfl⟩ := all_matrices_assemble D
    have hTx : DifferentiableAt ℝ T x :=
      (hT.differentiableOn (by simp) x hx).differentiableAt (hW.mem_nhds hx)
    have hFx : DifferentiableAt ℝ F x :=
      (hF.differentiableOn (by simp) x hx).differentiableAt (hW.mem_nhds hx)
    have hmat := the_original_adjoint_rows_read_the_same_unitary_matrix.2.2.2.1
    rw [differentiate_assemble T F x u hTx hFx c a b (fun y => hpack y c a b),
      hpack, hbr, hbr, hmat, hmat]
    change (matrixRead (τ x a) * matrixRead r - matrixRead r * matrixRead (τ x a)) +
      Complex.I • (matrixRead (τ x b) * matrixRead r - matrixRead r * matrixRead (τ x b)) =
      assemble c (τ x a) (τ x b) * matrixRead r -
        matrixRead r * assemble c (τ x a) (τ x b)
    simp only [assemble, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
      one_mul, mul_one, smul_sub]
    abel

end KnotHolonomy.ProofExecution20261113.OriginalSmoothAdjointFramesSupplyTheActualMatrixTransportAndItsDerivative
