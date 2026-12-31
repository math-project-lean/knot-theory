import KnotHolonomy.ProofExecution20261113.OriginalASDNativeWeakEndTensorsHaveTheirFullAxisCoverLp
import KnotHolonomy.ProofExecution20261113.CFCMetricReadout
import KnotHolonomy.ProofExecution20261113.PhysicalTensorReadout
import KnotHolonomy.ProofExecution20261113.OriginalASDEndCoverHasItsActualNativeFrobeniusConnection
import KnotHolonomy.ProofExecution20261113.EndHigherCovariantJets
import KnotHolonomy.ProofExecution20261113.EndPositiveJetLimitRecovery
import KnotHolonomy.ProofExecution20261113.EndTensorBorelInverse
import KnotHolonomy.ProofExecution20261113.EndTensorBorelReadout
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import KnotHolonomy.ProofExecution20261113.AdjointTensorChartReadout
import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113 KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold Bundle ENNReal NNReal BigOperators InnerProductSpace Classical
set_option maxHeartbeats 890000000
set_option maxRecDepth 85000
set_option synthInstance.maxHeartbeats 3500000
set_option synthInstance.maxSize 6800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open EndPositiveJetLimitRecovery EndTensorBorelReadout EndTensorBorelInverse
open EndHigherCovariantJets

set_option maxHeartbeats 1450000000
set_option maxRecDepth 160000
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open scoped Matrix Matrix.Norms.Elementwise
open private frameEnd frameEnd_norm frameEnd_value from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeWeakEndTensorsHaveTheirFullAxisCoverLp

namespace KnotHolonomy.ProofExecution20261113.OriginalSmoothActingMatricesDetermineTheTruePreferredFrobeniusCoordinatesAtEveryPoint

theorem the_real_orthonormal_action_reads_the_inverse_frame_on_every_matrix_by_one_smooth_linear_map :
  let X := Model 4
    let F := ASDWeightedGauge.EndModel
    let b := standardEndBasis
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let opE := ASDAdjoint.FrobeniusEnd.toEnd SU2Model
    ∀ (O : Set X) (Y : Fin ASDWeightedGauge.endCoefficientDimension → X → Matrix2),
      (∀ j, ContDiffOn ℝ ∞ (Y j) O) →
      ∃ L : X → Matrix2 →L[ℝ] F, ContDiffOn ℝ ∞ L O ∧
        ∀ z ∈ O, ∀ (U : SU2Model ≃ₗᵢ[ℂ] SU2Model),
          (∀ j x, op (Y j z) (U x) = U (opE (b j) x)) →
          ∀ (m : Matrix2) (x : SU2Model), opE (L z m) x = U.symm (op m (U x)) := by
  intro X F b op opE O Y hY
  let T : Matrix2 →L[ℝ] F :=
    (((ASDAdjoint.FrobeniusEnd.operatorLinearEquiv SU2Model).symm.restrictScalars ℝ).toLinearMap.comp
      (op.toAlgEquiv.toLinearEquiv.restrictScalars ℝ).toLinearMap).toContinuousLinearMap
  let H : F →L[ℝ] (F →L[ℝ] ℝ) := innerSL ℝ
  let P : (F →L[ℝ] ℝ) →L[ℝ] (Matrix2 →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ Matrix2 F ℝ).flip T
  let D (j : Fin ASDWeightedGauge.endCoefficientDimension) :
      Matrix2 →L[ℝ] (Matrix2 →L[ℝ] F) :=
    ((ContinuousLinearMap.smulRightL ℝ Matrix2 F).flip (b j)).comp
      (P.comp (H.comp T))
  let L : X → Matrix2 →L[ℝ] F := fun z => ∑ j, D j (Y j z)
  refine ⟨L, ?_, ?_⟩
  · unfold L
    apply ContDiffOn.sum
    intro j _
    have hd : ContDiff ℝ ∞ (D j) :=
      ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Matrix2) (F := Matrix2 →L[ℝ] F) (D j)
    exact hd.comp_contDiffOn (hY j)
  intro z _ U hU m x
  let R : F →ₗᵢ[ℝ] F := ⟨frameEnd U.symm, frameEnd_norm U.symm⟩
  have hR (a : Matrix2) (v : SU2Model) :
      opE (R (T a)) v = U.symm (op a (U v)) := by
    change opE (frameEnd U.symm (T a)) v = _
    rw [frameEnd_value]
    rfl
  have hb (j : Fin ASDWeightedGauge.endCoefficientDimension) :
      R (T (Y j z)) = b j := by
    apply (ASDAdjoint.FrobeniusEnd.operatorEquiv SU2Model).injective
    apply ContinuousLinearMap.ext
    intro v
    change opE (R (T (Y j z))) v = opE (b j) v
    rw [hR, hU j v, U.symm_apply_apply]
  have hL : L z m = R (T m) := by
    unfold L
    rw [sum_apply]
    refine Eq.trans ?_ (b.sum_repr' (R (T m)))
    apply Finset.sum_congr rfl
    intro j _
    change inner ℝ (T (Y j z)) (T m) • b j = inner ℝ (b j) (R (T m)) • b j
    rw [← R.inner_map_map (T (Y j z)) (T m), hb]
  rw [hL]
  exact hR m x

end KnotHolonomy.ProofExecution20261113.OriginalSmoothActingMatricesDetermineTheTruePreferredFrobeniusCoordinatesAtEveryPoint
