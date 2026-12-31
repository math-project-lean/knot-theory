import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002LowRealizations
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeOperators
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherWeightOperators

noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDRegularSourcePRO002RealizationNormalizedFirstTensor
open OriginalASDRegularSourcePRO002RealizationFirstOrderBounds
open OriginalASDRegularSourcePRO002RealizationHigherFirstJetShift
open scoped Topology ContDiff Manifold ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

open private cutoffTensor from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenNativeCutoffHasItsActualTwoCompactCommutatorRows

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002NormalizedOrbifoldFirstTensor
universe u

/-- The normalized reference first tensor used in the same two-jet graph
also has the original full-axis orbifold lifts. Its values and original
native connection are the ones in the previously established scalar-product
formula; no completed target is selected to assert deck equivariance. -/
theorem same_regular_weight_keeps_the_actual_normalized_first_tensor_orbifold_smooth
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions)
    (isR : Bool → Prop)
    (hRegular : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions
      S isR) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (hWeight : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight)
      (hInverse : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q => (S.weight q)⁻¹)),
      (∀ q, 0 < S.weight q) →
      ∀ (b : ASDAdjoint.CovariantTensor S.bundle 1),
        CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel b →
        ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 1 b →
        ∃ (Tb Tn : ASDAdjoint.CovariantTensor S.bundle 2),
          CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel Tb ∧
          CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel Tn ∧
          ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 2 Tb ∧
          ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 2 Tn ∧
          (∀ q w, Tb q w = CovariantSobolev.jetAt ASDAdjoint.AdjointModel
            S.metricData.metric S.nativeAdjoint.val b 1 q w) ∧
          (∀ q w, Tn q w = (S.weight q)⁻¹ • CovariantSobolev.jetAt ASDAdjoint.AdjointModel
            S.metricData.metric S.nativeAdjoint.val (fun p => S.weight p • b p) 1 q w) ∧
          ∀ q, Tn q = Tb q +
            cutoffTensor ((S.weight q)⁻¹ • mfderiv (𝓡 4) 𝓘(ℝ,ℝ) S.weight q) (b q) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro hWeight hInverse hPositive b hb hOrb
  obtain ⟨Tb,Tn,hTb,hTn,hTbValue,hTnValue,hSum⟩ :=
    same_weight_has_the_actual_smooth_normalized_first_tensor
      S hGeom S.weight hWeight hInverse hPositive b hb
  let wb : ASDAdjoint.CovariantTensor S.bundle 1 := fun q => S.weight q • b q
  have hwb : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel wb :=
    actual_original_native_smooth_tensor_scalar_mul S 1 S.weight b hWeight hb
  obtain ⟨hWeightOrb,hInverseOrb⟩ :=
    same_regular_weight_and_reciprocal_are_original_orbifold_scalars S isR hRegular
  have hwbOrb : ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 1 wb :=
    actual_original_orbifold_smooth_tensor_scalar_mul
      S 1 S.weight hWeightOrb b hOrb
  let Jb := AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
    S.reference.val.val S.nativeAdjoint b hb 1
  let Jwb := AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
    S.reference.val.val S.nativeAdjoint wb hwb 1
  have hJbOrb : ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 2 Jb :=
    (same_actual_first_tensor_has_exact_shifted_native_jets S hGeom b hb hOrb).2.1
  have hJwbOrb : ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 2 Jwb :=
    (same_actual_first_tensor_has_exact_shifted_native_jets S hGeom wb hwb hwbOrb).2.1
  have hTbSame : Tb = Jb := by
    funext q
    apply ContinuousMultilinearMap.ext
    intro w
    exact (hTbValue q w).trans
      (congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value S.bundle S.adjoint
        S.metricData.metric S.reference.val.val S.nativeAdjoint b hb 1 q) w).symm
  have hTnSame : Tn = fun q => (S.weight q)⁻¹ • Jwb q := by
    funext q
    apply ContinuousMultilinearMap.ext
    intro w
    exact (hTnValue q w).trans
      (congrArg (fun a => (S.weight q)⁻¹ • a)
        (congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value S.bundle S.adjoint
          S.metricData.metric S.reference.val.val S.nativeAdjoint wb hwb 1 q) w).symm)
  have hTbOrb : ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 2 Tb := by
    rw [hTbSame]
    exact hJbOrb
  have hTnOrb : ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 2 Tn := by
    rw [hTnSame]
    exact actual_original_orbifold_smooth_tensor_scalar_mul
      S 2 (fun q => (S.weight q)⁻¹) hInverseOrb Jwb hJwbOrb
  exact ⟨Tb,Tn,hTb,hTn,hTbOrb,hTnOrb,hTbValue,hTnValue,hSum⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002NormalizedOrbifoldFirstTensor
