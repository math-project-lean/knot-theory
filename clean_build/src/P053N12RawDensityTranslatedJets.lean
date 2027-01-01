import P053N12RawDensityUniformJets
import P053N12RawDensityGlobalCutoff

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P036OriginalTargetDensity
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261020.NativeEndReferenceCalculus
open KnotHolonomy.ContractRevision20261020.NativeEndPhysicalInverse
open KnotHolonomy.ContractRevision20261020.NativeEndParameterMetricTranslation
open KnotHolonomy.ContractRevision20261020.NativeEndTranslationSlabs
open KnotHolonomy.ContractRevision20261030.ActualAmbientEndTail
open KnotHolonomy.ContractRevision20261021.ScalarNativeJets
open KnotHolonomy.ContractRevision20261021.ScalarJetNormNaturality
open KnotHolonomy.ContractRevision20261021.ScalarJetAlgebra
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

/-- Invertibility follows from the actual preserved positive metric;
no new diffeomorphism or metric hypothesis is introduced. -/
theorem originalEndTranslation_mfderiv_invertible (hS : S.GeometryConditions)
    (side : Bool) (anchor : ↥(endSource side)) (c : ℝ) (hc : 0 ≤ c)
    (q : ASDGeometry.Complement S.completion)
    (hq : q.val ∈ actualEndOpen S.completion side)
    (ht : 1 < actualAttachedTime d q.val) :
    (mfderiv (𝓡 4) (𝓡 4)
      (nativePhysicalEndTranslation S.completion side anchor c hc) q).IsInvertible := by
  let D := mfderiv (𝓡 4) (𝓡 4)
    (nativePhysicalEndTranslation S.completion side anchor c hc) q
  have hinj : Function.Injective D := by
    intro a b hab
    apply sub_eq_zero.mp
    by_contra hn
    have hp := S.metricData.metric.positive q (a-b) hn
    have hm := originalEndTranslation_metric S hS side anchor c hc q hq ht (a-b) (a-b)
    have hz : D (a-b) = 0 := by rw [map_sub, hab, sub_self]
    change S.metricData.metric.tensor q (a-b) (a-b) =
      S.metricData.metric.tensor _ (D (a-b)) (D (a-b)) at hm
    rw [hz, map_zero] at hm
    linarith
  refine ⟨(LinearEquiv.ofBijective D.toLinearMap
    ⟨hinj, (LinearMap.injective_iff_surjective).mp hinj⟩).toContinuousLinearEquiv, ?_⟩
  rfl

theorem originalTimeCutoffScalar_translation_allJets (hS : S.GeometryConditions)
    (side : Bool) (anchor : ↥(endSource side)) (c : ℝ) (hc : 0 ≤ c)
    (R : ℝ) (j : ℕ) (q : ASDGeometry.Complement S.completion)
    (hq : q.val ∈ actualEndOpen S.completion side)
    (ht : 1 < actualAttachedTime d q.val) :
    scalarJetNorm S.metricData.metric (originalTimeCutoffScalar S R)
        (originalTimeCutoffScalar_smooth S R) j q =
      scalarJetNorm S.metricData.metric (originalTimeCutoffScalar S (R+c))
        (originalTimeCutoffScalar_smooth S (R+c)) j
        (nativePhysicalEndTranslation S.completion side anchor c hc q) := by
  let U : Set (ASDGeometry.Complement S.completion) :=
    Subtype.val ⁻¹' actualAmbientEndTail S.completion side
  have hU : IsOpen U :=
    (actualAmbientEndTail_isOpen S.completion side).preimage continuous_subtype_val
  have hdata (p : ASDGeometry.Complement S.completion) (hp : p ∈ U) :
      p.val ∈ actualEndOpen S.completion side ∧ 1 < actualAttachedTime d p.val := by
    rcases hp with ⟨z,hz,hzp⟩
    refine ⟨⟨z,hzp⟩, ?_⟩
    rw [← hzp, actualAttachedTime_openEnd_all]
    exact hz
  have hqU : q ∈ U := by
    rcases hq with ⟨z,hzq⟩
    refine ⟨z, ?_, hzq⟩
    rw [← hzq, actualAttachedTime_openEnd_all] at ht
    exact ht
  exact scalarJetNorm_pullback S.metricData.metric S.metricData.metric
    (nativePhysicalEndTranslation S.completion side anchor c hc) U hU
    (fun p hp => (nativePhysicalEndTranslation_contMDiffAt S.completion side anchor c hc
      p (hdata p hp).1).contMDiffWithinAt)
    (fun p hp => originalEndTranslation_mfderiv_invertible S hS side anchor c hc
      p (hdata p hp).1 (hdata p hp).2)
    (fun p hp v w => originalEndTranslation_metric S hS side anchor c hc
      p (hdata p hp).1 (hdata p hp).2 v w)
    (originalTimeCutoffScalar S R) (originalTimeCutoffScalar S (R+c))
    (originalTimeCutoffScalar_smooth S R) (originalTimeCutoffScalar_smooth S (R+c))
    (fun p hp => originalTimeCutoff_translation S side anchor c hc R p
      (hdata p hp).1 (hdata p hp).2) j q hqU

#print scalarJetNorm
#print axioms originalEndTranslation_mfderiv_invertible
#print axioms originalTimeCutoffScalar_translation_allJets
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P036OriginalTargetDensity
