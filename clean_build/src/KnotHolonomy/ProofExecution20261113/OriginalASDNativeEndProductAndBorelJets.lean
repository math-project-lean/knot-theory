import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedScalarGaugeQuotient
import KnotHolonomy.ProofExecution20261113.OriginalCompactCoulombInverseAlongItsActualCoefficientFamily
import KnotHolonomy.ProofExecution20261113.OriginalCompactCoulombOneFormForcingAndItsSameCorrection
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientScalarFirstOrder
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientGlobalSobolevBounds
import KnotHolonomy.ProofExecution20261113.OriginalASDSmoothAdjointAdditionHasTheActualInducedConnection
import KnotHolonomy.ProofExecution20261113.OriginalASDHigherExtendedScalarActionHasTheSameLiteralLowOperator
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedWeightJetCoefficientsHaveActualMeasuredMultipliers
import KnotHolonomy.ProofExecution20261113.OriginalASDCartanCutoffAndReferenceShellHaveTheirActualAllOrderSupport
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedReferenceCartanShellEntersEveryActualHighNativeDomain
import KnotHolonomy.ProofExecution20261113.GaugeZeroWeakStep

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 340000
set_option maxHeartbeats 17000000

open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.ProofExecution20261113 Module

open Filter Set MeasureTheory Manifold Bundle
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped Topology ContDiff Nat Manifold MeasureTheory

noncomputable section
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndProductAndBorelJets

section PhysicalWeakExponential

open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

universe u v

variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {angle : ℝ}
variable (S : ASDSetup.Raw.{u} disk ν angle)

private abbrev actualGaugeMap :=
  ASDWeightedGauge.gaugeMap S.bundle S.endGeometry S.atlas S.metricData.metric
    S.measure S.reference.val.val S.nativeEnd S.order

private abbrev actualIntertwining :=
  ASDWeightedGauge.Intertwines S.bundle S.endGeometry S.atlas S.metricData.metric
    S.measure S.order S.adjoint S.reference S.nativeAdjoint S.nativeEnd (fun _ => 1)

private abbrev actualPositiveJets :=
  ASDWeightedGauge.PositiveJetSpace S.measure S.order

private abbrev actualWeakJets := ASDWeightedGauge.WeakJets S.bundle S.order

private abbrev actualWeakJetRealization :=
  ASDWeightedGauge.WeakJetRealization S.bundle S.endGeometry S.metricData.metric
    S.measure S.reference.val.val S.nativeEnd S.order





/-- Native End coordinates multiply by the exact physical product. This
uses the same original Hermitian frame at each point of the overlap. -/
private theorem originalEndFrame_productValue :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let P := ASDGeometry.Complement S.completion
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedAddCommGroup (ASDWeightedGauge.EndFiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.FrobeniusEnd (S.bundle.Fiber q)))
    letI := S.endGeometry.fiberBundle
    letI := S.endGeometry.vectorBundle
    ∀ (a q : ASDGeometry.Complement S.completion)
      (hq : q ∈ (trivializationAt ASDWeightedGauge.EndModel
        (ASDWeightedGauge.EndFiber S.bundle) a).baseSet)
      (U V : ASDWeightedGauge.EndFiber S.bundle q),
      let F := (trivializationAt ASDWeightedGauge.EndModel
        (ASDWeightedGauge.EndFiber S.bundle) a).continuousLinearEquivAt ℝ q hq;
      ASDAdjoint.FrobeniusEnd.toEnd _ (F ((ASDAdjoint.FrobeniusEnd.toEnd _ U).comp
        (ASDAdjoint.FrobeniusEnd.toEnd _ V))) =
        (ASDAdjoint.FrobeniusEnd.toEnd _ (F U)).comp (ASDAdjoint.FrobeniusEnd.toEnd _ (F V)) := by
  dsimp only
  intro a q hq U V
  rw [S.endGeometry.frame_conjugation a q hq, S.endGeometry.frame_conjugation a q hq U,
    S.endGeometry.frame_conjugation a q hq V]
  apply ContinuousLinearMap.ext
  intro w
  simp only [ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    LinearIsometryEquiv.symm_apply_apply]

/-- The transition from the actual adjoint chart to the actual End chart
is conjugation by the two original fibre frames. No equality of the
independently chosen coordinate frames is used. -/
private theorem originalAdjointEndFrame_transitionValue :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let P := ASDGeometry.Complement S.completion
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedAddCommGroup (ASDWeightedGauge.EndFiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.FrobeniusEnd (S.bundle.Fiber q)))
    letI := S.endGeometry.fiberBundle
    letI := S.endGeometry.vectorBundle
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    ∀ (a b q : ASDGeometry.Complement S.completion)
      (hE : q ∈ (trivializationAt ASDWeightedGauge.EndModel
        (ASDWeightedGauge.EndFiber S.bundle) a).baseSet)
      (hJ : q ∈ (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) b).baseSet)
      (ξ : ASDAdjoint.Fiber S.bundle q),
      let endF := (trivializationAt ASDWeightedGauge.EndModel
        (ASDWeightedGauge.EndFiber S.bundle) a).continuousLinearEquivAt ℝ q hE;
      let adjF := (trivializationAt ASDAdjoint.AdjointModel
        (ASDAdjoint.Fiber S.bundle) b).continuousLinearEquivAt ℝ q hJ;
      let r := (S.adjoint.unitaryFrame b q hJ).symm.trans (S.endGeometry.unitaryFrame a q hE);
      ASDAdjoint.FrobeniusEnd.toEnd _ (endF ξ.val) =
        r.toContinuousLinearEquiv.toContinuousLinearMap.comp
          ((ASDAdjoint.AdjointFiber.toEnd _ (adjF ξ)).comp
            r.symm.toContinuousLinearEquiv.toContinuousLinearMap) := by
  dsimp only
  intro a b q hE hJ ξ
  rw [S.endGeometry.frame_conjugation a q hE, S.adjoint.frame_conjugation b q hJ,
    ASDAdjoint.conjugateInFrame]
  apply ContinuousLinearMap.ext
  intro w
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.symm_apply_apply, ASDAdjoint.AdjointFiber.toEnd]
/-- Leibniz on the same original End bundle. The proof evaluates all three
reference derivatives on one genuine smooth rank-two section. -/
private theorem originalNativeEndCovariantDerivative_product :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let P := ASDGeometry.Complement S.completion
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedAddCommGroup (ASDWeightedGauge.EndFiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.FrobeniusEnd (S.bundle.Fiber q)))
    letI := S.endGeometry.fiberBundle
    letI := S.endGeometry.vectorBundle
    letI := S.endGeometry.smoothBundle
    ∀ (U V : ASDWeightedGauge.EndSection S.bundle),
      ASDWeightedGauge.SmoothEndSection S.bundle S.endGeometry U →
      ASDWeightedGauge.SmoothEndSection S.bundle S.endGeometry V →
      let UV : ASDWeightedGauge.EndSection S.bundle := fun q =>
        (ASDAdjoint.FrobeniusEnd.toEnd _ (U q)).comp
          (ASDAdjoint.FrobeniusEnd.toEnd _ (V q));
      ASDWeightedGauge.SmoothEndSection S.bundle S.endGeometry UV →
      ∀ (q : ASDGeometry.Complement S.completion) (v : TangentSpace (𝓡 4) q),
        ASDAdjoint.FrobeniusEnd.toEnd _ (S.nativeEnd.val UV q v) =
          (ASDAdjoint.FrobeniusEnd.toEnd _ (S.nativeEnd.val U q v)).comp
            (ASDAdjoint.FrobeniusEnd.toEnd _ (V q)) +
          (ASDAdjoint.FrobeniusEnd.toEnd _ (U q)).comp
            (ASDAdjoint.FrobeniusEnd.toEnd _ (S.nativeEnd.val V q v)) := by
  dsimp only
  intro U V hU hV hUV q v
  apply ContinuousLinearMap.ext
  intro w
  obtain ⟨s, hs, hsw⟩ :=
    OriginalASDDataToCoulombQuotient.original_global_smooth_rank_two_section_with_value
      S.bundle q w
  let Vs := fun p => ASDAdjoint.FrobeniusEnd.toEnd _ (V p) (s p)
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.endGeometry.fiberBundle
  letI := S.endGeometry.vectorBundle
  letI := S.endGeometry.smoothBundle
  have hVs : ASDAdjoint.SmoothOriginalSection S.bundle Vs :=
    (S.endGeometry.inclusion_smooth.comp hV).clm_bundle_apply hs
  rw [← hsw]
  simp only [add_apply, ContinuousLinearMap.comp_apply]
  rw [S.nativeEnd.property.2 _ s hUV hs q v,
    S.nativeEnd.property.2 U Vs hU hVs q v,
    S.nativeEnd.property.2 V s hV hs q v]
  simp only [ContinuousLinearMap.comp_apply, Vs, map_sub]
  abel

/-- For the original adjoint subbundle the two covariant derivatives have
the identical physical End value on every smooth test vector. -/
private theorem originalNativeEndCovariantDerivative_adjointValue :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let P := ASDGeometry.Complement S.completion
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedAddCommGroup (ASDWeightedGauge.EndFiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.FrobeniusEnd (S.bundle.Fiber q)))
    letI := S.endGeometry.fiberBundle
    letI := S.endGeometry.vectorBundle
    letI := S.endGeometry.smoothBundle
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (ξ : ASDAdjoint.Section S.bundle),
      ASDAdjoint.SmoothSection S.bundle S.adjoint ξ →
      ASDWeightedGauge.SmoothEndSection S.bundle S.endGeometry (fun q => (ξ q).val) →
      ∀ (q : ASDGeometry.Complement S.completion) (v : TangentSpace (𝓡 4) q),
        ASDAdjoint.FrobeniusEnd.toEnd _
          (S.nativeEnd.val (fun p => (ξ p).val) q v) =
        ASDAdjoint.AdjointFiber.toEnd _ (S.nativeAdjoint.val ξ q v) := by
  dsimp only
  intro ξ hξ hEnd q v
  apply ContinuousLinearMap.ext
  intro w
  obtain ⟨s, hs, hsw⟩ :=
    OriginalASDDataToCoulombQuotient.original_global_smooth_rank_two_section_with_value
      S.bundle q w
  rw [← hsw, S.nativeEnd.property.2 _ s hEnd hs q v,
    S.nativeAdjoint.property.2 ξ s hξ hs q v]
  rfl
/-- Physical lift of the existing normalized scalar core with its unchanged
Cartan coefficient. The full-axis chart uses the given actual weight lift
and the original deck covariance of both summands. -/
private theorem originalWeightedScalarCartan_is_fullAxisSmooth :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let P := ASDGeometry.Complement S.completion
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedAddCommGroup (ASDWeightedGauge.EndFiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.FrobeniusEnd (S.bundle.Fiber q)))
    ∀ (T cR : ASDAdjoint.CovariantTensor S.bundle 0) (c : ℝ),
      ASDDomains.OrbifoldScalar S.bundle S.atlas S.weight →
      ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 0 T →
      ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 0 cR →
      ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 0
        (fun q => S.weight q • T q + c • cR q) := by
  dsimp only
  intro T cR c hφ hT hR s
  obtain ⟨w, hw, hwp, hwe⟩ := hφ s
  obtain ⟨f, hf, hfp, hfe⟩ := hT s
  obtain ⟨g, hg, hgp, hge⟩ := hR s
  refine ⟨fun z => w z • f z + c • g z, (hw.smul hf).add (hg.const_smul c), ?_, ?_⟩
  · intro z v
    simp only [hwp z, add_apply, smul_apply,
      map_add, map_smul, hfp, hgp]
  · intro k z hz v
    simp only [hwe k z hz, add_apply, smul_apply,
      map_add, map_smul, hfe k z hz v, hge k z hz v]

open private covariant_germ_zero zero_iterated_step scalar_first_field_value from
  KnotHolonomy.ProofExecution20261113.OriginalASDCartanCutoffAndReferenceShellHaveTheirActualAllOrderSupport

set_option maxHeartbeats 2100000 in
set_option synthInstance.maxHeartbeats 110000 in
/-- The supplied smooth Cartan cutoff has its literal positive-jet support in the actual compact body. -/
private theorem originalCutoffCartan_has_compact_positiveJets :
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let ad := ASDAdjoint.AdjointModel;

  let cyl := UnitS3 × Completion.PositiveTime;
  let em := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let off := fun e z => em e z ∉ Set.range (Completion.surfaceMap disk);
  ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
    (∀ e, IsOpen (region e)) → Disjoint (region false) (region true) →
    (∀ e q, q ∈ region e ↔ ∃ (z : cyl) (hz : off e z),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    (∀ e (z : cyl) (hz : off e z), 1 < z.2.val →
      readTime e (ASDGeometry.endPoint G e z hz) = z.2.val) →
    (∀ e, Continuous (readTime e)) →
    ∀ ζ : ASDAdjoint.CovariantTensor E 0,
      (∀ q ∈ region false, ‖ζ q 0‖ = 1 ∧
        ∀ v : TangentSpace (𝓡 4) q,
          CovariantSobolev.jetAt ad g Dref.val ζ 1 q (fun _ => v) = 0) →
      let cR : ASDAdjoint.CovariantTensor E 0 := fun q =>
        (@ite ℝ (q ∈ region false) (Classical.propDecidable _)
          (Real.smoothTransition (readTime false q - 2)) 0) • ζ q;
      CovariantSobolev.SmoothTensor ad cR →
      (∀ q : P, ‖cR q 0‖ ≤ 1) ∧
      ∀ q : P, q.val ∉ originalCompletionCompactBody disk 3 → ∀ (j : ℕ)
        (v : Fin (CovariantSobolev.tensorRank 0 (j+1)) → TangentSpace (𝓡 4) q),
        CovariantSobolev.jetAt ad g Dref.val cR (j+1) q v = 0 := by
  classical
  dsimp only
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let Dref := S.nativeAdjoint
  let ad := ASDAdjoint.AdjointModel
  intro region readTime hOpen hDisj hRegion hRead hReadCont ζ hζ hcR
  let cR : ASDAdjoint.CovariantTensor E 0 := fun q =>
    (@ite ℝ (q ∈ region false) (Classical.propDecidable _)
      (Real.smoothTransition (readTime false q - 2)) 0) • ζ q
  let O : Set P := (Subtype.val ⁻¹' (originalCompletionCompactBody disk 3))ᶜ
  have hO : IsOpen O :=
    ((original_completion_compact_body_isCompact disk 3).isClosed.preimage
      continuous_subtype_val).isOpen_compl
  let σ : ASDAdjoint.Section E := fun q => cR q 0
  let τ : ASDAdjoint.Section E := fun q => ζ q 0
  have hσ := OriginalASDDataToCoulombQuotient.original_smooth_scalar_tensor_section E J cR hcR
  have hOne (q : P) (hq : q ∈ region false) (ht : 3 < readTime false q) : cR q = ζ q := by
    dsimp only [cR]
    rw [ite_eq_left hq, Real.smoothTransition.one_of_one_le (by linarith), one_smul]
  have hZero (q : P) (hq : q ∈ region true) : cR q = 0 := by
    have hq' : q ∉ region false := fun h => Set.disjoint_left.mp hDisj h hq
    dsimp only [cR]
    rw [ite_eq_right hq']
    apply ContinuousMultilinearMap.ext
    intro x
    change (0 : ℝ) • ζ q x = 0
    exact zero_smul ℝ (ζ q x)
  have firstZero (q : P) (hq : q ∈ O) : Dref.val σ q = 0 := by
    obtain ⟨side, hqSide, hqTime⟩ :=
      OriginalASDDataToCoulombQuotient.original_two_end_regions_cover_outside_actual_compact_body
        G region readTime hRegion hRead 3 (by norm_num) q hq
    cases side with
    | false =>
      have hh := (hOpen false).mem_nhds hqSide
      have ht : ∀ᶠ y in 𝓝 q, 3 < readTime false y :=
        (hReadCont false).continuousAt.eventually (lt_mem_nhds hqTime)
      have he : ∀ᶠ y in 𝓝 q, σ y = τ y := by
        filter_upwards [hh, ht] with y hys hyt
        exact congrArg (fun T => T 0) (hOne y hys hyt)
      have hσQ := (hσ q).mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
      have hSt : (fun y : P => (⟨y, τ y⟩ : TotalSpace ad (ASDAdjoint.Fiber E))) =ᶠ[𝓝 q]
          (fun y : P => (⟨y, σ y⟩ : TotalSpace ad (ASDAdjoint.Fiber E))) := by
        filter_upwards [he] with y hy
        change σ y = τ y at hy
        exact congrArg (fun z => (⟨y,z⟩ : TotalSpace ad (ASDAdjoint.Fiber E))) hy.symm
      have hτQ := hσQ.congr_of_eventuallyEq hSt
      have hComp := Dref.val.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hσQ hτQ
        (Filter.univ_mem : Set.univ ∈ 𝓝 q) he
      rw [hComp]
      apply ContinuousLinearMap.ext
      intro v
      exact (OriginalASDDataToCoulombQuotient.original_adjoint_scalar_first_native_jet_value
        E J g Dref.val ζ q v).symm.trans ((hζ q hqSide).2 v)
    | true =>
      exact covariant_germ_zero Dref.val σ
        (Filter.eventually_of_mem ((hOpen true).mem_nhds hqSide) fun y hy =>
          by simp [σ, hZero y hy])
  have hAll (j : ℕ) :
      ∀ (X : Fin (CovariantSobolev.tensorRank 0 (j+1)) →
        CovariantSobolev.VectorField (n := 4) (M := P)) (q : P), q ∈ O →
        CovariantSobolev.iteratedCovariantJet ad g Dref.val cR (j+1) X q = 0 := by
    induction j with
    | zero =>
      intro X q hq
      rw [scalar_first_field_value g Dref.val cR X q, firstZero q hq, zero_apply]
    | succ j ih =>
      exact zero_iterated_step g Dref.val cR hO (j+1) ih
  refine ⟨?_, fun q hq j v => hAll j _ q hq⟩
  intro q
  by_cases hq : q ∈ region false
  · change ‖((if q ∈ region false then Real.smoothTransition (readTime false q - 2)
        else 0) • ζ q) 0‖ ≤ 1
    rw [ite_eq_left hq, ContinuousMultilinearMap.smul_apply, norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _),
      (hζ q hq).1, mul_one]
    exact Real.smoothTransition.le_one _
  · change ‖((if q ∈ region false then Real.smoothTransition (readTime false q - 2)
        else 0) • ζ q) 0‖ ≤ 1
    rw [ite_eq_right hq]
    change ‖(0 : ℝ) • ζ q 0‖ ≤ 1
    rw [zero_smul ℝ (ζ q 0), norm_zero]
    norm_num

/-- Use the actual compact full-axis cores on the same measured native Sobolev closure. -/
private theorem originalPhysicalCompactCoreSequence :
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions → S.BoundaryIsFlat →
  S.EndWeightConditions (fun e : Bool => e = false) →
  (∀ s : Completion.Surface disk, ∃ w : Model 4 → ℝ,
    let C := S.atlas.charts s;
    let U := ASDGeometry.uniformizingSource G ν C.chart;
    ContDiffOn ℝ ∞ w U ∧
    (∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart,
      w z.val = S.weight (ASDAdjoint.coverPoint ν C.chart z)) ∧
    (∀ (j : ℤ) (z : Model 4), z ∈ U → w (ASDAdjoint.deckCoordinates ν j z) = w z) ∧
    (∀ z ∈ U, 0 < w z)) →
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S
    (fun e : Bool => e = false) →
  let Adj := ASDAdjoint.Fiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := ad →L[ℝ] ad;
  let TanMap := Model 4 →L[ℝ] Model 4;
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad Adj a).symmL ℝ q))) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  let cyl := UnitS3 × Completion.PositiveTime;
  let em := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let off := fun e z => em e z ∉ Set.range (Completion.surfaceMap disk);
  ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
    (∀ e, IsOpen (region e)) → Disjoint (region false) (region true) →
    (∀ e q, q ∈ region e ↔ ∃ (z : cyl) (hz : off e z),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    (∀ e (z : cyl) (hz : off e z), 1 < z.2.val → readTime e (ASDGeometry.endPoint G e z hz) = z.2.val) →
    (∀ e q, readTime e q = actualCompletedHeight disk q.val) →
    (∀ e, Continuous (readTime e)) →
    (∀ e, ∃ z : cyl, off e z) →
    (∀ (e : Bool) (m : ℕ),
      let Am := em e '' {z : cyl | z.2.val ∈ Icc ((3 / 2 : ℝ)+m) (3+m)};
      let Bm := em e '' {z : cyl | z.2.val ∈ Ioo ((5 / 4 : ℝ)+m) (13/4+m)};
      IsCompact Am ∧ IsOpen Bm ∧ Am ⊆ Bm) →

  let Core := fun k => ASDDomains.OrbifoldCore E J S.atlas g S.measure Aref Dref 0 k;
  let Native := fun k => ASDDomains.Sobolev E J S.atlas g S.measure Aref Dref 0 k;
  let tensor := ASDAdjoint.CovariantTensor E 0;
  let physical := fun (a : tensor) q => S.weight q • a q;
  let coeff := fun (a : tensor) j =>
    CovariantSobolev.weightedJet ad g Dref.val ASDDomains.coefficientBasis (fun _ => 1) a j;
  ∀ (k : ℕ) (x : Native k), ∃ (u : ℕ → Core k) (height : ℕ → ℝ),
      Tendsto (fun n => ASDDomains.jetMap E J S.atlas g S.measure Aref Dref 0 k (u n))
        atTop (𝓝 x.val) ∧
      ∀ n, (∀ q : P, q.val ∉ originalCompletionCompactBody disk (height n) →
          (u n).val.val q = 0) ∧
        CovariantSobolev.SmoothTensor ad (physical (u n).val.val) ∧
        ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 (physical (u n).val.val) ∧
        ∀ j : ℕ, MemLp (coeff (physical (u n).val.val) j) ∞ S.measure := by
  dsimp only
  intro hGeom _hFlat _hWeight _hLift hRegular hAdj hTan region readTime
    hOpen hDisjoint hRegion _hRead hHeight hReadCont hNonempty hShells k x
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let Aref := S.reference.val.val
  let Dref := S.nativeAdjoint
  let μ := S.measure
  let P := ASDGeometry.Complement S.completion
  let U := AdjointCoreSubspace.sobolevSubmodule E J S.atlas g μ Aref Dref 0 k
  have hU : (U : Set (ASDDomains.JetSpace μ 0 k)) =
      ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 k :=
    AdjointCoreSubspace.sobolevSubmodule_carrier E J S.atlas g μ Aref Dref 0 k
  let x' : U := ⟨x.val, by
    change x.val ∈ (U : Set (ASDDomains.JetSpace μ 0 k))
    rw [hU]
    exact x.property⟩
  have hGood :=
    OriginalASDAmbientCompactNativeScalarCoresAreDenseWithBoundedPhysicalJets.the_actual_scalar_domain_has_dense_ambient_compact_cores_with_every_physical_jet_bounded
      S hGeom hAdj hTan region readTime (fun e : Bool => e = false)
      hOpen hDisjoint hRegion hHeight hReadCont hNonempty hShells hRegular k U hU
  obtain ⟨xs, hxs, hlim⟩ := mem_closure_iff_seq_limit.mp (hGood x')
  choose u height hu using hxs
  refine ⟨u, height, ?_, fun n => (hu n).2⟩
  have he : (fun n => ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 k (u n)) =
      fun n => (xs n).val := funext fun n => (hu n).1.symm
  rw [he]
  exact (continuous_subtype_val.tendsto x').comp hlim

open private noDirections scalarWord list_split_sum directionMap pack_directionMap from
  KnotHolonomy.ProofExecution20261113.OriginalASDWeightConjugatedConnectionDifferenceHasItsSameHigherClosedAction
open private OrderedSplit pack pack_zero splits leftDirections rightDirections parts from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeBracketHasExactAllOrderOrderedLeibniz

/-- The operator exponential is preserved by the continuous change of rank-two frame. -/
private theorem originalOperatorExponential_conj
    {𝕜 V W : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [CompleteSpace V]
    [NormedAddCommGroup W] [NormedSpace 𝕜 W] [CompleteSpace W]
    [NormedAlgebra ℚ (V →L[𝕜] V)] [Algebra ℚ (W →L[𝕜] W)]
    (F : V ≃L[𝕜] W) (D : V →L[𝕜] V) :
    F.conjContinuousAlgEquiv (NormedSpace.exp D) =
      NormedSpace.exp (F.conjContinuousAlgEquiv D) := by
  let L : (V →L[𝕜] V) →L[𝕜] (W →L[𝕜] W) :=
    (ContinuousLinearMap.compL 𝕜 W V W F.toContinuousLinearMap).comp
      ((ContinuousLinearMap.compL 𝕜 W V V).flip F.symm.toContinuousLinearMap)
  have hL : Continuous (F.conjContinuousAlgEquiv : (V →L[𝕜] V) → _) := by
    have hEq : (F.conjContinuousAlgEquiv : (V →L[𝕜] V) → _) = L := by
      funext M
      ext y
      rfl
    rw [hEq]
    exact L.continuous
  exact NormedSpace.map_exp F.conjContinuousAlgEquiv hL D

private theorem originalComplexExponential_restrictScalars
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [CompleteSpace V]
    [NormedAlgebra ℚ (V →L[ℂ] V)] [Algebra ℚ (V →L[ℝ] V)]
    (D : V →L[ℂ] V) :
    (NormedSpace.exp D).restrictScalars ℝ = NormedSpace.exp (D.restrictScalars ℝ) := by
  let R : (V →L[ℂ] V) →+* (V →L[ℝ] V) :=
    { toFun := ContinuousLinearMap.restrictScalars ℝ
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact NormedSpace.map_exp R (ContinuousLinearMap.continuous_restrictScalars ℝ) D

/-- On the original real Hom bundle the same exponential is smooth. Chart
compatibility follows from actual continuous conjugation on each fiber. -/
private theorem originalNativeHomExponential_smooth :
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let E := S.bundle;
  let V := E.Fiber;
  letI : ∀ q : P, NormedAddCommGroup (V q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber E q;
  letI : ∀ q : P, NormedSpace ℝ (V q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q;
  letI : ∀ q : P, CompleteSpace (V q) := fun q => ASDAdjoint.fiberCompleteSpace E q;
  let R := SU2Model →L[ℝ] SU2Model;
  let Hom := fun q => V q →L[ℝ] V q;
  ∀ D : ∀ q : P, Hom q,
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,R)) ∞ (fun q => (⟨q,D q⟩ : TotalSpace R Hom)) →
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,R)) ∞
      (fun q => (⟨q,NormedSpace.exp (D q)⟩ : TotalSpace R Hom)) := by
  dsimp only
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  let E := S.bundle
  let V := E.Fiber
  letI : ∀ q : P, NormedAddCommGroup (V q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
  letI : ∀ q : P, NormedSpace ℝ (V q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
  letI : ∀ q : P, CompleteSpace (V q) := fun q => ASDAdjoint.fiberCompleteSpace E q
  let R := SU2Model →L[ℝ] SU2Model
  let Hom := fun q => V q →L[ℝ] V q
  intro D hD q
  let e := trivializationAt SU2Model V q
  let Coeff := fun (T : ∀ x : P, Hom x) (x : P) =>
    ContinuousLinearMap.inCoordinates SU2Model V SU2Model V q x q x (T x)
  obtain ⟨_, h⟩ := (contMDiffAt_hom_bundle
    (fun x : P => (⟨x,D x⟩ : TotalSpace R Hom))).mp (hD q)
  have hExp : ContDiff ℝ ∞ (NormedSpace.exp : R → R) :=
    (show AnalyticOnNhd ℝ NormedSpace.exp univ from
      fun x _ => NormedSpace.exp_analytic x).contDiff
  have hModel : ContMDiffAt (𝓡 4) 𝓘(ℝ,R) ∞
      (fun x => NormedSpace.exp (Coeff D x)) q :=
    hExp.contMDiff.contMDiffAt.comp q h
  have hSame : Coeff (fun x => NormedSpace.exp (D x)) =ᶠ[𝓝 q]
      fun x => NormedSpace.exp (Coeff D x) := by
    have hq : q ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt SU2Model V q
    filter_upwards [e.open_baseSet.mem_nhds hq] with x hx
    let F := e.continuousLinearEquivAt ℝ x hx
    have hCoord (A : Hom x) :
        ContinuousLinearMap.inCoordinates SU2Model V SU2Model V q x q x A =
          F.conjContinuousAlgEquiv A :=
      ContinuousLinearMap.inCoordinates_eq hx hx
    change ContinuousLinearMap.inCoordinates SU2Model V SU2Model V q x q x
      (NormedSpace.exp (D x)) = NormedSpace.exp (ContinuousLinearMap.inCoordinates SU2Model V SU2Model V q x q x (D x))
    rw [hCoord, hCoord]
    letI : NormedAlgebra ℚ (V x →L[ℝ] V x) := NormedAlgebra.restrictScalars ℚ ℝ _
    letI : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℝ _
    exact originalOperatorExponential_conj F (D x)
  apply (contMDiffAt_hom_bundle
    (fun x : P => (⟨x,NormedSpace.exp (D x)⟩ : TotalSpace R Hom))).mpr
  exact ⟨contMDiffAt_id, hModel.congr_of_eventuallyEq hSame⟩

/-- Local recovery of the original End coefficient from the real Hom
coefficient uses a smooth left inverse of the actual inclusion near the point. -/
private theorem originalSmoothCoefficient_of_actual_inclusion
    {Q X Y : Type*} [TopologicalSpace Q] [ChartedSpace (Model 4) Q]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (q : Q) (A : Q → X →L[ℝ] Y) (B : Q → Y) (w : Q → X)
    (hA : ContMDiffAt (𝓡 4) 𝓘(ℝ,X →L[ℝ] Y) ∞ A q)
    (hB : ContMDiffAt (𝓡 4) 𝓘(ℝ,Y) ∞ B q)
    (hInj : Function.Injective (A q)) (hEq : B =ᶠ[𝓝 q] fun x => A x (w x)) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ,X) ∞ w q := by
  obtain ⟨g,hg⟩ := (A q).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hInj)
  let L := g.toContinuousLinearMap
  let M : Q → X →L[ℝ] X := fun x => L.comp (A x)
  have hMq : M q = ContinuousLinearMap.id ℝ X := by
    ext x
    exact congrArg (fun f : X →ₗ[ℝ] X => f x) hg
  have hInv : (M q).IsInvertible := by
    rw [hMq]
    exact ⟨ContinuousLinearEquiv.refl ℝ X, rfl⟩
  have hM : ContMDiffAt (𝓡 4) 𝓘(ℝ,X →L[ℝ] X) ∞ M q :=
    contMDiffAt_const.clm_comp hA
  have hInvSmooth : ContMDiffAt (𝓡 4) 𝓘(ℝ,X →L[ℝ] X) ∞ (fun x => (M x).inverse) q :=
    hInv.contDiffAt_map_inverse.contMDiffAt.comp q hM
  have hImage : ContMDiffAt (𝓡 4) 𝓘(ℝ,X) ∞ (fun x => L (B x)) q :=
    L.contDiff.contMDiff.contMDiffAt.comp q hB
  apply (hInvSmooth.clm_apply hImage).congr_of_eventuallyEq
  have hLocalInv := hM.continuousAt.eventually hInv.eventually_nhds
  filter_upwards [hEq,hLocalInv] with x hx hix
  rw [hx]
  exact (hix.inverse_apply_self (w x)).symm

/-- Recover actual Frobenius End smoothness from the same embedded real Hom
section. This uses the given End trivializations of the raw instance. -/
private theorem originalEnd_sectionSmooth_of_itsActualRealHom :
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let E := S.bundle;
  let V := E.Fiber;
  letI : ∀ q : P, NormedAddCommGroup (V q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber E q;
  letI : ∀ q : P, InnerProductSpace ℂ (V q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q;
  letI : ∀ q : P, NormedSpace ℝ (V q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (V q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower E q;
  letI : ∀ q : P, FiniteDimensional ℂ (V q) := fun q => ASDAdjoint.fiberFiniteDimensional E q;
  letI : ∀ q : P, CompleteSpace (V q) := fun q => ASDAdjoint.fiberCompleteSpace E q;
  let R := SU2Model →L[ℝ] SU2Model;
  let Hom := fun q => V q →L[ℝ] V q;
  ∀ U : ASDWeightedGauge.EndSection E,
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,R)) ∞
      (fun q => (⟨q,(ASDAdjoint.FrobeniusEnd.toEnd _ (U q)).restrictScalars ℝ⟩ : TotalSpace R Hom)) →
    ASDWeightedGauge.SmoothEndSection E S.endGeometry U := by
  dsimp only
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  let E := S.bundle
  let V := E.Fiber
  letI : ∀ q : P, NormedAddCommGroup (V q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
  letI : ∀ q : P, InnerProductSpace ℂ (V q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
  letI : ∀ q : P, NormedSpace ℝ (V q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (V q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
  letI : ∀ q : P, FiniteDimensional ℂ (V q) := fun q => ASDAdjoint.fiberFiniteDimensional E q
  letI : ∀ q : P, CompleteSpace (V q) := fun q => ASDAdjoint.fiberCompleteSpace E q
  let H := S.endGeometry
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  let X := ASDWeightedGauge.EndModel
  let Y := SU2Model →L[ℝ] SU2Model
  let T := ASDWeightedGauge.EndFiber E
  let R := fun q : P => V q →L[ℝ] V q
  let incl (x : P) : T x →L[ℝ] R x :=
    (ContinuousLinearMap.restrictScalarsL ℂ (V x) (V x) ℝ ℝ).comp
      ((ASDAdjoint.FrobeniusEnd.operatorEquiv (V x)).toContinuousLinearMap.restrictScalars ℝ)
  have hInclInj (x : P) : Function.Injective (incl x) :=
    (ContinuousLinearMap.isEmbedding_restrictScalars ℝ).injective.comp
      (ASDAdjoint.FrobeniusEnd.operatorEquiv (V x)).injective
  intro U hU q
  let e := trivializationAt X T q
  let f := trivializationAt Y R q
  let A (x : P) := (f.continuousLinearMapAt ℝ x).comp ((incl x).comp (e.symmL ℝ x))
  let u (x : P) := (e (⟨x,U x⟩ : TotalSpace X T)).2
  let b (x : P) := (f (⟨x,incl x (U x)⟩ : TotalSpace Y R)).2
  have hq : q ∈ e.baseSet := mem_baseSet_trivializationAt X T q
  have hq' : q ∈ f.baseSet := mem_baseSet_trivializationAt Y R q
  let basis := Module.finBasis ℝ X
  have col (i : Fin (Module.finrank ℝ X)) :
      ContMDiffAt (𝓡 4) 𝓘(ℝ,Y) ∞ (fun x => A x (basis i)) q := by
    have hQ : (q,basis i) ∈ e.target := by
      rw [e.target_eq]
      exact ⟨hq, mem_univ _⟩
    have hp : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,X)) ∞
        (fun x : P => (x,basis i)) q := contMDiffAt_id.prodMk contMDiffAt_const
    have hLift := (e.contMDiffOn_symm (IB := 𝓡 4) (n := (∞ : ℕ∞ω))).contMDiffAt
      (e.open_target.mem_nhds hQ)
    have hSection : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,X)) ∞
        (fun x => (⟨x,e.symmL ℝ x (basis i)⟩ : TotalSpace X T)) q := by
      apply (hLift.comp q hp).congr_of_eventuallyEq
      filter_upwards [e.open_baseSet.mem_nhds hq] with x hx
      rw [e.symmL_apply hx]
      exact e.mk_symm hx _
    have hI := S.endGeometry.inclusion_smooth.contMDiffAt.comp q hSection
    have hc := (contMDiffAt_totalSpace.mp hI).2
    apply hc.congr_of_eventuallyEq
    filter_upwards [f.open_baseSet.mem_nhds hq'] with x hx
    change f.continuousLinearMapAt ℝ x (incl x (e.symmL ℝ x (basis i))) = _
    exact f.continuousLinearMapAt_apply_of_mem ℝ hx _
  let L (i : Fin (Module.finrank ℝ X)) : Y →L[ℝ] (X →L[ℝ] Y) :=
    ContinuousLinearMap.smulRightL ℝ X Y (basis.coord i).toContinuousLinearMap
  have hColumn (i : Fin (Module.finrank ℝ X)) :
      ContMDiffAt (𝓡 4) 𝓘(ℝ,X →L[ℝ] Y) ∞ (fun x => L i (A x (basis i))) q := by
    let l := (basis.coord i).toContinuousLinearMap
    have hLin : IsLinearMap ℝ (fun w : Y => L i w) := (L i).toLinearMap.isLinear
    have hb : IsBoundedLinearMap ℝ (fun w : Y => L i w) := hLin.with_bound ‖l‖ fun w => by
      change ‖l.smulRight w‖ ≤ ‖l‖ * ‖w‖
      exact (l.norm_smulRight_apply w).le
    have hLi : ContDiff ℝ ∞ (fun w : Y => L i w) := hb.contDiff
    exact hLi.contMDiff.contMDiffAt.comp q (col i)
  have hSum (I : Finset (Fin (Module.finrank ℝ X))) :
      ContMDiffAt (𝓡 4) 𝓘(ℝ,X →L[ℝ] Y) ∞ (fun x => ∑ i ∈ I, L i (A x (basis i))) q := by
    classical
    induction I using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (contMDiffAt_const (c := (0 : X →L[ℝ] Y)))
    | insert i I hi ih =>
      apply ((hColumn i).add ih).congr_of_eventuallyEq
      exact Eventually.of_forall fun x => Finset.sum_insert hi
  have hA : ContMDiffAt (𝓡 4) 𝓘(ℝ,X →L[ℝ] Y) ∞ A q := by
    apply (hSum Finset.univ).congr_of_eventuallyEq
    exact Eventually.of_forall fun x => by
      symm
      apply ContinuousLinearMap.ext
      intro y
      rw [ContinuousLinearMap.sum_apply]
      change (∑ i, basis.repr y i • A x (basis i)) = A x y
      calc
        _ = ∑ i, A x (basis.repr y i • basis i) :=
          Finset.sum_congr rfl fun i _ => ((A x).map_smul (basis.repr y i) (basis i)).symm
        _ = A x (∑ i, basis.repr y i • basis i) := (map_sum _ _ _).symm
        _ = _ := by rw [basis.sum_repr]
  have hB : ContMDiffAt (𝓡 4) 𝓘(ℝ,Y) ∞ b q := (contMDiffAt_totalSpace.mp (hU q)).2
  have hInj : Function.Injective (A q) := by
    have hF : Function.Injective (f.continuousLinearMapAt ℝ q) :=
      fun a c h => by simpa only [f.symmL_continuousLinearMapAt hq'] using congrArg (f.symmL ℝ q) h
    have hE : Function.Injective (e.symmL ℝ q) :=
      fun a c h => by simpa only [e.continuousLinearMapAt_symmL hq] using congrArg (e.continuousLinearMapAt ℝ q) h
    exact hF.comp ((hInclInj q).comp hE)
  have hEq : b =ᶠ[𝓝 q] fun x => A x (u x) := by
    filter_upwards [e.open_baseSet.mem_nhds hq, f.open_baseSet.mem_nhds hq'] with x hx hx'
    change (f (⟨x,incl x (U x)⟩ : TotalSpace Y R)).2 =
      f.continuousLinearMapAt ℝ x (incl x (e.symmL ℝ x ((e (⟨x,U x⟩ : TotalSpace X T)).2)))
    rw [← e.continuousLinearMapAt_apply_of_mem ℝ hx (U x),
      e.symmL_continuousLinearMapAt hx, f.continuousLinearMapAt_apply_of_mem ℝ hx']
  exact contMDiffAt_totalSpace.mpr ⟨contMDiffAt_id,
    originalSmoothCoefficient_of_actual_inclusion q A b u hA hB hInj hEq⟩

/-- Composition is smooth in the original real Hom bundle. The two explicit
coordinate operators remain the literal physical composition. -/
private theorem originalNativeHomEndProduct_smooth :
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let E := S.bundle;
  let V := E.Fiber;
  letI : ∀ q : P, NormedAddCommGroup (V q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber E q;
  letI : ∀ q : P, NormedSpace ℝ (V q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q;
  letI : ∀ q : P, CompleteSpace (V q) := fun q => ASDAdjoint.fiberCompleteSpace E q;
  let R := SU2Model →L[ℝ] SU2Model;
  let Hom := fun q => V q →L[ℝ] V q;
  ∀ U V : ∀ q : P, Hom q,
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,R)) ∞ (fun q => (⟨q,U q⟩ : TotalSpace R Hom)) →
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,R)) ∞ (fun q => (⟨q,V q⟩ : TotalSpace R Hom)) →
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,R)) ∞
      (fun q => (⟨q,(U q).comp (V q)⟩ : TotalSpace R Hom)) := by
  dsimp only
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  let E := S.bundle
  let V := E.Fiber
  letI : ∀ q : P, NormedAddCommGroup (V q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
  letI : ∀ q : P, NormedSpace ℝ (V q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
  letI : ∀ q : P, CompleteSpace (V q) := fun q => ASDAdjoint.fiberCompleteSpace E q
  let R := SU2Model →L[ℝ] SU2Model
  let Hom := fun q => V q →L[ℝ] V q
  intro U T hU hT q
  let e := trivializationAt SU2Model V q
  let Coeff := fun (D : ∀ x : P, Hom x) (x : P) =>
    ContinuousLinearMap.inCoordinates SU2Model V SU2Model V q x q x (D x)
  obtain ⟨_, hUc⟩ := (contMDiffAt_hom_bundle
    (fun x : P => (⟨x,U x⟩ : TotalSpace R Hom))).mp (hU q)
  obtain ⟨_, hTc⟩ := (contMDiffAt_hom_bundle
    (fun x : P => (⟨x,T x⟩ : TotalSpace R Hom))).mp (hT q)
  have hLocal : ContMDiffAt (𝓡 4) 𝓘(ℝ,R) ∞ (fun x => (Coeff U x).comp (Coeff T x)) q :=
    hUc.clm_comp hTc
  have hEq : Coeff (fun x => (U x).comp (T x)) =ᶠ[𝓝 q]
      fun x => (Coeff U x).comp (Coeff T x) := by
    have hq : q ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
    filter_upwards [e.open_baseSet.mem_nhds hq] with x hx
    let F := e.continuousLinearEquivAt ℝ x hx
    have he (A : Hom x) : ContinuousLinearMap.inCoordinates SU2Model V SU2Model V q x q x A =
        F.conjContinuousAlgEquiv A := ContinuousLinearMap.inCoordinates_eq hx hx
    change ContinuousLinearMap.inCoordinates SU2Model V SU2Model V q x q x ((U x).comp (T x)) =
      (ContinuousLinearMap.inCoordinates SU2Model V SU2Model V q x q x (U x)).comp
        (ContinuousLinearMap.inCoordinates SU2Model V SU2Model V q x q x (T x))
    rw [he,he,he]
    exact map_mul F.conjContinuousAlgEquiv (U x) (T x)
  exact (contMDiffAt_hom_bundle
    (fun x : P => (⟨x,(U x).comp (T x)⟩ : TotalSpace R Hom))).mpr
      ⟨contMDiffAt_id, hLocal.congr_of_eventuallyEq hEq⟩

/-- Smooth End sections are closed under the literal original product. -/
private theorem originalSmoothEnd_product :
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let E := S.bundle;
  let V := E.Fiber;
  letI : ∀ q : P, NormedAddCommGroup (V q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber E q;
  letI : ∀ q : P, InnerProductSpace ℂ (V q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q;
  letI : ∀ q : P, NormedSpace ℝ (V q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (V q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower E q;
  letI : ∀ q : P, FiniteDimensional ℂ (V q) := fun q => ASDAdjoint.fiberFiniteDimensional E q;
  letI : ∀ q : P, CompleteSpace (V q) := fun q => ASDAdjoint.fiberCompleteSpace E q;
  let R := SU2Model →L[ℝ] SU2Model;
  let Hom := fun q => V q →L[ℝ] V q;
  ∀ U V : ASDWeightedGauge.EndSection E,
    ASDWeightedGauge.SmoothEndSection E S.endGeometry U →
    ASDWeightedGauge.SmoothEndSection E S.endGeometry V →
    ASDWeightedGauge.SmoothEndSection E S.endGeometry (fun q =>
      (ASDAdjoint.FrobeniusEnd.toEnd _ (U q)).comp (ASDAdjoint.FrobeniusEnd.toEnd _ (V q))) := by
  dsimp only
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  let E := S.bundle
  let V := E.Fiber
  letI : ∀ q : P, NormedAddCommGroup (V q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
  letI : ∀ q : P, InnerProductSpace ℂ (V q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
  letI : ∀ q : P, NormedSpace ℝ (V q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (V q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
  letI : ∀ q : P, FiniteDimensional ℂ (V q) := fun q => ASDAdjoint.fiberFiniteDimensional E q
  letI : ∀ q : P, CompleteSpace (V q) := fun q => ASDAdjoint.fiberCompleteSpace E q
  let H := S.endGeometry
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro U T hU hT
  apply originalEnd_sectionSmooth_of_itsActualRealHom S
  exact originalNativeHomEndProduct_smooth S _ _ (H.inclusion_smooth.comp hU)
    (H.inclusion_smooth.comp hT)

open private append_restrictions apply_append apply_cons update_append_left
  update_append_right blockProduct blockProduct_append block_leibniz_sub from
    KnotHolonomy.ProofExecution20261113.OriginalASDNativeBracketTensorHasItsLiteralFirstCovariantLeibnizRule

/-- Bounded original complex-operator composition, transported through its own
Frobenius metric representation before taking real tensor multilinearity. -/
private def originalEndMultiplication (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [FiniteDimensional ℂ X] [CompleteSpace X] :
    ASDAdjoint.FrobeniusEnd X →L[ℝ] ASDAdjoint.FrobeniusEnd X →L[ℝ] ASDAdjoint.FrobeniusEnd X :=
  let R := X →L[ℂ] X
  let F := ASDAdjoint.FrobeniusEnd X
  let E := ASDAdjoint.FrobeniusEnd.operatorEquiv X
  let M := (ContinuousLinearMap.mul ℂ R).bilinearComp E.toContinuousLinearMap E.toContinuousLinearMap
  ((ContinuousLinearMap.compL ℂ F R F E.symm.toContinuousLinearMap).comp M).bilinearRestrictScalars ℝ

/-- The same original native End multiplication obeys the exact first
ordered tensor Leibniz rule, including the Levi-Civita correction. -/
private theorem originalNativeEndTensorProduct_firstJet :
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let E := S.bundle;
  let V := E.Fiber;
  letI : ∀ q : P, NormedAddCommGroup (V q) := fun q => ASDSectors.FramedSU2Bundle.normedFiber E q;
  letI : ∀ q : P, InnerProductSpace ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q;
  letI : ∀ q : P, NormedSpace ℝ (V q) := fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.scalarTower E q;
  letI : ∀ q : P, FiniteDimensional ℂ (V q) := fun q => ASDAdjoint.fiberFiniteDimensional E q;
  letI : ∀ q : P, CompleteSpace (V q) := fun q => ASDAdjoint.fiberCompleteSpace E q;
  let H := S.endGeometry;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  let ad := ASDWeightedGauge.EndModel;
  let g := S.metricData.metric;
  let Dref := S.nativeEnd;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let Tensor := CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E);
  let Br := fun q : P => originalEndMultiplication (V q);
  ∀ (p r : ℕ) (a : Tensor p) (b : Tensor r),
    CovariantSobolev.SmoothTensor ad a → CovariantSobolev.SmoothTensor ad b →
    ∃ c : Tensor (p+r), CovariantSobolev.SmoothTensor ad c ∧
      (∀ (q : P) (v : Fin p → Tan q) (w : Fin r → Tan q),
        c q (Fin.append v w) = Br q (a q v) (b q w)) ∧
      ∀ (q : P) (t : Tan q) (v : Fin p → Tan q) (w : Fin r → Tan q),
        CovariantSobolev.jetAt ad g Dref.val c 1 q (Fin.cons t (Fin.append v w)) =
          Br q (CovariantSobolev.jetAt ad g Dref.val a 1 q (Fin.cons t v)) (b q w) +
          Br q (a q v) (CovariantSobolev.jetAt ad g Dref.val b 1 q (Fin.cons t w)) := by
  dsimp only
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  let E := S.bundle
  let V := E.Fiber
  letI : ∀ q : P, NormedAddCommGroup (V q) := fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
  letI : ∀ q : P, InnerProductSpace ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
  letI : ∀ q : P, NormedSpace ℝ (V q) := fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
  letI : ∀ q : P, FiniteDimensional ℂ (V q) := fun q => ASDAdjoint.fiberFiniteDimensional E q
  letI : ∀ q : P, CompleteSpace (V q) := fun q => ASDAdjoint.fiberCompleteSpace E q
  let H := S.endGeometry
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  let ad := ASDWeightedGauge.EndModel
  let g := S.metricData.metric
  let Dref := S.nativeEnd
  let Tan := TangentSpace (𝓡 4) (M := P)
  let Tensor := CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E)
  let Br := fun q : P => originalEndMultiplication (V q)
  intro p r a b ha hb
  let B := Br
  let c : Tensor (p+r) := fun q => blockProduct (p := p) (r := r) (B q) (a q) (b q)
  have hC (q : P) (v : Fin p → Tan q) (w : Fin r → Tan q) :
      c q (Fin.append v w) = Br q (a q v) (b q w) :=
    blockProduct_append (B q) (a q) (b q) v w
  let field := CovariantSobolev.VectorField (n := 4) (M := P)
  have hc : CovariantSobolev.SmoothTensor ad c := by
    apply (EndHigherCovariantJets.originalSmoothTensor_iff_local_evaluations E H c).mpr
    intro O hO Z hZ q hq
    let X : Fin p → field := fun i => Z (Fin.castAdd r i)
    let Y : Fin r → field := fun j => Z (Fin.natAdd p j)
    have hxy : Fin.append X Y = Z := append_restrictions Z
    let σ : ASDWeightedGauge.EndSection E := fun q => a q (fun i => X i q)
    let τ : ASDWeightedGauge.EndSection E := fun q => b q (fun j => Y j q)
    have hσ := EndHigherCovariantJets.tensorEvaluation_contMDiffOn E H a ha O hO X
      (fun i => hZ (Fin.castAdd r i))
    have hτ := EndHigherCovariantJets.tensorEvaluation_contMDiffOn E H b hb O hO Y
      (fun j => hZ (Fin.natAdd p j))
    obtain ⟨σg,hσg,hσeq⟩ := original_local_smooth_section_has_global_germ
      (F := ad) (V := ASDWeightedGauge.EndFiber E) O hO q hq σ hσ
    obtain ⟨τg,hτg,hτeq⟩ := original_local_smooth_section_has_global_germ
      (F := ad) (V := ASDWeightedGauge.EndFiber E) O hO q hq τ hτ
    have hSmooth := originalSmoothEnd_product S σg τg hσg hτg q
    apply ContMDiffAt.contMDiffWithinAt
    apply hSmooth.congr_of_eventuallyEq
    filter_upwards [hσeq,hτeq] with x hxσ hxτ
    apply congrArg (fun w : ASDWeightedGauge.EndFiber E x => (⟨x,w⟩ : TotalSpace ad (ASDWeightedGauge.EndFiber E)))
    change c x (fun i => Z i x) = Br x (σg x) (τg x)
    rw [hxσ,hxτ,← hxy, apply_append (fun V : field => V x)]
    exact hC x _ _
  refine ⟨c,hc,hC,?_⟩
  intro q t v w
  have hv (i : Fin p) := original_global_smooth_vector_field_with_value q (v i)
  have hw (j : Fin r) := original_global_smooth_vector_field_with_value q (w j)
  choose X hX hXq using hv
  choose Y hY hYq using hw
  obtain ⟨Z,hZ,hZq⟩ := original_global_smooth_vector_field_with_value q t
  let GloballySmooth (F : field) : Prop :=
    ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      (fun u => (⟨u,F u⟩ : TangentBundle (𝓡 4) P))
  have hXY (i : Fin (p+r)) : GloballySmooth (Fin.append X Y i) := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [Fin.append_left] using hX j
    · simpa only [Fin.append_right] using hY j
  have hXval : (fun i => X i q) = v := funext hXq
  have hYval : (fun j => Y j q) = w := funext hYq
  have hXYval : (fun i => Fin.append X Y i q) = Fin.append v w := by
    rw [apply_append (fun F : field => F q), hXval, hYval]
  have hFormula (k : ℕ) (T : Tensor k) (hT : CovariantSobolev.SmoothTensor ad T)
      (F : Fin k → field) (hF : ∀ i, GloballySmooth (F i)) :
      CovariantSobolev.jetAt ad g Dref.val T 1 q (Fin.cons t (fun i => F i q)) =
        Dref.val (fun u => T u (fun i => F i u)) q t -
          ∑ i : Fin k, T q (fun j =>
            Function.update F i (CovariantSobolev.leviCivitaFormula g (F i) Z) j q) := by
    let prepend := Fin.cons (α := fun _ : Fin (k+1) => field) Z F
    have hs (i : Fin (k+1)) : MDifferentiableAt (𝓡 4) (𝓡 4).tangent
        (fun u => (⟨u,prepend i u⟩ : TangentBundle (𝓡 4) P)) q := by
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [prepend, Fin.cons_zero] using (hZ q).mdifferentiableAt (by simp)
      · simpa only [prepend, Fin.cons_succ] using ((hF j) q).mdifferentiableAt (by simp)
    have hPoint : (fun i : Fin (k+1) => prepend i q) =
        Fin.cons t (fun j => F j q) :=
      (apply_cons (fun F : field => F q) Z F).trans
        (congrArg (fun z : Tan q =>
          Fin.cons (α := fun _ : Fin (k+1) => Tan q) z (fun j => F j q)) hZq)
    calc
      _ = EndHigherCovariantJets.endFirstTensor E H g Dref.val T hT q
          (fun i => prepend i q) := by
        exact (congrFun (EndHigherCovariantJets.endFirstTensor_full_value E H g Dref.val T hT q) _).symm.trans
          (congrArg (EndHigherCovariantJets.endFirstTensor E H g Dref.val T hT q) hPoint.symm)
      _ = CovariantSobolev.covariantStep ad g Dref.val k
          (fun Y u => T u (fun i => Y i u)) prepend q :=
        (EndHigherCovariantJets.covariantStep_eq_endFirstTensor E H g Dref.val T hT q _ hs).symm
      _ = _ := by simp only [CovariantSobolev.covariantStep, prepend, Fin.cons_zero, Fin.cons_succ, hZq]
  let Ac : ASDWeightedGauge.EndSection E := fun u => a u (fun i => X i u)
  let Bc : ASDWeightedGauge.EndSection E := fun u => b u (fun j => Y j u)
  let Cc : ASDWeightedGauge.EndSection E := fun u => c u (fun l => Fin.append X Y l u)
  have hSections : Cc = fun u => Br u (Ac u) (Bc u) := by
    funext u
    change c u (fun l => Fin.append X Y l u) = _
    exact (congrArg (c u) (apply_append (fun F : field => F u) X Y)).trans (hC u _ _)
  have hAc : ASDWeightedGauge.SmoothEndSection E H Ac := by
    change ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ad)) ∞
      (fun u => (⟨u, Ac u⟩ : TotalSpace ad (ASDWeightedGauge.EndFiber E)))
    exact contMDiffOn_univ.mp (EndHigherCovariantJets.tensorEvaluation_contMDiffOn E H a ha
      Set.univ isOpen_univ X (fun i => (hX i).contMDiffOn))
  have hBc : ASDWeightedGauge.SmoothEndSection E H Bc := by
    change ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ad)) ∞
      (fun u => (⟨u, Bc u⟩ : TotalSpace ad (ASDWeightedGauge.EndFiber E)))
    exact contMDiffOn_univ.mp (EndHigherCovariantJets.tensorEvaluation_contMDiffOn E H b hb
      Set.univ isOpen_univ Y (fun i => (hY i).contMDiffOn))
  have hInduced : Dref.val Cc q t = Br q (Dref.val Ac q t) (Bc q) +
      Br q (Ac q) (Dref.val Bc q t) := by
    rw [hSections]
    have hProd := originalSmoothEnd_product S Ac Bc hAc hBc
    exact originalNativeEndCovariantDerivative_product S Ac Bc hAc hBc hProd q t
  let corrA (i : Fin p) := a q (fun j =>
    Function.update X i (CovariantSobolev.leviCivitaFormula g (X i) Z) j q)
  let corrB (i : Fin r) := b q (fun j =>
    Function.update Y i (CovariantSobolev.leviCivitaFormula g (Y i) Z) j q)
  let corrC (i : Fin (p+r)) := c q (fun j =>
    Function.update (Fin.append X Y) i
      (CovariantSobolev.leviCivitaFormula g (Fin.append X Y i) Z) j q)
  have hCorrA (i : Fin p) : corrC (Fin.castAdd r i) = Br q (corrA i) (Bc q) := by
    change c q (fun j => Function.update (Fin.append X Y) (Fin.castAdd r i)
      (CovariantSobolev.leviCivitaFormula g (Fin.append X Y (Fin.castAdd r i)) Z) j q) = _
    rw [Fin.append_left, update_append_left, apply_append (fun F : field => F q)]
    exact hC q _ _
  have hCorrB (i : Fin r) : corrC (Fin.natAdd p i) = Br q (Ac q) (corrB i) := by
    change c q (fun j => Function.update (Fin.append X Y) (Fin.natAdd p i)
      (CovariantSobolev.leviCivitaFormula g (Fin.append X Y (Fin.natAdd p i)) Z) j q) = _
    rw [Fin.append_right, update_append_right, apply_append (fun F : field => F q)]
    exact hC q _ _
  have hCorr : (∑ i : Fin (p+r), corrC i) =
      Br q (∑ i : Fin p, corrA i) (Bc q) + Br q (Ac q) (∑ j : Fin r, corrB j) := by
    calc
      _ = (∑ i : Fin p, Br q (corrA i) (Bc q)) +
          ∑ j : Fin r, Br q (Ac q) (corrB j) :=
        (Fin.sum_univ_add corrC).trans (congrArg₂ (· + ·)
          (Finset.sum_congr rfl (fun i hi => hCorrA i))
          (Finset.sum_congr rfl (fun j hj => hCorrB j)))
      _ = _ := by
        change (∑ i : Fin p, B q (corrA i) (Bc q)) +
          (∑ j : Fin r, B q (Ac q) (corrB j)) =
          B q (∑ i : Fin p, corrA i) (Bc q) + B q (Ac q) (∑ j : Fin r, corrB j)
        have hl := map_sum (B q) corrA Finset.univ
        have hEval := congrArg (fun L : ASDWeightedGauge.EndFiber E q →L[ℝ] ASDWeightedGauge.EndFiber E q =>
          L (Bc q)) hl
        have hl' : B q (∑ i : Fin p, corrA i) (Bc q) =
            ∑ i : Fin p, B q (corrA i) (Bc q) :=
          hEval.trans (_root_.sum_apply Finset.univ (fun i => B q (corrA i)) (Bc q))
        exact congrArg₂ (· + ·) hl'.symm (map_sum (B q (Ac q)) corrB Finset.univ).symm
  have hResultC : CovariantSobolev.jetAt ad g Dref.val c 1 q (Fin.cons t (Fin.append v w)) =
      Dref.val Cc q t - (∑ i : Fin (p+r), corrC i) :=
    (congrArg (fun m : Fin (p+r) → Tan q =>
      CovariantSobolev.jetAt ad g Dref.val c 1 q (Fin.cons t m)) hXYval.symm).trans
      (hFormula (p+r) c hc (Fin.append X Y) hXY)
  have hResultA : CovariantSobolev.jetAt ad g Dref.val a 1 q (Fin.cons t v) =
      Dref.val Ac q t - (∑ i : Fin p, corrA i) :=
    (congrArg (fun m : Fin p → Tan q =>
      CovariantSobolev.jetAt ad g Dref.val a 1 q (Fin.cons t m)) hXval.symm).trans
      (hFormula p a ha X hX)
  have hResultB : CovariantSobolev.jetAt ad g Dref.val b 1 q (Fin.cons t w) =
      Dref.val Bc q t - (∑ i : Fin r, corrB i) :=
    (congrArg (fun m : Fin r → Tan q =>
      CovariantSobolev.jetAt ad g Dref.val b 1 q (Fin.cons t m)) hYval.symm).trans
      (hFormula r b hb Y hY)
  have haq : Ac q = a q v := congrArg (a q) hXval
  have hbq : Bc q = b q w := congrArg (b q) hYval
  calc
    _ = Dref.val Cc q t - (∑ i : Fin (p+r), corrC i) := hResultC
    _ = (Br q (Dref.val Ac q t) (Bc q) + Br q (Ac q) (Dref.val Bc q t)) -
        (Br q (∑ i : Fin p, corrA i) (Bc q) + Br q (Ac q) (∑ i : Fin r, corrB i)) :=
      congrArg₂ (· - ·) hInduced hCorr
    _ = Br q (Dref.val Ac q t - (∑ i : Fin p, corrA i)) (Bc q) +
        Br q (Ac q) (Dref.val Bc q t - (∑ i : Fin r, corrB i)) :=
      block_leibniz_sub (B q) _ _ _ _ _ _
    _ = _ := by
      change _ = Br q (CovariantSobolev.jetAt ad g Dref.val a 1 q (Fin.cons t v)) (b q w) +
        Br q (a q v) (CovariantSobolev.jetAt ad g Dref.val b 1 q (Fin.cons t w))
      rw [← hResultA, ← hResultB, ← haq, ← hbq]

open private Rank OrderedSplit OrderedSplit.left OrderedSplit.right pack pack_zero pack_cons
  split_packed splitNil splits putLeft putRight leftDirections rightDirections left_branches right_branches
  parts list_splits mergedSlots merged_read pair_map_sum list_get_eval from
    KnotHolonomy.ProofExecution20261113.OriginalASDNativeBracketHasExactAllOrderOrderedLeibniz

/-- Ordered all-order Leibniz on the original physical End bundle. -/
private theorem originalNativeEndTensorProduct_allOrderedJets :
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let E := S.bundle;
  let V := E.Fiber;
  letI : ∀ q : P, NormedAddCommGroup (V q) := fun q => ASDSectors.FramedSU2Bundle.normedFiber E q;
  letI : ∀ q : P, InnerProductSpace ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q;
  letI : ∀ q : P, NormedSpace ℝ (V q) := fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.scalarTower E q;
  letI : ∀ q : P, FiniteDimensional ℂ (V q) := fun q => ASDAdjoint.fiberFiniteDimensional E q;
  letI : ∀ q : P, CompleteSpace (V q) := fun q => ASDAdjoint.fiberCompleteSpace E q;
  let H := S.endGeometry;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  let ad := ASDWeightedGauge.EndModel;
  let g := S.metricData.metric;
  let Dref := S.nativeEnd;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let Tensor := CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E);
  let Br := fun q : P => originalEndMultiplication (V q);
  ∀ (p r : ℕ) (a : Tensor p) (b : Tensor r),
    CovariantSobolev.SmoothTensor ad a → CovariantSobolev.SmoothTensor ad b →
    ∃ c : Tensor (p+r), CovariantSobolev.SmoothTensor ad c ∧
      ∀ (q : P) (j : ℕ) (d : Fin j → Tan q) (v : Fin p → Tan q) (w : Fin r → Tan q),
        CovariantSobolev.jetAt ad g Dref.val c j q (pack (p+r) j d (Fin.append v w)) =
          ((parts (List.ofFn d)).map (fun ab =>
            Br q (CovariantSobolev.jetAt ad g Dref.val a ab.1.length q (pack p ab.1.length ab.1.get v))
              (CovariantSobolev.jetAt ad g Dref.val b ab.2.length q (pack r ab.2.length ab.2.get w)))).sum := by
  dsimp only
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  let E := S.bundle
  let V := E.Fiber
  letI : ∀ q : P, NormedAddCommGroup (V q) := fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
  letI : ∀ q : P, InnerProductSpace ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
  letI : ∀ q : P, NormedSpace ℝ (V q) := fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
  letI : ∀ q : P, FiniteDimensional ℂ (V q) := fun q => ASDAdjoint.fiberFiniteDimensional E q
  letI : ∀ q : P, CompleteSpace (V q) := fun q => ASDAdjoint.fiberCompleteSpace E q
  let H := S.endGeometry
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  let ad := ASDWeightedGauge.EndModel
  let g := S.metricData.metric
  let Dref := S.nativeEnd
  let Tan := TangentSpace (𝓡 4) (M := P)
  let Tensor := CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E)
  let Br := fun q : P => originalEndMultiplication (V q)
  let Aref := S.reference.val.val
  intro p r a b ha hb
  have bracket := originalNativeEndTensorProduct_firstJet S
  obtain ⟨c,hc,hC,_⟩ := bracket p r a b ha hb
  refine ⟨c,hc,?_⟩
  let Jet {m : ℕ} (T : Tensor m) (j : ℕ) (q : P) :
      (Fin (Rank m j) → Tan q) → ASDWeightedGauge.EndFiber E q :=
    CovariantSobolev.jetAt ad g Dref.val T j q
  let TS {m : ℕ} (T : Tensor m) (hT : CovariantSobolev.SmoothTensor ad T) (j : ℕ) :
      Tensor (Rank m j) := EndHigherCovariantJets.smoothEndJetTensor E H g Aref Dref T hT j
  have hTS {m : ℕ} (T : Tensor m) (hT : CovariantSobolev.SmoothTensor ad T) (j : ℕ) :
      CovariantSobolev.SmoothTensor ad (TS T hT j) :=
    EndHigherCovariantJets.smoothEndJetTensor_smooth E H g Aref Dref T hT j
  have hTSVal {m : ℕ} (T : Tensor m) (hT : CovariantSobolev.SmoothTensor ad T) (j : ℕ)
      (q : P) (v : Fin (Rank m j) → Tan q) : TS T hT j q v = Jet T j q v :=
    congrFun (EndHigherCovariantJets.smoothEndJetTensor_full_value E H g Aref Dref T hT j q) v
  have hBase {m : ℕ} (T : Tensor m) (q : P) (v : Fin m → Tan q) :
      Jet T 0 q v = T q v := by
    change T q (fun i => FiberBundle.extend (Model 4) (v i) q) = T q v
    exact congrArg (T q) (funext fun i => FiberBundle.extend_apply_self _ _)
  have hNext {m : ℕ} (T : Tensor m) (hT : CovariantSobolev.SmoothTensor ad T)
      (j : ℕ) (q : P) (t : Tan q) (d : Fin j → Tan q) (v : Fin m → Tan q) :
      Jet (TS T hT j) 1 q (Fin.cons t (pack m j d v)) =
        Jet T (j+1) q (pack m (j+1) (Fin.cons t d) v) := by
    let args : Fin (Rank m j + 1) → Tan q := Fin.cons t (pack m j d v)
    have h := congrFun (EndHigherCovariantJets.endFirstTensor_full_value E H g Dref.val
      (TS T hT j) (hTS T hT j) q) args
    have he := EndHigherCovariantJets.smoothEndJetTensor_succ E H g Aref Dref T hT j
    calc
      _ = EndHigherCovariantJets.endFirstTensor E H g Dref.val (TS T hT j) (hTS T hT j) q args := h.symm
      _ = TS T hT (j+1) q args := (congrArg (fun C : Tensor (Rank m (j+1)) => C q args) he).symm
      _ = Jet T (j+1) q args := hTSVal T hT (j+1) q args
      _ = _ := congrArg (Jet T (j+1) q) (pack_cons m j t d v).symm
  let reindex {k m : ℕ} (T : Tensor k) (e : Fin k ≃ Fin m) : Tensor m :=
    fun q => (T q).domDomCongr e
  have hResmooth {k m : ℕ} (T : Tensor k)
      (hT : CovariantSobolev.SmoothTensor ad T) (e : Fin k ≃ Fin m) :
      CovariantSobolev.SmoothTensor ad (reindex T e) := by
    apply (EndHigherCovariantJets.originalSmoothTensor_iff_local_evaluations E H _).mpr
    intro U hU X hX
    exact EndHigherCovariantJets.tensorEvaluation_contMDiffOn E H T hT U hU
      (fun i => X (e i)) (fun i => hX (e i))
  have hReFirst {k m : ℕ} (T : Tensor k) (e : Fin k ≃ Fin m)
      (q : P) (t : Tan q) (v : Fin m → Tan q) :
      Jet (reindex T e) 1 q (Fin.cons t v) = Jet T 1 q (Fin.cons t (fun i => v (e i))) := by
    let field := CovariantSobolev.VectorField (n := 4) (M := P)
    let X : Fin m → field := fun i => FiberBundle.extend (Model 4) (v i)
    let τ : field := FiberBundle.extend (Model 4) t
    let Y : Fin k → field := fun i => X (e i)
    let corrX (i : Fin m) := Function.update X i (CovariantSobolev.leviCivitaFormula g (X i) τ)
    let corrY (i : Fin k) := Function.update Y i (CovariantSobolev.leviCivitaFormula g (Y i) τ)
    change Dref.val (fun x => T x (fun i => Y i x)) q (τ q) -
      (∑ i : Fin m, T q (fun l => corrX i (e l) q)) =
      Dref.val (fun x => T x (fun i => Y i x)) q (τ q) -
      (∑ i : Fin k, T q (fun l => corrY i l q))
    apply congrArg (fun a => Dref.val (fun x => T x (fun i => Y i x)) q (τ q) - a)
    symm
    apply Fintype.sum_equiv e
    intro i
    apply congrArg (T q)
    funext l
    exact congrArg (fun v : field => v q)
      ((Function.update_apply_equiv_apply X e (e i)
        (CovariantSobolev.leviCivitaFormula g (X (e i)) τ) l).trans
          (by rw [e.symm_apply_apply]; rfl)).symm
  have hSmoothZero (m : ℕ) : CovariantSobolev.SmoothTensor ad (0 : Tensor m) := by
    apply (EndHigherCovariantJets.originalSmoothTensor_iff_local_evaluations E H _).mpr
    intro U hU Y hY
    change ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ad)) ∞
      (Bundle.zeroSection ad (ASDWeightedGauge.EndFiber E)) U
    exact (Bundle.contMDiff_zeroSection ℝ (ASDWeightedGauge.EndFiber E)).contMDiffOn
  have hZero (m : ℕ) (q : P) (v : Fin (m+1) → Tan q) :
      Jet (0 : Tensor m) 1 q v = 0 := by
    have hZeroD := Dref.val.isCovariantDerivativeOnUniv.zero (x := q)
    change Dref.val (0 : (x : P) → ASDWeightedGauge.EndFiber E x) q
      (FiberBundle.extend (Model 4) (v 0) q) - (∑ i : Fin m, (0 : ASDWeightedGauge.EndFiber E q)) = 0
    rw [hZeroD]
    simp
  have hSmoothSum (m : ℕ) (ts : List (Tensor m))
      (hs : ∀ T ∈ ts, CovariantSobolev.SmoothTensor ad T) :
      CovariantSobolev.SmoothTensor ad ts.sum := by
    induction ts with
    | nil => exact hSmoothZero m
    | cons T ts ih =>
      apply (EndHigherCovariantJets.originalSmoothTensor_iff_local_evaluations E H _).mpr
      intro O hO v hv
      have hA := EndHigherCovariantJets.tensorEvaluation_contMDiffOn E H T (hs T (by simp)) O hO v hv
      have hB := EndHigherCovariantJets.tensorEvaluation_contMDiffOn E H ts.sum
        (ih (fun U hU => hs U (by simp [hU]))) O hO v hv
      exact hA.add_section hB
  have hAddJet {m : ℕ} (T U : Tensor m)
      (hT : CovariantSobolev.SmoothTensor ad T) (hU : CovariantSobolev.SmoothTensor ad U)
      (q : P) (v : Fin (m+1) → Tan q) :
      Jet (T+U) 1 q v = Jet T 1 q v + Jet U 1 q v := by
    let X := fun i : Fin m => FiberBundle.extend (Model 4) (v i.succ)
    let Z := FiberBundle.extend (Model 4) (v 0)
    let eval (G : Tensor m) := fun x : P => G x (fun i => X i x)
    let Corr (G : Tensor m) (i : Fin m) := G q (fun j =>
      Function.update X i (CovariantSobolev.leviCivitaFormula g (X i) Z) j q)
    have hm (i : Fin m) : MDifferentiableAt (𝓡 4) (𝓡 4).tangent
        (fun x => (⟨x,X i x⟩ : TangentBundle (𝓡 4) P)) q :=
      FiberBundle.mdifferentiableAt_extend ..
    have hdT := EndHigherCovariantJets.tensorEvaluation_mdiffAt E H T hT q X hm
    have hdU := EndHigherCovariantJets.tensorEvaluation_mdiffAt E H U hU q X hm
    calc
      _ = Dref.val (eval T + eval U) q (Z q) - ∑ i, (Corr T i + Corr U i) := rfl
      _ = (Dref.val (eval T) q (Z q) - ∑ i, Corr T i) +
          (Dref.val (eval U) q (Z q) - ∑ i, Corr U i) := by
        rw [Dref.val.isCovariantDerivativeOnUniv.add hdT hdU, Finset.sum_add_distrib]
        simp only [ContinuousLinearMap.add_apply]
        abel
      _ = _ := rfl
  have hJetSum (m : ℕ) (ts : List (Tensor m))
      (hs : ∀ T ∈ ts, CovariantSobolev.SmoothTensor ad T) (q : P) (v : Fin (m+1) → Tan q) :
      Jet ts.sum 1 q v = (ts.map (fun T => Jet T 1 q v)).sum := by
    induction ts with
    | nil => exact hZero m q v
    | cons T ts ih =>
      have hTail : ∀ U ∈ ts, CovariantSobolev.SmoothTensor ad U :=
        fun U hU => hs U (by simp [hU])
      exact (hAddJet T ts.sum (hs T (by simp)) (hSmoothSum m ts hTail) q v).trans
        (congrArg (Jet T 1 q v + ·) (ih hTail))
  have hEvalSum (m : ℕ) (ts : List (Tensor m)) (q : P) (v : Fin m → Tan q) :
      ts.sum q v = (ts.map (fun T => T q v)).sum := by
    induction ts with
    | nil => rfl
    | cons T ts ih =>
      change T q v + ts.sum q v = T q v + (ts.map (fun T => T q v)).sum
      exact congrArg (T q v + ·) ih
  let TL (n : ℕ) := TS a ha n
  let TR (n : ℕ) := TS b hb n
  let bracketAt {j : ℕ} (s : OrderedSplit j) :=
    bracket (Rank p (OrderedSplit.left s)) (Rank r (OrderedSplit.right s)) (TL (OrderedSplit.left s)) (TR (OrderedSplit.right s))
      (hTS a ha _) (hTS b hb _)
  let C₀ {j : ℕ} (s : OrderedSplit j) : Tensor (Rank p (OrderedSplit.left s) + Rank r (OrderedSplit.right s)) :=
    (bracketAt s).choose
  let term {j : ℕ} (s : OrderedSplit j) : Tensor (Rank (p+r) j) :=
    reindex (C₀ s) (mergedSlots p r s)
  have hTermSmooth {j : ℕ} (s : OrderedSplit j) : CovariantSobolev.SmoothTensor ad (term s) :=
    hResmooth (C₀ s) (bracketAt s).choose_spec.1 (mergedSlots p r s)
  let value {j : ℕ} (s : OrderedSplit j) (q : P)
      (d : Fin j → Tan q) (v : Fin p → Tan q) (w : Fin r → Tan q) :=
    Br q (Jet a (OrderedSplit.left s) q (pack p (OrderedSplit.left s) (leftDirections s d) v))
      (Jet b (OrderedSplit.right s) q (pack r (OrderedSplit.right s) (rightDirections s d) w))
  have hTerm {j : ℕ} (s : OrderedSplit j) (q : P)
      (d : Fin j → Tan q) (v : Fin p → Tan q) (w : Fin r → Tan q) :
      term s q (pack (p+r) j d (Fin.append v w)) = value s q d v w := by
    exact (congrArg (C₀ s q) (merged_read p r s d v w)).trans
      (((bracketAt s).choose_spec.2.1 q _ _).trans
        (congrArg₂ (fun x y => Br q x y) (hTSVal a ha _ q _) (hTSVal b hb _ q _)))
  have hTermNext {j : ℕ} (s : OrderedSplit j) (q : P)
      (t : Tan q) (d : Fin j → Tan q) (v : Fin p → Tan q) (w : Fin r → Tan q) :
      Jet (term s) 1 q (Fin.cons t (pack (p+r) j d (Fin.append v w))) =
        term (putLeft s) q (pack (p+r) (j+1) (Fin.cons t d) (Fin.append v w)) +
        term (putRight s) q (pack (p+r) (j+1) (Fin.cons t d) (Fin.append v w)) := by
    let dl := leftDirections s d
    let dr := rightDirections s d
    let vl := pack p (OrderedSplit.left s) dl v
    let vr := pack r (OrderedSplit.right s) dr w
    let dd := Fin.cons (α := fun _ : Fin (j+1) => Tan q) t d
    have hslot := merged_read p r s d v w
    have hReadL : leftDirections (putLeft s) dd = Fin.cons t dl ∧
        rightDirections (putLeft s) dd = dr := left_branches s dd
    have hReadR : leftDirections (putRight s) dd = dl ∧
        rightDirections (putRight s) dd = Fin.cons t dr := right_branches s dd
    calc
      _ = Jet (C₀ s) 1 q (Fin.cons t (Fin.append vl vr)) :=
        (hReFirst (C₀ s) (mergedSlots p r s) q t _).trans
          (congrArg (fun x => Jet (C₀ s) 1 q (Fin.cons t x)) hslot)
      _ = Br q (Jet (TL (OrderedSplit.left s)) 1 q (Fin.cons t vl)) (TR (OrderedSplit.right s) q vr) +
          Br q (TL (OrderedSplit.left s) q vl) (Jet (TR (OrderedSplit.right s)) 1 q (Fin.cons t vr)) :=
        (bracketAt s).choose_spec.2.2 q t vl vr
      _ = Br q (Jet a ((OrderedSplit.left s)+1) q (pack p ((OrderedSplit.left s)+1) (Fin.cons t dl) v)) (Jet b (OrderedSplit.right s) q vr) +
          Br q (Jet a (OrderedSplit.left s) q vl) (Jet b ((OrderedSplit.right s)+1) q (pack r ((OrderedSplit.right s)+1) (Fin.cons t dr) w)) :=
        congrArg₂ (· + ·)
          (congrArg₂ (fun x y => Br q x y) (hNext a ha _ q t dl v) (hTSVal b hb _ q vr))
          (congrArg₂ (fun x y => Br q x y) (hTSVal a ha _ q vl) (hNext b hb _ q t dr w))
      _ = _ := by
        rw [hTerm (putLeft s), hTerm (putRight s)]
        change _ = value (putLeft s) q dd v w + value (putRight s) q dd v w
        simp only [value, hReadL.1, hReadL.2, hReadR.1, hReadR.2, vl, vr]
        rfl
  have expansion (j : ℕ) : ∀ (q : P) (d : Fin j → Tan q) (v : Fin p → Tan q) (w : Fin r → Tan q),
      Jet c j q (pack (p+r) j d (Fin.append v w)) =
        ((splits j).map (fun s => term s q (pack (p+r) j d (Fin.append v w)))).sum := by
    induction j with
    | zero =>
      intro q d v w
      rw [pack_zero, hBase, hC]
      change _ = term splitNil q (Fin.append v w) + 0
      rw [add_zero, ← pack_zero (p+r) d (Fin.append v w), hTerm]
      simp only [value, splitNil, pack_zero, hBase, Br]
      rfl
    | succ j ih =>
      intro q d v w
      let ts := (splits j).map (fun s => term s)
      have hts : ∀ T ∈ ts, CovariantSobolev.SmoothTensor ad T := by
        intro T hT
        obtain ⟨s,hs,hsT⟩ := List.mem_map.mp hT
        rw [← hsT]
        exact hTermSmooth s
      have hEq : TS c hc j = ts.sum := by
        funext x
        apply ContinuousMultilinearMap.ext
        intro zv
        obtain ⟨dx,vx,wx,hx⟩ := split_packed p r j zv
        rw [← hx]
        let packed := pack (p+r) j dx (Fin.append vx wx)
        have hw := hEvalSum (Rank (p+r) j) ts x packed
        have hMap : (ts.map (fun T => T x packed)).sum =
            ((splits j).map (fun s => term s x packed)).sum :=
          congrArg List.sum List.map_map
        exact (hTSVal c hc j x packed).trans ((ih x dx vx wx).trans (hw.trans hMap).symm)
      let t := d 0
      let d' (i : Fin j) := d i.succ
      have hd : Fin.cons t d' = d := by
        funext i
        refine Fin.cases ?_ (fun l => ?_) i <;> rfl
      let atOld := Fin.cons (α := fun _ : Fin (Rank (p+r) j+1) => Tan q)
        t (pack (p+r) j d' (Fin.append v w))
      let atNew := pack (p+r) (j+1) d (Fin.append v w)
      have hstep (s : OrderedSplit j) :
          Jet (term s) 1 q atOld = term (putLeft s) q atNew + term (putRight s) q atNew := by
        simpa only [hd, atOld, atNew] using hTermNext s q t d' v w
      have hlin : Jet ts.sum 1 q atOld =
          ((splits j).map (fun s => Jet (term s) 1 q atOld)).sum := by
        exact (hJetSum _ ts hts q atOld).trans (congrArg List.sum List.map_map)
      calc
        _ = Jet (TS c hc j) 1 q atOld := by
          exact (congrArg (fun x => Jet c (j+1) q (pack (p+r) (j+1) x (Fin.append v w)))
            hd.symm).trans (hNext c hc j q t d' (Fin.append v w)).symm
        _ = Jet ts.sum 1 q atOld := congrArg (fun T => Jet T 1 q atOld) hEq
        _ = ((splits j).map (fun s => Jet (term s) 1 q atOld)).sum := hlin
        _ = ((splits j).map (fun s => term (putLeft s) q atNew + term (putRight s) q atNew)).sum :=
          congrArg List.sum (List.map_congr_left (fun s _ => hstep s))
        _ = _ := pair_map_sum (fun s : OrderedSplit (j+1) => term s q atNew) putLeft putRight (splits j)
  intro q j d v w
  change Jet c j q (pack (p+r) j d (Fin.append v w)) =
    ((parts (List.ofFn d)).map (fun ab =>
      Br q (Jet a ab.1.length q (pack p ab.1.length ab.1.get v))
        (Jet b ab.2.length q (pack r ab.2.length ab.2.get w)))).sum
  rw [← list_splits j d, List.map_map]
  refine (expansion j q d v w).trans (congrArg List.sum ?_)
  apply List.map_congr_left
  intro s hs
  exact (hTerm s q d v w).trans (congrArg₂ (fun x y => Br q x y)
    (list_get_eval (fun k => Jet a k q) (leftDirections s d) v).symm
    (list_get_eval (fun k => Jet b k q) (rightDirections s d) w).symm)

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace in
/-- The selected original End preferred frames make the exact native
CFC array measurable. The countable patches serve only to prove this
for the prescribed array, whose physical metric and values stay fixed. -/
theorem originalEnd_smoothJet_is_measurable_inItsPreferredSlots :
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let E := S.bundle;
  let H := S.endGeometry;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  letI : MeasurableSpace P := borel P;
  let F := ASDWeightedGauge.EndModel;
  let V := ASDWeightedGauge.EndFiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let TanMap := Model 4 →L[ℝ] Model 4;
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  (∀ a : P, @Measurable P (F →L[ℝ] F) (borel P) (borel (F →L[ℝ] F))
    (fun q => ((trivializationAt F V q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt F V a).symmL ℝ q))) →
  ∀ {p : ℕ} (T : CovariantSobolev.Tensor (n := 4) (V := V) p),
    CovariantSobolev.SmoothTensor F T →
    ∀ k : ℕ, Measurable (CovariantSobolev.weightedJet F S.metricData.metric S.nativeEnd.val
      ASDWeightedGauge.endCoefficientBasis (fun _ => 1) T k) := by
  classical
  dsimp only
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientSecondCountable
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  letI : MeasurableSpace (Model 4) := borel _
  letI : BorelSpace (Model 4) := ⟨rfl⟩
  let E := S.bundle
  let H := S.endGeometry
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  let F := ASDWeightedGauge.EndModel
  letI : MeasurableSpace F := borel F
  letI : BorelSpace F := ⟨rfl⟩
  letI : MeasurableSpace (F →L[ℝ] F) := borel _
  letI : BorelSpace (F →L[ℝ] F) := ⟨rfl⟩
  let V := ASDWeightedGauge.EndFiber E
  let Tan := TangentSpace (𝓡 4) (M := P)
  let g := S.metricData.metric
  let A := S.reference.val.val
  let D := S.nativeEnd
  let r := ASDWeightedGauge.endCoefficientDimension
  let b := ASDWeightedGauge.endCoefficientBasis
  intro hTan hEnd p T hT k
  let d := CovariantSobolev.tensorRank p k
  let J := EndHigherCovariantJets.smoothEndJetTensor E H g A D T hT k
  have hJ : CovariantSobolev.SmoothTensor F J :=
    EndHigherCovariantJets.smoothEndJetTensor_smooth E H g A D T hT k
  have hRead (q : P) : CovariantSobolev.weightedJet F g D.val b (fun _ => 1) T k q =
      CFCMetricReadout.originalTensorReadout (V := V) F g q b (J q) := by
    simpa only [one_smul] using LiteralJetReadout.weightedJet_eq_smul_originalTensorReadout
      F g D.val b (fun _ => 1) T k q (J q)
      (EndHigherCovariantJets.smoothEndJetTensor_full_value E H g A D T hT k q).symm
  let components : P → (Fin d → Fin 4) × Fin r → ℝ := fun q idx =>
    CovariantSobolev.metricFiberCoefficient F b q
      (J q (fun i => CovariantSobolev.metricFrame g q (idx.1 i))) idx.2
  have hFun : CovariantSobolev.weightedJet F g D.val b (fun _ => 1) T k =
      fun q => WithLp.toLp 2 (components q) := by
    funext q
    exact hRead q
  change Measurable (CovariantSobolev.weightedJet F g D.val b (fun _ => 1) T k)
  rw [hFun]
  apply (MeasurableEquiv.toLp 2 ((Fin d → Fin 4) × Fin r → ℝ)).measurable.comp
  apply Measurable.of_eval
  intro idx
  let X (i : Fin d) (q : P) := CovariantSobolev.metricFrame g q (idx.1 i)
  let value (q : P) := CovariantSobolev.metricFiberCoefficient F b q (J q (fun i => X i q)) idx.2
  change Measurable value
  letI : MeasurableSpace (TangentBundle (𝓡 4) P) := borel _
  letI : BorelSpace (TangentBundle (𝓡 4) P) := ⟨rfl⟩
  have hX (i : Fin d) : Measurable (fun q : P => (⟨q,X i q⟩ : TangentBundle (𝓡 4) P)) :=
    original_actual_preferred_CFC_metric_frame_measurable g hTan (idx.1 i)
  let c : F →L[ℝ] ℝ := ∑ j : Fin r,
    CFC.sqrt (Matrix.gram ℝ b) idx.2 j • (b.coord j).toContinuousLinearMap
  have heval (q : P) (v : V q) : CovariantSobolev.metricFiberCoefficient F b q v idx.2 =
      c (CovariantSobolev.fiberCoordinates F (V := V) q v) := by
    let u := CovariantSobolev.fiberCoordinates F (V := V) q
    have hGram : CovariantSobolev.fiberGram F (V := V) b q = Matrix.gram ℝ b := by
      ext i j
      change inner ℝ (u.symm (b i)) (u.symm (b j)) = inner ℝ (b i) (b j)
      have ht := EndTensorBorelReadout.trivialization_inner E H q q
        (mem_baseSet_trivializationAt F V q) (u.symm (b i)) (u.symm (b j))
      change inner ℝ (u (u.symm (b i))) (u (u.symm (b j))) = _ at ht
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using ht.symm
    rw [CovariantSobolev.metricFiberCoefficient, hGram]
    simp only [c, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
      LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply, smul_eq_mul]
    rfl
  let U := CountableChartCover.patches (H := Model 4) (F := F) (V := V)
  have hCover : ∀ q : P, ∃ n, q ∈ U n := CountableChartCover.patches_cover
  have hMeas : ∀ n, MeasurableSet (U n) := CountableChartCover.patches_measurable
  apply CountableBorelPatch.patch_measurable U hCover hMeas (fun _ => value)
  intro n
  cases hc : CountableChartCover.centers (H := Model 4) (F := F) (V := V) n with
  | none =>
    intro B _
    have he : (fun q : U n => value q.val) ⁻¹' B = ∅ := by
      ext q
      have hq := q.property
      simp [U,CountableChartCover.patches,hc] at hq
    rw [he]
    exact MeasurableSet.empty
  | some a =>
    let e := trivializationAt (Model 4) Tan a
    let f := trivializationAt F V a
    have hUF (q : U n) : q.val ∈ f.baseSet := by
      have hq : q.val ∈ (chartAt (Model 4) a).source ∩ f.baseSet := by
        simpa only [U,CountableChartCover.patches,hc,CountableChartCover.neighborhood]
          using q.property
      exact hq.2
    have hUT (q : U n) : q.val ∈ e.baseSet := by
      rw [TangentBundle.trivializationAt_baseSet]
      have hq : q.val ∈ (chartAt (Model 4) a).source ∩ f.baseSet := by
        simpa only [U,CountableChartCover.patches,hc,CountableChartCover.neighborhood]
          using q.property
      exact hq.1
    let basis := EuclideanSpace.basisFun (Fin 4) ℝ
    let coord : TangentBundle (𝓡 4) P → Model 4 :=
      e.source.piecewise (fun u => (e u).2) (fun _ => 0)
    have hCoord : Measurable coord :=
      (e.continuousOn.snd).measurable_piecewise continuousOn_const e.open_source.measurableSet
    let x (i : Fin d) (q : U n) : Model 4 := (e ⟨q.val,X i q.val⟩).2
    have hx (i : Fin d) : Measurable (x i) := by
      have h := hCoord.comp ((hX i).comp (measurable_subtype_coe (p := (· ∈ U n))))
      convert h using 1
      funext q
      have he : (⟨q.val,X i q.val⟩ : TangentBundle (𝓡 4) P) ∈ e.source :=
        e.mem_source.mpr (hUT q)
      change (e (⟨q.val,X i q.val⟩ : TangentBundle (𝓡 4) P)).2 =
        coord (⟨q.val,X i q.val⟩ : TangentBundle (𝓡 4) P)
      unfold coord
      rw [Set.piecewise_eq_of_mem _ _ _ he]
    have expand (i : Fin d) (q : U n) :
        X i q.val = ∑ j : Fin 4, (x i q) j • e.symmL ℝ q.val (basis j) := by
      have hrep : (∑ j : Fin 4, (x i q) j • basis j) = x i q := basis.sum_repr (x i q)
      calc
        X i q.val = e.symmL ℝ q.val (e.continuousLinearMapAt ℝ q.val (X i q.val)) :=
          (e.symmL_continuousLinearMapAt (hUT q) (X i q.val)).symm
        _ = e.symmL ℝ q.val (x i q) := by rw [e.continuousLinearMapAt_apply_of_mem ℝ (hUT q)]
        _ = e.symmL ℝ q.val (∑ j : Fin 4, (x i q) j • basis j) :=
          congrArg (e.symmL ℝ q.val) hrep.symm
        _ = _ := by simp only [map_sum, map_smul]
    let coeff (β : Fin d → Fin 4) (q : P) :=
      (f (⟨q,J q (fun i => e.symmL ℝ q (basis (β i)))⟩ : TotalSpace F V)).2
    have hCoeff (β : Fin d → Fin 4) : Measurable (fun q : U n => coeff β q.val) := by
      have hs := EndHigherCovariantJets.tensorEvaluation_contMDiffOn E H J hJ e.baseSet
        e.open_baseSet (fun i q => e.symmL ℝ q (basis (β i)))
        (fun i => original_fixed_tangent_model_field_smooth_on a (basis (β i)))
      have hop := e.open_baseSet.inter f.open_baseSet
      have hs' := hs.mono (show e.baseSet ∩ f.baseSet ⊆ e.baseSet from inter_subset_left)
      have hf := (f.contMDiffOn_iff (fun q hq => f.mem_source.mpr hq.2)).mp hs'
      exact (hf.2.continuousOn.comp_continuous continuous_subtype_val
        (fun q => ⟨hUT q,hUF q⟩)).measurable
    let K (q : U n) := ∑ β : Fin d → Fin 4,
      (∏ i, x i q (β i)) • coeff β q.val
    have hK : Measurable K := Finset.measurable_sum _ fun β _ =>
      (Finset.measurable_prod _ (fun i _ =>
        (EuclideanSpace.proj (β i)).continuous.measurable.comp (hx i))).smul (hCoeff β)
    have hRaw (q : U n) : K q = f.continuousLinearMapAt ℝ q.val (J q.val (fun i => X i q.val)) := by
      rw [show (fun i => X i q.val) = (fun i => ∑ j : Fin 4, (x i q) j • e.symmL ℝ q.val (basis j))
        from funext fun i => expand i q]
      rw [show J q.val (fun i => ∑ j : Fin 4, (x i q) j • e.symmL ℝ q.val (basis j)) =
        ∑ β : Fin d → Fin 4, J q.val (fun i => (x i q) (β i) • e.symmL ℝ q.val (basis (β i)))
        from (J q.val).toMultilinearMap.map_sum _, map_sum]
      apply Finset.sum_congr rfl
      intro β _
      have hMul := (J q.val).toMultilinearMap.map_smul_univ
        (fun i => (x i q) (β i)) (fun i => e.symmL ℝ q.val (basis (β i)))
      change _ = f.continuousLinearMapAt ℝ q.val
        ((J q.val).toMultilinearMap (fun i => (x i q) (β i) • e.symmL ℝ q.val (basis (β i))))
      rw [hMul, map_smul, f.continuousLinearMapAt_apply_of_mem ℝ (hUF q)]
      rfl
    let M (q : P) := ((trivializationAt F V q).continuousLinearMapAt ℝ q).comp
      (f.symmL ℝ q)
    have hm := (hEnd a).comp (measurable_subtype_coe (p := (· ∈ U n)))
    have hmK : Measurable (fun q : U n => M q.val (K q)) :=
      (show Continuous (fun o : (F →L[ℝ] F) × F => o.1 o.2) from
        continuous_fst.clm_apply continuous_snd).measurable.comp (hm.prodMk hK)
    have hVal : (fun q : U n => value q.val) = fun q : U n => c (M q.val (K q)) := by
      funext q
      change CovariantSobolev.metricFiberCoefficient F b q.val (J q.val (fun i => X i q.val)) idx.2 = _
      rw [heval, hRaw]
      change c (CovariantSobolev.fiberCoordinates F (V := V) q.val _) =
        c ((trivializationAt F V q.val).continuousLinearMapAt ℝ q.val
          (f.symmL ℝ q.val (f.continuousLinearMapAt ℝ q.val _)))
      rw [f.symmL_continuousLinearMapAt (hUF q),
        ← Bundle.Trivialization.coe_continuousLinearEquivAt_eq' _
          (mem_baseSet_trivializationAt F V q.val)]
      rfl
    change Measurable (fun q : U n => value q.val)
    rw [hVal]
    exact c.continuous.measurable.comp hmK

end PhysicalWeakExponential

end KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndProductAndBorelJets
