import Outgoing762FilledContinuity
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
open Set Function Filter Topology MeasureTheory Manifold Bundle
open scoped Topology ENNReal Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceOpenCollarGluing
open SourceCapBranchedCarrier SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SourceCapFilledDeckSmooth SourceCapMetricBoundaryCoverage
open SourceFiniteCoverQuotientMeasure SourceCornerChartMeasure SourceCapMatchedCollarMetric
open SourceActualCapQuotientNeighborhood
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open SourceActualTwoCapGluing001 SourceActualTwoCapShrunkCover SourceActualTwoCapComplement
open SourceActualTwoCapMeasurePartition SourceActualIncomingMetricWindows001
open SourceActualIncomingPhysicalMeasure001 SourceActualIncomingMetricDescent001
open SourceActualTwoCapMetricPieces001 SourceActualCapOrdinaryMetric001
open SourceActualTwoCapMetricRefinement002
open KnotHolonomy.ContractRevision20261111
open SourceActualTwoCapMeasureTransport001 SourceActualOutgoingMeasureSeam004
open SourceActualIncomingMeasureSeam005 SourceActualTwoCapDirectFiniteMeasure001
open SourceActualTwoCapActualPhysicalMeasure006

open SourceActualIncomingBallNative001 SourceActualIncomingMetricDeck001 SourceActualIncomingGlobalMetric001
open SourceActualIncomingNativeCapGauge001 SourceActualIncomingNativeDeckIsotropy001
open SourceActualIncomingNativeCapDescent001 SourceActualTwoCapPieceDiffeomorph001
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 4096
universe u

theorem outgoing762_global_regular_sensor (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    {n : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} d.disk n omega) (hn : 0<n)
    (g : ∀ _q : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (f : (capAttachmentBall x d) → ℝ) (C : Set (capAttachmentBall x d)) (hC : IsCompact C)
    (out : ∀ q∉C,f q=1)
    (sf : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q : (outgoingComplementOpen x d) => f q.val))
    (K : ℝ) (hK : 0<K)
    (bd : ∀ q v, abs (α:=ℝ) (mfderiv (𝓡 4) 𝓘(ℝ,ℝ) (fun q : (outgoingComplementOpen x d) => f q.val) q v) ≤
      K*Real.sqrt (actualOutgoingMetricTensor x d n hn g q v v)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ gX : SmoothMetric (n:=4) (ActualTwoCapComplement x d S.completion),
      (∀ (q : (outgoingComplementOpen x d)) (u v : TangentSpace (𝓡 4) q),
        gX.tensor (outgoingComplementInclusion x d S.completion q)
          (mfderiv (𝓡 4) (𝓡 4) (outgoingComplementInclusion x d S.completion) q u)
          (mfderiv (𝓡 4) (𝓡 4) (outgoingComplementInclusion x d S.completion) q v)=
            actualOutgoingMetricTensor x d n hn g q u v) →
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun z : ActualTwoCapComplement x d S.completion =>
        outgoing762FilledScalar x d S.completion f z.val) ∧
      ∀ z v, abs (α:=ℝ) (mfderiv (𝓡 4) 𝓘(ℝ,ℝ)
        (fun z : ActualTwoCapComplement x d S.completion => outgoing762FilledScalar x d S.completion f z.val) z v) ≤
          K*Real.sqrt (gX.tensor z v v) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := actualTwoCapAttachment_t2Space x d S.completion
  intro gX metric
  let H := outgoing762FilledScalar x d S.completion f
  let hr := fun z : ActualTwoCapComplement x d S.completion => H z.val
  let fr := fun q : (outgoingComplementOpen x d) => f q.val
  have read (q : (outgoingComplementOpen x d)) : hr (outgoingComplementInclusion x d S.completion q)=fr q :=
    outgoing762FilledScalar_readback x d S.completion f q.val
  have closed : IsClosed (originalFilledOutgoingAttachmentPoint x d S.completion '' C) :=
    (hC.image (filledOutgoingAttachmentPoint_open x d S.completion).continuous).isClosed
  have localSensor (z : ActualTwoCapComplement x d S.completion) :
      ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞ hr z ∧
      ∀ v,abs (α:=ℝ) (mfderiv (𝓡 4) 𝓘(ℝ,ℝ) hr z v)≤K*Real.sqrt (gX.tensor z v v) := by
    by_cases hz : z.val ∈ originalFilledOutgoingAttachmentPoint x d S.completion '' C
    · obtain ⟨a,_,ha⟩ := hz
      obtain ⟨q,_,qz⟩ := filledOutgoingCompletion_regularFibre x d S.completion a z ha
      subst z
      let y := outgoingComplementInclusion x d S.completion q
      let e := outgoingPieceDiffeomorph x d S.completion q
      have he : (e : (outgoingComplementOpen x d) → ActualTwoCapComplement x d S.completion)=
          outgoingComplementInclusion x d S.completion := funext (outgoingPieceDiffeomorph_apply x d S.completion q)
      have ht : y∈e.target := by
        rw [outgoingPieceDiffeomorph_target]
        exact ⟨q,rfl⟩
      have sinv : ContMDiffAt (𝓡 4) (𝓡 4) ∞ e.symm y :=
        (e.contMDiffOn_invFun y ht).contMDiffAt (e.open_target.mem_nhds ht)
      have eqc : hr =ᶠ[𝓝 y] (fr ∘ e.symm) := by
        filter_upwards [e.open_target.mem_nhds ht] with w hw
        calc
          hr w=hr (e (e.symm w)) := congrArg hr (e.right_inv hw).symm
          _=fr (e.symm w) := by rw [he];exact read _
      have shr : ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞ hr y :=
        ((sf (e.symm y)).comp y sinv).congr_of_eventuallyEq eqc
      refine ⟨shr,?_⟩
      intro v
      have qs : q∈e.source := outgoingPieceDiffeomorph_mem_source x d S.completion q q
      let L := (e.isLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ qs).mfderivToContinuousLinearEquiv (by simp)
      have surj : Surjective (mfderiv (𝓡 4) (𝓡 4) (outgoingComplementInclusion x d S.completion) q) := by
        rw [←he]
        exact L.surjective
      obtain ⟨v0,hv⟩ := surj v
      have si : ContMDiffAt (𝓡 4) (𝓡 4) ∞ (outgoingComplementInclusion x d S.completion) q := by
        rw [←he]
        exact (e.contMDiffOn_toFun q qs).contMDiffAt (e.open_source.mem_nhds qs)
      have compEq : hr ∘ outgoingComplementInclusion x d S.completion=fr := funext read
      have chain := mfderiv_comp q (shr.mdifferentiableAt (by simp)) (si.mdifferentiableAt (by simp))
      rw [compEq] at chain
      have scalar := congrArg (fun T=>T v0) chain
      change @Eq ℝ (mfderiv (𝓡 4) 𝓘(ℝ,ℝ) fr q v0)
        (mfderiv (𝓡 4) 𝓘(ℝ,ℝ) hr (outgoingComplementInclusion x d S.completion q)
          (mfderiv (𝓡 4) (𝓡 4) (outgoingComplementInclusion x d S.completion) q v0)) at scalar
      rw [hv] at scalar
      have cost := metric q v0 v0
      rw [hv] at cost
      rw [←scalar,cost]
      exact bd q v0
    · have eqc : hr =ᶠ[𝓝 z] (fun _=>1) := by
        filter_upwards [(closed.isOpen_compl.preimage continuous_subtype_val).mem_nhds hz] with w hw
        exact outgoing762FilledScalar_outside x d S.completion f C out w.val hw
      refine ⟨contMDiffAt_const.congr_of_eventuallyEq eqc,?_⟩
      intro v
      rw [eqc.mfderiv_eq (I:=𝓡 4) (I':=𝓘(ℝ,ℝ))]
      simp only [mfderiv_const,ContinuousLinearMap.comp_zero,zero_apply,abs_zero]
      exact mul_nonneg hK.le (Real.sqrt_nonneg _)
  exact ⟨fun z=>(localSensor z).1,fun z=>(localSensor z).2⟩
#print axioms outgoing762_global_regular_sensor
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
