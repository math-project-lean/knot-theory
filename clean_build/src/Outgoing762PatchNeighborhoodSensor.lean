import Outgoing760SameR013OrdinarySensor
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110
open SourceActualIncomingBallNative001 SourceActualIncomingUnknotCollar001
open SourceActualIncomingGlobalMetric001 SourceActualIncomingMetricDeck001

open KnotHolonomy.ContractRevision20261109
open SourceActualSeifertCap SourceCapBranchedCarrier SourceCapBranchedTopology
open SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open SourceCapFilledCompact SourceCapFilledDeckSmooth SourceCapFilledDeckPeriod


open SourceActualCapOrdinaryMetric001 SourceActualTwoCapComplement
open SourceActualCapAttachment
open KnotHolonomy.ContractRevision20261111.SourceActualOutgoingMeasureSeam004
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMeasureTransport001
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
universe u
local instance (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) : MeasurableSpace (CapFilledCarrier x d n) := borel _

theorem outgoing762_patch_neighborhood_sensor (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ)) (hn : 0<n) (k : Circle) (y : capAttachmentBall x d)
    (U : Set (capAttachmentBall x d)) (hU : IsOpen U) (hy : y∈U)
    (g : ∀ _q : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (sigma : Measure (CapFilledCarrier x d n)) (nu : Measure ClosedBall4)
    (W : TopologicalSpace.Opens (CapFilledCarrier x d n)) (V : TopologicalSpace.Opens ClosedBall4)
    (tuple : ActualOutgoingPhysicalTuple x d n S hn k g sigma nu W V) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ∃ (f : capAttachmentBall x d → ℝ) (C : Set (capAttachmentBall x d)) (K : ℝ),
      Continuous f ∧ f y=0 ∧ IsCompact C ∧ C⊆U ∧ (∀ q∉C,f q=1) ∧ 0<K ∧
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q : outgoingComplementOpen x d=>f q.val) ∧
      ∀ q v,abs (α:=ℝ) (mfderiv (𝓡 4) 𝓘(ℝ,ℝ) (fun q : outgoingComplementOpen x d=>f q.val) q v) ≤
        K*Real.sqrt (actualOutgoingMetricTensor x d n hn g q v v) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  let i := outgoingAttachmentClosedPoint x d
  have oi := outgoingAttachmentClosedPoint_isOpenEmbedding x d
  obtain ⟨F,f,C,K,sF,cf,pull,inv,fy,hC,cU,out,hK,bd,sf,bdf⟩ :=
    outgoing760_sameR013_ordinary_sensor x d n S hn k (i y) (i '' U)
      (oi.isOpenMap U hU) ⟨y,hy,rfl⟩ g sigma nu W V tuple
  have subR : C⊆range i := cU.trans (image_subset_range _ _)
  have preC : IsCompact (i ⁻¹' C) := by
    apply oi.isEmbedding.isCompact_iff.mpr
    rw [image_preimage_eq_inter_range,inter_eq_left.mpr subR]
    exact hC
  refine ⟨f ∘ i,i ⁻¹' C,K,cf.comp oi.continuous,fy,preC,?_,?_,hK,?_,?_⟩
  · intro q hq
    obtain ⟨r,hr,eq⟩ := cU hq
    exact oi.injective eq ▸ hr
  · intro q hq
    exact out (i q) hq
  · exact sf
  · exact bdf
#print axioms outgoing762_patch_neighborhood_sensor
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
