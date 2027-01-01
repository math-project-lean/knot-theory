import Cap1014NormalRatio
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1017
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06.Rescue809
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.RetainedRepair809
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceCapBranchedCarrier SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001 SourceActualTwoCapGluing001
open SourceActualTwoCapComplement SourceActualTwoCapShrunkCover
open GG01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk) (n : ℕ)
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapDivisor001
open KnotHolonomy.ContractRevision20261109.SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open KnotHolonomy.Geometry KnotHolonomy.ContractRevision20261020.PositiveWeightSupply Completion
open Manifold
open scoped ContDiff Manifold
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open GG13 GG17
open MeasureTheory
universe u
variable (S : ASDSetup.Raw.{u} d.disk n x.omega)
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.Development ReferenceConnection SingularAnalysis.NormalCone
open GG13CoverNative GG17 GG20 GG24 GG25Canonical
open KnotHolonomy.ContractRevision20261109.SourceNativeProductAngleCover
open KnotHolonomy.ContractRevision20261020 NativeOriginalConeCoverMetric NativeNormalCoverMetricRegularity
open ASDNormalConventions SourceCapBranchedCarrier SourceActualSeifertCap

open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapMetricPieces001
open GG06 GG25Canonical
open SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
open KnotHolonomy.ContractRevision20261110.SourceActualCapOrdinaryMetric001
open scoped BigOperators
open SourceActualTwoCapMeasurePartition SourceActualIncomingMetricWindows001
open SourceActualIncomingPhysicalMeasure001 SourceActualIncomingMetricDescent001
open SourceActualTwoCapMetricPieces001 SourceActualCapOrdinaryMetric001
open SourceActualTwoCapMetricRefinement002
open KnotHolonomy.ContractRevision20261111
open SourceActualTwoCapMeasureTransport001 SourceActualOutgoingMeasureSeam004
open SourceActualIncomingMeasureSeam005 SourceActualTwoCapDirectFiniteMeasure001
open SourceActualTwoCapActualPhysicalMeasure006 SourceActualTwoCapPieceDiffeomorph001

open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩
open SourceUnknotNormalCoordinates SourceCapBranchedTopology SourceNativeDiskPositiveLift
open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeProductAngleCover
set_option allowUnsafeReducibility true in
attribute [local reducible] axisBox fullDisk
open SourceCapFilledDeckSmooth SourceCapFilledDeckPeriod
open SourceActualCapInteriorModel SourceActualCapInteriorMembership

open SourceOpenInclusionSmooth001

open SourceCapFilledCompact SourceCapFilledHausdorff

local instance (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G
open SourceActualCapCyclicCover



open SourceActualBallSmoothAtlas SourceActualBallSmoothInclusion SourceCapFilledChartEmbedding
open SourceCapHalfspaceModel SourceInteriorEuclideanCharts SourceCapFilledChartedSpace


open SourceSmoothCollarInclusions SourceActualTwoCapSmooth001




open GG02.OriginalFrame809 GG06.Reentry981
open GG02.Reentry984
open KnotHolonomy.ContractRevision20261029.ActualCollarFrameVolume
theorem ordinary1017_parameter_smooth
 (q:capAttachmentOriginalPiece x d S.completion) (side:Bool) (z:E4)
 (k:E4→UnitS3 × capAttachmentTimeOpen x d):
 letI:=S.completion.ambientCharts
 letI:=S.completion.ambientManifold
 letI:=S.completion.ambientT2
 z∈(retained949OrdinaryParameter x d n S q).source →
 (originalCollarAmbient x d S.completion side) ∘ k =ᶠ[𝓝 z]
   (retained949OrdinaryParameter x d n S q) →
 ContMDiffAt 𝓘(ℝ,E4) ambientEndModel ∞ k z :=by
 let :=S.completion.ambientCharts
 let :=S.completion.ambientManifold
 let :=S.completion.ambientT2
 intro hz same
 let F:=actualOriginalSideBandDiffeomorph x d S.completion side
 let K:=F ∘ k
 let B:=actualOriginalSideBand x d S.completion side
 let P₀:=capAttachmentOriginalPiece x d S.completion
 have smooth:ContMDiffAt 𝓘(ℝ,E4) (𝓡 4) ∞ (fun t=>(K t).val.val) z:=by
  have hf:=(retained949OrdinaryParameter x d n S q).contMDiffOn_toFun.contMDiffAt
   ((retained949OrdinaryParameter x d n S q).open_source.mem_nhds hz)
  apply hf.congr_of_eventuallyEq
  exact same
 have cp:ContMDiffAt _ (𝓡 4) ∞ (fun t=>(K t).val) z:=
  (ContMDiffAt.subtypeVal_comp_iff P₀ (fun t=>(K t).val) z).mp smooth
 have cb:ContMDiffAt _ (𝓡 4) ∞ K z:=
  (ContMDiffAt.subtypeVal_comp_iff B K z).mp cp
 have h:=F.symm.contMDiff.contMDiffAt.comp z cb
 exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun t=>(F.symm_apply_apply (k t)).symm))
#print axioms ordinary1017_parameter_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1017
