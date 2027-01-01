import Retained1036LocalSlotsV2

set_option maxHeartbeats 8000000
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.G5R812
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


open SourceActualIncomingMetricRestriction001 SourceActualIncomingGlobalMetric001
open SourceActualIncomingNativeCapDescent001 SourceActualIncomingNativeCapGauge001
namespace GG08Reentry1036
open GG25Canonical Filter

open GG08Reentry1033

theorem retained1036_same_gX_local_slots (hn:0<n) (hS:S.GeometryConditions) (β:ℝ)
 (g:∀_z:CapFilledCarrier x d n,E4→L[ℝ]E4→L[ℝ]ℝ) (p:Completion.Surface d.disk)
 (γ:E4→E4) (l:E4 → retainedOriginalComplementOpen x d S.completion β)
 (U:Set E4) (oU:IsOpen U) (t:E4) (ht:t∈U)
 (off:∀s∈U,γ s∈OffAxisSource n (S.atlas.charts p).chart)
 (post:∀s∈U,(actualRetainedOriginalPoint x d n S β (l s)).val=
  uniformizingMap S.completion n (S.atlas.charts p).chart (γ s))
 (hd:DifferentiableAt ℝ γ t) :
 let :=S.completion.ambientCharts
 let :=S.completion.ambientManifold
 let :=capFilledChartedSpace x d n hn
 let :=capFilledIsManifold x d n hn
 ∀gX:SmoothMetric (n:=4) (ActualTwoCapComplement x d S.completion),
 ActualSameCapMetricRestrictions x d n S hn g β gX →
 MDifferentiableAt (𝓡 4) (𝓡 4) l t →∀u v:E4,
 gX.tensor (retainedOriginalComplementInclusion x d S.completion β (l t))
  (mfderiv (𝓡 4) (𝓡 4) (retainedOriginalComplementInclusion x d S.completion β) (l t)
    (mfderiv (𝓡 4) (𝓡 4) l t u))
  (mfderiv (𝓡 4) (𝓡 4) (retainedOriginalComplementInclusion x d S.completion β) (l t)
    (mfderiv (𝓡 4) (𝓡 4) l t v)) =
 actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p)
  (γ t) (fderiv ℝ γ t u) (fderiv ℝ γ t v) :=by
 let :=S.completion.ambientCharts
 let :=S.completion.ambientManifold
 let :=capFilledChartedSpace x d n hn
 let :=capFilledIsManifold x d n hn
 dsimp only
 intro gX res hl u v
 let F:=actualRetainedOriginalPoint x d n S β
 have orig:=retained1036_local_original_slots x d n S hS p γ (F ∘ l) U oU t ht off post hd u v
 rw [mfderiv_comp t ((actualRetainedOriginalPoint_smooth x d n S β).contMDiffAt.mdifferentiableAt (by simp)) hl] at orig
 exact (retained1033_same_gX_two_slots x d n S hn β g gX res (l t)
  (mfderiv (𝓡 4) (𝓡 4) l t u) (mfderiv (𝓡 4) (𝓡 4) l t v)).trans orig
#print axioms retained1036_same_gX_local_slots
end GG08Reentry1036
end KnotHolonomy.ContractRevision20261117.SourceForward0306
