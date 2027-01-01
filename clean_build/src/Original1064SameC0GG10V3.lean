import GG10Facing1064CapImages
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


open Geometry.GG02 SourceActualCapEvenlyCovered
open scoped ENNReal
open SourceActualIncomingBallNative001
local instance : MeasurableSpace incomingCapBall := borel _
local instance : BorelSpace incomingCapBall := ⟨rfl⟩

theorem gg09_1064_same_original_C0_GG10 (hS:S.GeometryConditions) (hn:0<n)
 (hInput:SourceEndpointContracts.Task0306.Input)
 (hAb:KnotHolonomy.FullContracts20261013.EndpointIndexContracts.AbelianBoundary S)
 (pos:PositiveNormalConvention S) (k:Circle) :
 let :=S.completion.ambientCharts
 let :=S.completion.ambientManifold
 let :=capFilledChartedSpace x d n hn
 let :=capFilledIsManifold x d n hn
 ∃(g:∀_z:CapFilledCarrier x d n,E4→L[ℝ]E4→L[ℝ]ℝ)
  (sigma:Measure (CapFilledCarrier x d n))(nu:Measure ClosedBall4)
  (W:TopologicalSpace.Opens (CapFilledCarrier x d n))(V:TopologicalSpace.Opens ClosedBall4)
  (beta:ℝ)(gX:SmoothMetric (n:=4) (ActualTwoCapComplement x d S.completion))
  (mu:Measure (ActualTwoCapAttachment x d S.completion)),
  ActualOutgoingPhysicalTuple x d n S hn k g sigma nu W V ∧
  0<beta ∧ beta<capAttachmentWidth x d ∧ beta ≤ incomingMetricUniformWidth x d ∧
  ActualSameCapMetricRestrictions x d n S hn g beta gX ∧
  mu=actualDirectPhysicalMeasure x d S beta nu (incomingActualPhysicalMeasure x d S hn) ∧
  ∃D:GG07Data x d n S hn,D.charts.beta=beta ∧
   ∃M:GG08Data x d n S hn g D,GG08Data.actual1049RegularLaw x d n S hn g D M gX ∧
    ∃_N:GG09Data x d n S hn g sigma nu D M,
     actualIncomingMeasureOnX x d S.completion (incomingActualPhysicalMeasure x d S hn)
      (actualTwoCapDivisor x d S.completion)=0 ∧
     actualOutgoingMeasureOnX x d S.completion nu (actualTwoCapDivisor x d S.completion)=0 :=by
 let :=S.completion.ambientCharts
 let :=S.completion.ambientManifold
 let :=capFilledChartedSpace x d n hn
 let :=capFilledIsManifold x d n hn
 let :=S.completion.ambientT2
 obtain ⟨_integ,g,σ,ν,W,V,β,gX,μ,phys,hβ,hw,hb,res,meas,_fin,_nul,_positive,
  _D2,_D3,_D5,_D4,D,eq,_metric,_coherent,M,slots⟩:=
  gg08_1049_same_original_C0 x d n S hS hn hInput hAb pos k
 let N:GG09Data x d n S hn g σ ν D M:=GG09Data.ofSameWitness x d n S hn k g σ ν W V phys D M
 exact ⟨g,σ,ν,W,V,β,gX,μ,phys,hβ,hw,hb,res,meas,D,eq,M,slots,N,
  gg10_1064_actual_cap_images x d n S hn g σ ν D M N⟩
#print axioms gg09_1064_same_original_C0_GG10
end KnotHolonomy.ContractRevision20261117.SourceForward0306
