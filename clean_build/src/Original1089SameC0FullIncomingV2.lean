import Original1089SameC0IncomingV2
import Incoming1089FullPatch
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


open GG09Selected1061
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩

theorem gg11_1089_same_original_C0_full_incoming (hS:S.GeometryConditions) (hn:0<n)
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
    ∃_T:GG10Data x d n S hn g sigma nu beta mu D M,
     ∃_P:Native1087Data x d n S hn D,
      (∀(i:Fin D.charts.finite.size)(center:incomingCapBall),
       D.charts.finite.index i=Sum.inr (Sum.inl center) →
       mu.restrict (actualMeasureIncoming x d S.completion)=
        actualIncomingMeasureOnX x d S.completion (incoming1089SelectedGram x d n S hn g D M i center) ∧
       ∀B:Set (ActualTwoCapAttachment x d S.completion),
        mu (B∩actualMeasureIncoming x d S.completion)=
         incoming1089SelectedGram x d n S hn g D M i center
          ((leftInclusion (actualTwoCapOverlap x d S.completion) ∘ Sum.inr) ⁻¹' B)) ∧
      ∀center:incomingCapBall,
       mu.restrict (actualMeasureIncoming x d S.completion)=
        actualIncomingMeasureOnX x d S.completion (incoming1089FullGram x d n S hn center) :=by
 let :=S.completion.ambientCharts
 let :=S.completion.ambientManifold
 let :=capFilledChartedSpace x d n hn
 let :=capFilledIsManifold x d n hn
 obtain ⟨g,σ,ν,W,V,β,gX,μ,phys,hβ,hw,hb,res,meas,D,eq,M,slots,T,P,selected⟩:=
  gg11_1089_same_original_C0_incoming x d n S hS hn hInput hAb pos k
 exact ⟨g,σ,ν,W,V,β,gX,μ,phys,hβ,hw,hb,res,meas,D,eq,M,slots,T,P,selected,
  fun center=>incoming1089_full_patch x d n S hn β ν μ meas center⟩
#print axioms gg11_1089_same_original_C0_full_incoming
end KnotHolonomy.ContractRevision20261117.SourceForward0306
