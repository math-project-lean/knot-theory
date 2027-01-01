import Outgoing1096CornerContinuous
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

open Geometry.GG02.Outgoing809

open Geometry.GG02.OriginalWeight809 Geometry.GG02.Reentry983


open Geometry.GG02.Repair809 SourceCornerChartMeasure

open GG08Reentry1030

theorem outgoing1096_raw_pushforward (hn:0<n) (k:Circle)
 (g:∀_z:CapFilledCarrier x d n,E4→L[ℝ]E4→L[ℝ]ℝ)
 (sigma:Measure (CapFilledCarrier x d n)) (nu:Measure ClosedBall4)
 (W:TopologicalSpace.Opens (CapFilledCarrier x d n)) (V:TopologicalSpace.Opens ClosedBall4)
 (phys:ActualOutgoingPhysicalTuple x d n S hn k g sigma nu W V)
 (q:actual962FullPiece x d n) (fixed:capFilledPositiveDeck x d n q.val=q.val):
 let :=capFilledChartedSpace x d n hn
 let :=capFilledIsManifold x d n hn
 sigma.restrict (outgoing1093Region x d n S hn q)=
 Measure.map (actual962Chart x d n hn q)
  ((volume.restrict ((actual962Chart x d n hn q).source ∩
    (actual962Chart x d n hn q) ⁻¹' outgoing1093Region x d n S hn q)).withDensity
   (gg09_1048GramDensity (outgoing1030Tensor x d n hn g q))) :=by
 let :=capFilledChartedSpace x d n hn
 let :=capFilledIsManifold x d n hn
 let j:=actual962Chart x d n hn q
 let C:=cornerChartTarget (𝓡∂4) q.val
 let p:=cornerChartPoint (𝓡∂4) q.val
 let Z:=outgoing1093Region x d n S hn q
 let D:=j.source ∩ j ⁻¹' Z
 let rho:=cornerChartDensity (𝓡∂4) (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g q.val
 let den:=gg09_1048GramDensity (outgoing1030Tensor x d n hn g q)
 have cm:MeasurableSet C:=cornerChartTarget_measurable (𝓡∂4) q.val
 have zm:MeasurableSet Z:=(outgoing1093_region_open x d n S hn q fixed).measurableSet
 have dm:MeasurableSet D:=(j.continuousOn.isOpen_inter_preimage j.open_source
  (outgoing1093_region_open x d n S hn q fixed)).measurableSet
 have pc:AEMeasurable p (volume.restrict C):=
  (outgoing1096_corner_continuous x d n hn q).aemeasurable cm
 have pw:AEMeasurable p ((volume.restrict C).withDensity rho):=
  pc.mono_ac (withDensity_absolutelyContinuous _ _)
 have sets:p ⁻¹' Z ∩ C=D:=by
  rw [Set.inter_comm]
  exact outgoing1096_active_preimage x d n S hn q fixed
 rw [outgoing1094_sigma_sign_corner x d n S hn k g sigma nu W V phys q fixed]
 change (Measure.map p ((volume.restrict C).withDensity rho)).restrict Z=
  Measure.map j ((volume.restrict D).withDensity den)
 rw [ae1096_restrict_map pw zm,restrict_withDensity',Measure.restrict_restrict' cm,sets]
 have de:(volume.restrict D).withDensity rho=(volume.restrict D).withDensity den:=by
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem dm] with y hy
  exact outgoing1095_raw_gram_density x d n hn g q y hy.1
 rw [de]
 apply Measure.map_congr
 apply (withDensity_absolutelyContinuous (volume.restrict D) den).ae_le
 filter_upwards [ae_restrict_mem dm] with y hy
 exact (outgoing1094_raw_corner_point x d n hn q y hy.1).symm
#print axioms outgoing1096_raw_pushforward
end KnotHolonomy.ContractRevision20261117.SourceForward0306
