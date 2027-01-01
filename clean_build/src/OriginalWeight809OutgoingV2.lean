import OriginalWeight809SC02
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.OriginalWeight809
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Outgoing809
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Repair809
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
open SourceInteriorEuclideanCharts
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.OriginalWeight809.Native911
/-- This is exactly the original outgoing minus calibration, not an orientation chosen from P. -/
def actual950OutgoingWeight (hn:0<n) (q:actual962FullPiece x d n) (v:E4):ℝ:=
 -sc02ChartSign x d n hn (actual962Interior x d n hn q) v

theorem actual950_outgoing_weight_data (hn:0<n) (q:actual962FullPiece x d n):
 ContinuousOn (actual950OutgoingWeight x d n hn q) (actual962Chart x d n hn q).source ∧
 ∀v∈(actual962Chart x d n hn q).source,actual950OutgoingWeight x d n hn q v≠0 :=by
 let :=capInteriorEuclideanChartedSpace x d n hn
 let r:=actual962Interior x d n hn q
 have src:(actual962Chart x d n hn q).source ⊆ (sc02Chart x d n hn r).target:=by
  intro z hz
  have h:z∈(outgoing870InverseChartPartial x d n hn r).source:=hz
  rw [outgoing870_inverse_chart_source] at h
  let R:=outgoing870ChartPartial x d n hn r
  have hh:=R.map_target h
  change R.symm z∈(extChartAt 𝓘(ℝ,E4) r).source at hh
  rw [extChartAt_source] at hh
  have hit:sc02Chart x d n hn r (R.symm z)∈(sc02Chart x d n hn r).target:=(sc02Chart x d n hn r).map_source hh
  change R (R.symm z)∈(sc02Chart x d n hn r).target at hit
  exact (R.right_inv h) ▸ hit
 constructor
 · exact ((sc02ChartSign_continuous x d n hn r).mono src).neg
 · intro v _ hz
   have eq:=sc02ChartSign_square x d n hn r v
   change -(sc02ChartSign x d n hn r v)=0 at hz
   rw [neg_eq_zero.mp hz] at eq
   norm_num at eq
#print axioms actual950_outgoing_weight_data
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.OriginalWeight809
