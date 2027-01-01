import Primitive1085Orbit
import Positive1076SeedV2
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



def actual1085Chart (hn:0<n) (D:GG07Data x d n S hn) (i:Fin D.charts.finite.size):
 GC10Primitive1085.Chart (ActualTwoCapAttachment x d S.completion) where
 domain:=(D.charts.chart i).domain
 domain_open:=(D.charts.chart i).domain_open
 projection:=(D.charts.chart i).projection
 projection_continuous:=(D.charts.chart i).projection_continuous
 projection_open:=(D.charts.chart i).projection_open
 order:=(D.charts.chart i).order
 order_pos:=(D.charts.chart i).order_pos
 deck:=(D.charts.chart i).deck
 deck_mem:=(D.charts.chart i).deck_mem
 deck_zero:=(D.charts.chart i).deck_zero
 deck_add:=(D.charts.chart i).deck_add
 deck_projection:=(D.charts.chart i).deck_projection
 projection_fibres:=(D.charts.chart i).projection_fibres
 deck_smooth:=(D.charts.chart i).deck_smooth

def actual1085Atlas (hn:0<n) (D:GG07Data x d n S hn):
 GC10Primitive1085.Atlas (ActualTwoCapAttachment x d S.completion) D.charts.finite.size where
 chart:=actual1085Chart x d n S hn D
 covers:=D.charts.covers
 lift:=by
  intro i j z w hz hw same
  obtain ⟨a,hi,hj,ha,hit⟩:=D.laws.lift_complete i j z w hz hw same
  change a.sourceChart=i at hi
  change a.targetChart=j at hj
  refine ⟨a.map,ha,hit,?_,?_,a.smooth,?_⟩
  · simpa only [actual1085Chart,hi] using a.source_subset
  · simpa only [actual1085Chart,hj] using a.target_subset
  · intro y hy
    simpa only [actual1085Chart,hi,hj] using a.projection_eq y hy

theorem actual1085_orbit_seed (hn:0<n) (D:GG07Data x d n S hn)
 (i:Fin D.charts.finite.size) (z:E4) (hz:z∈(D.charts.chart i).domain):
 ∃(K:Set E4)(f:E4→ℝ),IsCompact K ∧ K⊆(D.charts.chart i).domain ∧
  ContMDiff 𝓘(ℝ,E4) 𝓘(ℝ,ℝ) ∞ f ∧ (∀y,f y∈Icc 0 1) ∧
  (∀a:ZMod (D.charts.chart i).order,f ((D.charts.chart i).deck a z)=1) ∧
  (∀y∉K,f y=0) :=
 GC10Primitive1085.orbit_bump (actual1085Chart x d n S hn D i) z hz
#print axioms actual1085Atlas
#print axioms actual1085_orbit_seed
end KnotHolonomy.ContractRevision20261117.SourceForward0306
