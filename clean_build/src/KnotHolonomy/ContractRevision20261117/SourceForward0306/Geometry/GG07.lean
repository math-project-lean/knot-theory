import Original1023FullTuple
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
local instance p026GG07LocalBorelSpaceCapFilledCarrier : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩
open SourceUnknotNormalCoordinates SourceCapBranchedTopology SourceNativeDiskPositiveLift
open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeProductAngleCover
set_option allowUnsafeReducibility true in
attribute [local reducible] axisBox fullDisk
open SourceCapFilledDeckSmooth SourceCapFilledDeckPeriod
open SourceActualCapInteriorModel SourceActualCapInteriorMembership

open SourceOpenInclusionSmooth001

open SourceCapFilledCompact SourceCapFilledHausdorff

local instance (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G


open Geometry.GG02.Reentry1023

/-- Full actual native atlas laws on one retained literal finite GG06 selection.
No chart, metric, deck, or sign supplier is an additional SOURCE input. -/
def GG07Data (hn:0<n) :=
 Σ charts:GG06Data x d n S hn,NativeAtlasLaws (selected1023Atlas x d n S hn charts)

namespace GG07Data
variable {x d n S} {hn:0<n}

def charts (D:GG07Data x d n S hn):GG06Data x d n S hn:=D.1

def laws (D:GG07Data x d n S hn):NativeAtlasLaws (selected1023Atlas x d n S hn D.charts):=D.2

def native (D:GG07Data x d n S hn):NativeAtlasData (ActualTwoCapAttachment x d S.completion):=
 selected1023Atlas x d n S hn D.charts

def ofRegistered (A:GG06Data x d n S hn)
 (g:∀_z:CapFilledCarrier x d n,E4→L[ℝ]E4→L[ℝ]ℝ)
 (D5:GG05Data x d n S hn g A.beta):GG07Data x d n S hn:=
 ⟨A,selected1023Laws x d n S hn A g D5⟩

theorem ofRegistered_charts (A:GG06Data x d n S hn)
 (g:∀_z:CapFilledCarrier x d n,E4→L[ℝ]E4→L[ℝ]ℝ)
 (D5:GG05Data x d n S hn g A.beta):
 (ofRegistered A g D5).charts=A:=rfl

theorem literal_domain (D:GG07Data x d n S hn) (i:Fin D.charts.finite.size):
 D.native.domain i=(D.charts.chart i).domain:=rfl

theorem literal_projection (D:GG07Data x d n S hn) (i:Fin D.charts.finite.size):
 D.native.projection i=(D.charts.chart i).projection:=rfl

theorem actual_positive_lift (D:GG07Data x d n S hn)
 (i j:Fin D.charts.finite.size) (z w:E4)
 (hz:z∈(D.charts.chart i).domain) (hw:w∈(D.charts.chart j).domain)
 (same:(D.charts.chart i).projection z=(D.charts.chart j).projection w):
 ∃a:D.native.Arrow,D.native.sourceChart a=i ∧ D.native.targetChart a=j ∧
 z∈D.native.arrowDomain a ∧ D.native.arrow a z=w ∧
 0<LinearMap.det (D.native.derivative a z).toLinearEquiv.toLinearMap:=by
 obtain ⟨a,hi,hj,ha,hit⟩:=D.laws.lift_complete i j z w hz hw same
 exact ⟨a,hi,hj,ha,hit,D.laws.arrow_orientation a z ha⟩
end GG07Data

theorem exists_GG07Data_original_C0 (hS:S.GeometryConditions) (hn:0<n) (hInput:SourceEndpointContracts.Task0306.Input)
    (hAb:KnotHolonomy.FullContracts20261013.EndpointIndexContracts.AbelianBoundary S) (pos:PositiveNormalConvention S) (k:Circle) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    (∀p:Completion.Surface d.disk,
      0<n ∧ (n:ℝ)*(x.omega:ℝ)=((S.atlas.charts p).ell:ℝ)) ∧
    ∃ (g : ∀ _z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ)
      (sigma : Measure (CapFilledCarrier x d n)) (nu : Measure ClosedBall4)
      (W : TopologicalSpace.Opens (CapFilledCarrier x d n)) (V : TopologicalSpace.Opens ClosedBall4)
      (gamma : ℝ) (gX : SmoothMetric (n:=4) (ActualTwoCapComplement x d S.completion))
      (mu : Measure (ActualTwoCapAttachment x d S.completion)),
      ActualOutgoingPhysicalTuple x d n S hn k g sigma nu W V ∧
      0<gamma ∧ gamma<capAttachmentWidth x d ∧ gamma ≤ incomingMetricUniformWidth x d ∧
      ActualSameCapMetricRestrictions x d n S hn g gamma gX ∧
      mu = actualDirectPhysicalMeasure x d S gamma nu (incomingActualPhysicalMeasure x d S hn) ∧
      IsFiniteMeasure mu ∧ mu (actualTwoCapDivisor x d S.completion)=0 ∧ Measure.IsOpenPosMeasure mu ∧
      GG02Data x d n hn S g gamma ∧
      GG03Data x d n S hn g gamma ∧ GG05Data x d n S hn g gamma ∧ GG04BData x d n S hn g gamma ∧
      ∃D:GG07Data x d n S hn,D.charts.beta=gamma :=by
  let :=S.completion.ambientCharts
  let :=S.completion.ambientManifold
  let :=capFilledChartedSpace x d n hn
  let :=capFilledIsManifold x d n hn
  obtain ⟨integ,g,σ,ν,W,V,β,gX,μ,phys,hβ,hw,hb,res,meas,fin,nul,positive,D2,D3,D5,D4,A,eq,⟨L⟩⟩:=
    gg07_original1023_same_full_tuple x d n S hS hn hInput hAb pos k
  exact ⟨integ,g,σ,ν,W,V,β,gX,μ,phys,hβ,hw,hb,res,meas,fin,nul,positive,D2,D3,D5,D4,
    ⟨A,L⟩,eq⟩
#print axioms GG07Data.ofRegistered
#print axioms GG07Data.actual_positive_lift
#print axioms exists_GG07Data_original_C0
end KnotHolonomy.ContractRevision20261117.SourceForward0306
