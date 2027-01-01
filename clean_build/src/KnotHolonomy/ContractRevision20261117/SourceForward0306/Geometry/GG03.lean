import Incoming844CompleteWindowV2
import Outgoing844CompleteWindowV2
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
open Set Function Filter Topology MeasureTheory Manifold Bundle
open scoped Topology ENNReal Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry Geometry.GG02 Geometry.GG01 Geometry.GG13 Geometry.GG25Canonical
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
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ))
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

open SourceCapFilledCompact SourceCapFilledHausdorff SourceCapBranchedTopology SourceActualCapEvenlyCovered
open KnotHolonomy.ContractRevision20261110.SourceActualCapProjectionMetric001
open UniformSpace
local instance (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G
local instance : MeasurableSpace (ActualTwoCapComplement x d S.completion) :=
  inferInstanceAs (MeasurableSpace ↥(actualTwoCapComplementOpen x d S.completion))
local instance : BorelSpace (ActualTwoCapComplement x d S.completion) :=
  inferInstanceAs (BorelSpace ↥(actualTwoCapComplementOpen x d S.completion))
open SourceActualTwoCapDivisor001


open GG01 GG25Canonical GG13 GG13CoverNative ASDNormalConventions
structure GG03Data (hn:0<n) (g:∀_z:CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ) (gamma:ℝ) : Prop where
  incoming : letI:=S.completion.ambientCharts
             letI:=S.completion.ambientManifold
             ∀(p:Completion.Surface d.disk) (a:axisPlane),a.val∈(S.atlas.charts p).chart.chart.source →
    ∀b:UnitS3 × capAttachmentTimeOpen x d,(S.atlas.charts p).chart.chart a.val=originalCollarAmbient x d S.completion false b →
      b.2.val<gamma → Incoming844CompleteWindow x d n S hn gamma p a
  outgoing : letI:=S.completion.ambientCharts
             letI:=S.completion.ambientManifold
             ∀(p:Completion.Surface d.disk) (a:axisPlane),a.val∈(S.atlas.charts p).chart.chart.source →
    ∀b:UnitS3 × capAttachmentTimeOpen x d,(S.atlas.charts p).chart.chart a.val=originalCollarAmbient x d S.completion true b →
      b.2.val<gamma → Outgoing844CompleteWindow x d n S hn g gamma p a
theorem GG03Data.ofPhysical (hS:S.GeometryConditions) (hn:0<n) (k:Circle)
    (g:∀_z:CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (sigma:Measure (CapFilledCarrier x d n)) (nu:Measure ClosedBall4) (W0:TopologicalSpace.Opens (CapFilledCarrier x d n)) (V0:TopologicalSpace.Opens ClosedBall4)
    (gamma:ℝ) (phys:ActualOutgoingPhysicalTuple x d n S hn k g sigma nu W0 V0)
    (D1:GG01Data x d n hn S) (D2:GG02Data x d n hn S g gamma) : GG03Data x d n S hn g gamma:=by
  letI:=S.completion.ambientCharts
  letI:=S.completion.ambientManifold
  constructor
  · intro p a ha b hb ins
    exact incoming844_on_registered_window x d n S hS hn gamma p a (incoming838_actual_window x d n S hS hn D1 g gamma D2 p a ha b hb ins)
  · intro p a ha b hb ins
    exact outgoing844_on_registered_window x d n S hS hn g gamma p a (outgoing838_actual_window x d n S hS hn k D1 g sigma nu W0 V0 phys gamma D2 p a ha b hb ins)
theorem exists_GG03Data_actual_same_witness (hS:S.GeometryConditions) (hn:0<n) (pos:PositiveNormalConvention S) (k:Circle) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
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
      GG03Data x d n S hn g gamma:=by
  letI:=S.completion.ambientCharts
  letI:=S.completion.ambientManifold
  letI:=capFilledChartedSpace x d n hn
  letI:=capFilledIsManifold x d n hn
  obtain ⟨g,sigma,nu,W,V,gamma,gX,mu,phys,hg,hw,hb,res,meas,fin,nul,pm,_⟩:=exact013PhysicalFullMetricOrbitCoversInCompletion x d n S hS hn k
  have D1:=GG01Data.ofActual x d n hn S hS pos
  have D2:=GG02Data.ofPhysical x d n S hS hn k g sigma nu W V gamma gX phys res
  exact ⟨g,sigma,nu,W,V,gamma,gX,mu,phys,hg,hw,hb,res,meas,fin,nul,pm,D2,GG03Data.ofPhysical x d n S hS hn k g sigma nu W V gamma phys D1 D2⟩
#print axioms GG03Data.ofPhysical
#print axioms exists_GG03Data_actual_same_witness
end KnotHolonomy.ContractRevision20261117.SourceForward0306
