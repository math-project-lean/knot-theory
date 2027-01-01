import GG05Actual894Incoming
import GG05Actual894OutgoingV2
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

open GC03 GC06
open Geometry.GP01 KnotHolonomy.Geometry Completion
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open KnotHolonomy.FullContracts20261013 ASDGeometry
open Geometry.GG17 Geometry.GG13CoverNative Geometry.GG20 Geometry.GG24
set_option allowUnsafeReducibility true in
attribute [local reducible] IncomingNativeFilledSeam ActualOutgoingFilledSeam
set_option warn.classDefReducibility false in
attribute [local instance] incomingNativeSeamTopology
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverMetricRegularity
open SourceActualCapInteriorModel SourceActualCapInteriorMembership
set_option allowUnsafeReducibility true in
attribute [local reducible] punctBox axisPlane axisBox fullDisk
open Geometry.GG02 GC03 GC06
def Incoming894ActualDiffeo (p:Completion.Surface d.disk) (a:axisPlane):Prop:=
   letI:=S.completion.ambientCharts
   letI:=S.completion.ambientManifold
   ∃δ:ℝ,0<δ ∧ ∃L:C(axisBox a δ,IncomingNativeFilledSeam x d n),
   ∃op:IsOpenEmbedding (fun q=>incoming773LiftPoint x d n (L q)),
   (∀q,originalCollarAmbient x d S.completion false (L q).val.1=uniformizingMap S.completion n (S.atlas.charts p).chart (originalBoxPos q)) ∧
   ∀q₀:axisBox a δ,
   let es:=original891SourceFrame
   let et:=original891TargetFrame
   let s:=fun q:axisBox a δ=>es.symm (originalBoxPos q)
   let t:=fun q:axisBox a δ=>incoming773LiftPoint x d n (L q)
   let j:=incoming872CoordinateChart (t q₀) et
   let E:=coordinate880Partial q₀ s (es.symm.toHomeomorph.isOpenEmbedding.comp (original786_fullBox_openEmbedding a δ)) t op j
   ∃A:Set (Coord 4),IsOpen A ∧ s q₀∈A ∧
   ContMDiffOn 𝓘(ℝ,Model 4) 𝓘(ℝ,E4) ∞ (native895Forward es E j) (es '' A) ∧
   ContMDiffOn 𝓘(ℝ,E4) 𝓘(ℝ,Model 4) ∞ (native895Inverse es E j) (j '' (E '' A)) ∧
   IsOpen (es '' A) ∧ IsOpen (j '' (E '' A)) ∧
   LeftInvOn (native895Inverse es E j) (native895Forward es E j) (es '' A) ∧
   RightInvOn (native895Inverse es E j) (native895Forward es E j) (j '' (E '' A)) ∧
   (∀z∈A,
     (fderiv ℝ E.symm (E z)).comp (fderiv ℝ E z)=ContinuousLinearMap.id ℝ (Coord 4) ∧
     (fderiv ℝ E z).comp (fderiv ℝ E.symm (E z))=ContinuousLinearMap.id ℝ (Coord 4))
def Outgoing894ActualDiffeo (hn:0<n) (p:Completion.Surface d.disk) (a:axisPlane):Prop:=
   letI:=S.completion.ambientCharts
   letI:=S.completion.ambientManifold
   letI:=capFilledChartedSpace x d n hn
   letI:=capFilledIsManifold x d n hn
   ∃δ:ℝ,0<δ ∧ ∃L:C(axisBox a δ,ActualOutgoingFilledSeam x d n),
   ∃op:IsOpenEmbedding (fun q=>(L q).val.2),
   (∀q,originalCollarAmbient x d S.completion true (L q).val.1=uniformizingMap S.completion n (S.atlas.charts p).chart (originalBoxPos q)) ∧
   ∀q₀:axisBox a δ,
   let es:=original891SourceFrame
   let et:=original891TargetFrame
   let s:=fun q:axisBox a δ=>es.symm (originalBoxPos q)
   let _t:=fun q:axisBox a δ=>(L q).val.2
   let j:=outgoing877CoordinateChart x d n hn (outgoing865SameInteriorLift x d n hn L q₀) et
   let E:=outgoing884Pair x d n hn a δ L op q₀ es et
   ∃A:Set (Coord 4),IsOpen A ∧ s q₀∈A ∧
   ContMDiffOn 𝓘(ℝ,Model 4) (𝓡∂4) ∞ (native895Forward es E j) (es '' A) ∧
   ContMDiffOn (𝓡∂4) 𝓘(ℝ,Model 4) ∞ (native895Inverse es E j) (j '' (E '' A)) ∧
   IsOpen (es '' A) ∧ IsOpen (j '' (E '' A)) ∧
   LeftInvOn (native895Inverse es E j) (native895Forward es E j) (es '' A) ∧
   RightInvOn (native895Inverse es E j) (native895Forward es E j) (j '' (E '' A)) ∧
   (∀z∈A,
     (fderiv ℝ E.symm (E z)).comp (fderiv ℝ E z)=ContinuousLinearMap.id ℝ (Coord 4) ∧
     (fderiv ℝ E z).comp (fderiv ℝ E.symm (E z))=ContinuousLinearMap.id ℝ (Coord 4))
theorem gg05_894_original_C0_same_R013 (hS:S.GeometryConditions) (hn:0<n) (_hInput:SourceEndpointContracts.Task0306.Input)
    (_hAb:KnotHolonomy.FullContracts20261013.EndpointIndexContracts.AbelianBoundary S) (pos:PositiveNormalConvention S) (k:Circle) :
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
      GG03Data x d n S hn g gamma ∧ GG04BData x d n S hn g gamma ∧
      (∀(p:Completion.Surface d.disk) (a:axisPlane),a.val∈(S.atlas.charts p).chart.chart.source →
      ∀b:UnitS3 × capAttachmentTimeOpen x d,(S.atlas.charts p).chart.chart a.val=originalCollarAmbient x d S.completion false b →
      b.2.val<gamma → Incoming894ActualDiffeo x d n S p a) ∧
      (∀(p:Completion.Surface d.disk) (a:axisPlane),a.val∈(S.atlas.charts p).chart.chart.source →
      ∀b:UnitS3 × capAttachmentTimeOpen x d,(S.atlas.charts p).chart.chart a.val=originalCollarAmbient x d S.completion true b →
      b.2.val<gamma → Outgoing894ActualDiffeo x d n S hn p a):=by
  letI:=S.completion.ambientCharts
  letI:=S.completion.ambientManifold
  letI:=capFilledChartedSpace x d n hn
  letI:=capFilledIsManifold x d n hn
  obtain ⟨integrality,g,σ,ν,W,V,β,gX,μ,phys,hβ,hw,hb,res,meas,fin,nul,pm,D2,D3,D4⟩:=
    exists_GG04BData_original_C0 x d n S hS hn _hInput _hAb pos k
  exact ⟨integrality,g,σ,ν,W,V,β,gX,μ,phys,hβ,hw,hb,res,meas,fin,nul,pm,D2,D3,D4,
    gg05_894_incoming_actual_axis_diffeo x d n S hn g β D4,
    gg05_894_outgoing_actual_axis_diffeo x d n S hn g β D4⟩
#print axioms gg05_894_original_C0_same_R013
end KnotHolonomy.ContractRevision20261117.SourceForward0306
