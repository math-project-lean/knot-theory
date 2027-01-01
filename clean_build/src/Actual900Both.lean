import Native900Packet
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
def Incoming900ActualTangent (p:Completion.Surface d.disk) (a:axisPlane):Prop:=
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
   Native900Slots 𝓘(ℝ,E4) (native895Forward es E j) (native895Inverse es E j) (es '' A) (j '' (E '' A))
def Outgoing900ActualTangent (hn:0<n) (p:Completion.Surface d.disk) (a:axisPlane):Prop:=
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
   Native900Slots (𝓡∂4) (native895Forward es E j) (native895Inverse es E j) (es '' A) (j '' (E '' A))

theorem incoming900_from_actual894 (p:Completion.Surface d.disk) (a:axisPlane)
 (h:Incoming894ActualDiffeo x d n S p a) :
 Incoming900ActualTangent x d n S p a := by
  letI:=S.completion.ambientCharts
  letI:=S.completion.ambientManifold
  obtain ⟨δ,hd,L,emb,agree,all⟩:=h
  refine ⟨δ,hd,L,emb,agree,?_⟩
  intro q₀
  obtain ⟨A,oa,ca,sf,sq,os,ot,left,right,_coord⟩:=all q₀
  exact ⟨A,oa,ca,sf,sq,os,ot,left,right,
    native900_primitive_packet 𝓘(ℝ,E4) _ _ _ A sf sq os ot left right⟩

theorem outgoing900_from_actual894 (hn:0<n) (p:Completion.Surface d.disk) (a:axisPlane)
 (h:Outgoing894ActualDiffeo x d n S hn p a) :
 Outgoing900ActualTangent x d n S hn p a := by
  letI:=S.completion.ambientCharts
  letI:=S.completion.ambientManifold
  letI:=capFilledChartedSpace x d n hn
  letI:=capFilledIsManifold x d n hn
  obtain ⟨δ,hd,L,emb,agree,all⟩:=h
  refine ⟨δ,hd,L,emb,agree,?_⟩
  intro q₀
  obtain ⟨A,oa,ca,sf,sq,os,ot,left,right,_coord⟩:=all q₀
  exact ⟨A,oa,ca,sf,sq,os,ot,left,right,
    native900_primitive_packet (𝓡∂4) _ _ _ A sf sq os ot left right⟩

end KnotHolonomy.ContractRevision20261117.SourceForward0306
