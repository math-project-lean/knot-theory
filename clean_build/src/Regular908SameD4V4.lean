import Regular908SourceV4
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
open KnotHolonomy.FullContracts20261013.ASDAdjoint Geometry.GG13

def Incoming908SameWindow (hn:0<n) (β:ℝ) (p:Completion.Surface d.disk) (a:axisPlane):Prop:=
  letI:=S.completion.ambientCharts
  letI:=S.completion.ambientManifold
  ∃r:ℝ,0<r ∧ ∃U:Set (IncomingNativeFilledSeam x d n),IsOpen U ∧
  ∃E₀:punctBox (a:=a) (R:=r) ≃ₜ U,
  ∃δ:ℝ,∃hdpos:0<δ, ∃hd:δ≤r,∃W:Set (IncomingNativeFilledSeam x d n),IsOpen W ∧ W⊆U ∧
  ∃F:punctBox (a:=a) (R:=δ) ≃ₜ W,
  (∀q,(F q).val=(E₀ (signed770_shrink hd q)).val) ∧ (∀q,(F q).val.val.1.2.val<β) ∧
  ∃ L:C(axisBox a δ,IncomingNativeFilledSeam x d n),
  ∃ op:IsOpenEmbedding (fun q=>incoming773LiftPoint x d n (L q)),
  (∀q:punctBox (a:=a) (R:=δ),L (incDiskBox q)=(F q).val) ∧
  (∀q,originalCollarAmbient x d S.completion false (L q).val.1=uniformizingMap S.completion n (S.atlas.charts p).chart (originalBoxPos q)) ∧
  Original829InverseData hd U W E₀ F L (incoming773LiftPoint x d n) incomingCapDivisor ∧
  ∃ Q:Set (axisBox a δ),IsOpen Q ∧
    (⟨a,Metric.mem_ball_self hdpos⟩,⟨0,by simpa using hdpos⟩)∈Q ∧
    (∀q∈Q,q.2.val≠0 → originalBoxPos q∈OffAxisSource (G:=S.completion) n (S.atlas.charts p).chart) ∧
    ∀q₀:axisBox a δ,
  let es:=original891SourceFrame
  let et:=original891TargetFrame
  let s := fun q : axisBox a δ => es.symm (originalBoxPos q)
  let hs:=es.symm.toHomeomorph.isOpenEmbedding.comp (original786_fullBox_openEmbedding a δ)
  let t:=fun q=>incoming773LiftPoint x d n (L q)
  let j:=incoming872CoordinateChart (t q₀) et
  let E:=coordinate880Partial q₀ s hs t op j
  let source := fun u v:Coord 4 => (ambientIntrinsic 𝓘(ℝ,Model 4)
    (actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p))
    (range (originalBoxPos (a:=a) (R:=δ))) (es u) (es v)).toReal^2
  let target:=fun u v:Coord 4=>(ambientIntrinsic 𝓘(ℝ,E4) (incomingGlobalTensor x d S hn) (range t) (j u) (j v)).toReal^2
  ∃A:Set (Coord 4),Four890PhysicalCoordinates j incomingCapDivisor E source target A (s q₀)

def Outgoing908SameWindow (hn:0<n)
    (g:∀_z:CapFilledCarrier x d n,E4→L[ℝ] E4→L[ℝ]ℝ) (β:ℝ) (p:Completion.Surface d.disk) (a:axisPlane):Prop:=
    letI:=S.completion.ambientCharts
    letI:=S.completion.ambientManifold
    letI:=capFilledChartedSpace x d n hn
    letI:=capFilledIsManifold x d n hn
    ∃r:ℝ,0<r ∧ ∃U:Set (ActualOutgoingFilledSeam x d n),IsOpen U ∧
    ∃E₀:punctBox (a:=a) (R:=r) ≃ₜ U,
    ∃δ:ℝ,∃hdpos:0<δ, ∃hd:δ≤r,∃W:Set (ActualOutgoingFilledSeam x d n),IsOpen W ∧ W⊆U ∧
    ∃F:punctBox (a:=a) (R:=δ) ≃ₜ W,
    (∀q,(F q).val=(E₀ (signed770_shrink hd q)).val) ∧ (∀q,(F q).val.val.1.2.val<β) ∧
    ∃ L:C(axisBox a δ,ActualOutgoingFilledSeam x d n),
    ∃ emb:IsOpenEmbedding (fun q=>(L q).val.2),
    (∀q:punctBox (a:=a) (R:=δ),L (incDiskBox q)=(F q).val) ∧
    (∀q,originalCollarAmbient x d S.completion true (L q).val.1=uniformizingMap S.completion n (S.atlas.charts p).chart (originalBoxPos q)) ∧
    Original829InverseData hd U W E₀ F L (fun z:ActualOutgoingFilledSeam x d n=>z.val.2) (range (capBranchInclusion x d n)) ∧
    ∃ Q:Set (axisBox a δ),IsOpen Q ∧
    (⟨a,Metric.mem_ball_self hdpos⟩,⟨0,by simpa using hdpos⟩)∈Q ∧
    (∀q∈Q,q.2.val≠0 → originalBoxPos q∈OffAxisSource (G:=S.completion) n (S.atlas.charts p).chart) ∧
    ∀q₀:axisBox a δ,
    let es:=original891SourceFrame
    let et:=original891TargetFrame
    let E:=outgoing884Pair x d n hn a δ L emb q₀ es et
    let r:=outgoing865SameInteriorLift x d n hn L q₀
    let j:=outgoing877CoordinateChart x d n hn r et
    let B:=range (fun q=>(L q).val.2)
    let source:=fun u v:Coord 4=>(ambientIntrinsic 𝓘(ℝ,Model 4)
       (actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p))
       (range (originalBoxPos (a:=a) (R:=δ))) (es u) (es v)).toReal^2
    let target:=fun u v:Coord 4=>(ambientIntrinsic (𝓡∂4) g B (j u) (j v)).toReal^2
    ∃A:Set (Coord 4),Four890PhysicalCoordinates j (range (capBranchInclusion x d n)) E
      source target A (es.symm (originalBoxPos q₀))


theorem incoming908_same_D4_window (hn:0<n) (β:ℝ)
 (p:Completion.Surface d.disk) (a:axisPlane)
 (ha:a.val∈(S.atlas.charts p).chart.chart.source)
 (win:Incoming04BFourWindow x d n S hn β p a) :
 Incoming908SameWindow x d n S hn β p a := by
  letI:=S.completion.ambientCharts
  letI:=S.completion.ambientManifold
  obtain ⟨r,hr,U,ou,E,δ,hd,le,W,ow,wu,F,ag,act,L,emb,agree,post,inv,four⟩:=win
  obtain ⟨Q,oq,cq,off⟩:=regular908_same_parameter_window x d n S p a ha δ hd
  exact ⟨r,hr,U,ou,E,δ,hd,le,W,ow,wu,F,ag,act,L,emb,agree,post,inv,Q,oq,cq,off,four⟩

theorem outgoing908_same_D4_window (hn:0<n) (g:∀_z:CapFilledCarrier x d n,E4→L[ℝ] E4→L[ℝ]ℝ) (β:ℝ)
 (p:Completion.Surface d.disk) (a:axisPlane)
 (ha:a.val∈(S.atlas.charts p).chart.chart.source)
 (win:Outgoing04BFourWindow x d n S hn g β p a) :
 Outgoing908SameWindow x d n S hn g β p a := by
  letI:=S.completion.ambientCharts
  letI:=S.completion.ambientManifold
  letI:=capFilledChartedSpace x d n hn
  letI:=capFilledIsManifold x d n hn
  obtain ⟨r,hr,U,ou,E,δ,hd,le,W,ow,wu,F,ag,act,L,emb,agree,post,inv,four⟩:=win
  obtain ⟨Q,oq,cq,off⟩:=regular908_same_parameter_window x d n S p a ha δ hd
  exact ⟨r,hr,U,ou,E,δ,hd,le,W,ow,wu,F,ag,act,L,emb,agree,post,inv,Q,oq,cq,off,four⟩

end KnotHolonomy.ContractRevision20261117.SourceForward0306
