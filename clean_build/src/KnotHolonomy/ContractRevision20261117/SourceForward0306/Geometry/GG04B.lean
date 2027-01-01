import KnotHolonomy.ContractRevision20261109.SourceTask0306
import Incoming893Four
import Outgoing893Four
import Original891FramesV2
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
/-- Retain the one literal signed GG03 chart, its original restricted posting and
full physical inverse. Use its own s/j partial map for EVERY point, including the axis,
in the fixed original frames (no additional coordinate-frame premise). -/
def Incoming04BFourWindow (hn:0<n) (β:ℝ) (p:Completion.Surface d.disk) (a:axisPlane):Prop:=
  letI:=S.completion.ambientCharts
  letI:=S.completion.ambientManifold
  ∃r:ℝ,0<r ∧ ∃U:Set (IncomingNativeFilledSeam x d n),IsOpen U ∧
  ∃E₀:punctBox (a:=a) (R:=r) ≃ₜ U,
  ∃δ:ℝ,0<δ ∧ ∃hd:δ≤r,∃W:Set (IncomingNativeFilledSeam x d n),IsOpen W ∧ W⊆U ∧
  ∃F:punctBox (a:=a) (R:=δ) ≃ₜ W,
  (∀q,(F q).val=(E₀ (signed770_shrink hd q)).val) ∧ (∀q,(F q).val.val.1.2.val<β) ∧
  ∃ L:C(axisBox a δ,IncomingNativeFilledSeam x d n),
  ∃ op:IsOpenEmbedding (fun q=>incoming773LiftPoint x d n (L q)),
  (∀q:punctBox (a:=a) (R:=δ),L (incDiskBox q)=(F q).val) ∧
  (∀q,originalCollarAmbient x d S.completion false (L q).val.1=uniformizingMap S.completion n (S.atlas.charts p).chart (originalBoxPos q)) ∧
  Original829InverseData hd U W E₀ F L (incoming773LiftPoint x d n) incomingCapDivisor ∧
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

def Outgoing04BFourWindow (hn:0<n)
    (g:∀_z:CapFilledCarrier x d n,E4→L[ℝ] E4→L[ℝ]ℝ) (β:ℝ) (p:Completion.Surface d.disk) (a:axisPlane):Prop:=
    letI:=S.completion.ambientCharts
    letI:=S.completion.ambientManifold
    letI:=capFilledChartedSpace x d n hn
    letI:=capFilledIsManifold x d n hn
    ∃r:ℝ,0<r ∧ ∃U:Set (ActualOutgoingFilledSeam x d n),IsOpen U ∧
    ∃E₀:punctBox (a:=a) (R:=r) ≃ₜ U,
    ∃δ:ℝ,0<δ ∧ ∃hd:δ≤r,∃W:Set (ActualOutgoingFilledSeam x d n),IsOpen W ∧ W⊆U ∧
    ∃F:punctBox (a:=a) (R:=δ) ≃ₜ W,
    (∀q,(F q).val=(E₀ (signed770_shrink hd q)).val) ∧ (∀q,(F q).val.val.1.2.val<β) ∧
    ∃ L:C(axisBox a δ,ActualOutgoingFilledSeam x d n),
    ∃ emb:IsOpenEmbedding (fun q=>(L q).val.2),
    (∀q:punctBox (a:=a) (R:=δ),L (incDiskBox q)=(F q).val) ∧
    (∀q,originalCollarAmbient x d S.completion true (L q).val.1=uniformizingMap S.completion n (S.atlas.charts p).chart (originalBoxPos q)) ∧
    Original829InverseData hd U W E₀ F L (fun z:ActualOutgoingFilledSeam x d n=>z.val.2) (range (capBranchInclusion x d n)) ∧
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

structure GG04BData (hn:0<n) (g:∀_z:CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ) (gamma:ℝ) : Prop where
  incoming : letI:=S.completion.ambientCharts
             letI:=S.completion.ambientManifold
             ∀(p:Completion.Surface d.disk) (a:axisPlane),a.val∈(S.atlas.charts p).chart.chart.source →
    ∀b:UnitS3 × capAttachmentTimeOpen x d,(S.atlas.charts p).chart.chart a.val=originalCollarAmbient x d S.completion false b →
      b.2.val<gamma → Incoming04BFourWindow x d n S hn gamma p a
  outgoing : letI:=S.completion.ambientCharts
             letI:=S.completion.ambientManifold
             ∀(p:Completion.Surface d.disk) (a:axisPlane),a.val∈(S.atlas.charts p).chart.chart.source →
    ∀b:UnitS3 × capAttachmentTimeOpen x d,(S.atlas.charts p).chart.chart a.val=originalCollarAmbient x d S.completion true b →
      b.2.val<gamma → Outgoing04BFourWindow x d n S hn g gamma p a
/-- Both signed fields are constructed from one already chosen physical tuple and one
canonical D3, not spliced from independent signed completions. -/
theorem GG04BData.ofRegistered (hS:S.GeometryConditions) (hn:0<n) (k:Circle)
    (g:∀_z:CapFilledCarrier x d n,E4→L[ℝ] E4→L[ℝ]ℝ)
    (σ:Measure (CapFilledCarrier x d n)) (ν:Measure ClosedBall4)
    (W0:TopologicalSpace.Opens (CapFilledCarrier x d n)) (V0:TopologicalSpace.Opens ClosedBall4)
    (β:ℝ) (phys:ActualOutgoingPhysicalTuple x d n S hn k g σ ν W0 V0)
    (D3:GG03Data x d n S hn g β):GG04BData x d n S hn g β:=by
  letI:=S.completion.ambientCharts
  letI:=S.completion.ambientManifold
  constructor
  · intro p a ha b hb ins
    obtain ⟨r,hr,U,ou,E,_H,_paths,_deck,δ,hd,le,W,ow,wu,F,ag,act,L,op,agree,post,inv,_dd,dist,_rest⟩:=
      D3.incoming p a ha b hb ins
    exact ⟨r,hr,U,ou,E,δ,hd,le,W,ow,wu,F,ag,act,L,op,agree,post,inv,fun q₀=>
      incoming893_actual_four x d n S hn hS p L op inv dist q₀ original891SourceFrame original891TargetFrame⟩
  · letI:=capFilledChartedSpace x d n hn
    letI:=capFilledIsManifold x d n hn
    intro p a ha b hb ins
    obtain ⟨r,hr,U,ou,E,_H,_fw,_bw,_deck,δ,hd,le,W,ow,wu,F,ag,act,L,_ol,op,agree,post,_sc,_ax,_im,_dk,_rp,_src,dist,inv,_rest⟩:=
      D3.outgoing p a ha b hb ins
    exact ⟨r,hr,U,ou,E,δ,hd,le,W,ow,wu,F,ag,act,L,op,agree,post,inv,fun q₀=>
      outgoing893_actual_four x d n S hn hS k g σ ν W0 V0 phys p a δ L op inv q₀ original891SourceFrame original891TargetFrame dist.2⟩
theorem exists_GG04BData_actual_same_witness (hS:S.GeometryConditions) (hn:0<n) (pos:PositiveNormalConvention S) (k:Circle) :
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
      GG03Data x d n S hn g gamma ∧ GG04BData x d n S hn g gamma:=by
  letI:=S.completion.ambientCharts
  letI:=S.completion.ambientManifold
  letI:=capFilledChartedSpace x d n hn
  letI:=capFilledIsManifold x d n hn
  obtain ⟨g,σ,ν,W,V,β,gX,μ,phys,hβ,hw,hb,res,meas,fin,nul,pm,D2,D3⟩:=
    exists_GG03Data_actual_same_witness x d n S hS hn pos k
  exact ⟨g,σ,ν,W,V,β,gX,μ,phys,hβ,hw,hb,res,meas,fin,nul,pm,D2,D3,
    GG04BData.ofRegistered x d n S hS hn k g σ ν W V β phys D3⟩
#print axioms GG04BData.ofRegistered
#print axioms exists_GG04BData_actual_same_witness
theorem exists_GG04BData_original_C0 (hS:S.GeometryConditions) (hn:0<n) (_hInput:SourceEndpointContracts.Task0306.Input)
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
      GG03Data x d n S hn g gamma ∧ GG04BData x d n S hn g gamma:=by
  letI:=S.completion.ambientCharts
  letI:=S.completion.ambientManifold
  letI:=capFilledChartedSpace x d n hn
  letI:=capFilledIsManifold x d n hn
  exact ⟨fun p=>⟨(S.atlas.charts p).positive_order,(S.atlas.charts p).original_cover_integrality⟩,
    exists_GG04BData_actual_same_witness x d n S hS hn pos k⟩
#print axioms exists_GG04BData_original_C0
end KnotHolonomy.ContractRevision20261117.SourceForward0306
