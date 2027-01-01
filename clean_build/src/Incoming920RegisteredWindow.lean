import Incoming920PostedSignV6
import Incoming921AllGermsV3
import Regular921CoordinateSourceV2
import Same921SourceDeckFourV2
import Calibrated904V2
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
open KnotHolonomy.FullContracts20261013.ASDAdjoint

/-- Retain the one literal signed GG03 chart, its original restricted posting and
full physical inverse. Use its own s/j partial map for EVERY point, including the axis,
in the fixed original frames (no additional coordinate-frame premise). -/
def Incoming920CalibratedWindow (hn:0<n) (β:ℝ) (p:Completion.Surface d.disk) (a:axisPlane):Prop:=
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
  Incoming829DeckData x d n hn L ∧
  (∀v:punctBox (a:=a) (R:=r),origPunctPos v∈OffAxisSource (G:=S.completion) n (S.atlas.charts p).chart) ∧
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
  ∃A:Set (Coord 4),Four890PhysicalCoordinates j incomingCapDivisor E source target A (s q₀) ∧
    ∀y∈A,j (E y)∉incomingCapDivisor →
    0<calibrated904 E
      (fun v=>KnotHolonomy.ContractRevision20261029.ActualNormalChartThomIntegral.normalAmbientOrientationCoefficient
        S.completion (S.atlas.charts p).chart (normalUniformizingCoordinates n (es v)))
      (fun _=>1) y


theorem incoming920_same_registered_window (hn:0<n) (β:ℝ)
 (p:Completion.Surface d.disk) (a:axisPlane)
 (win:Incoming921SourceDeckFourWindow x d n S hn β p a) :
 Incoming920CalibratedWindow x d n S hn β p a := by
 letI:=S.completion.ambientCharts
 letI:=S.completion.ambientManifold
 obtain ⟨r,hr,U,ou,E₀,δ,hd,le,W,ow,wu,F,ag,act,L,op,agree,post,inv,dd,source,pkt⟩:=win
 refine ⟨r,hr,U,ou,E₀,δ,hd,le,W,ow,wu,F,ag,act,L,op,agree,post,inv,dd,source,?_⟩
 intro q₀ es et s hs t j E Fs Gs
 obtain ⟨A,packet⟩:=pkt q₀
 refine ⟨A,packet,?_⟩
 obtain ⟨k,_kw,all⟩:=incoming921_fixed_chart_all_germs x d n S p a δ L op post q₀ es et
 intro y hy regular
 have sub:A⊆E.source:=packet.2.2.1
 have hyP:=sub hy
 have hj:E y∈j.source:=
   ((coordinate880_target_iff q₀ s hs t op j (E y)).1 (E.map_source hyP)).1
 have diff:DifferentiableAt ℝ E y:=
   (packet.2.2.2.1.contDiffAt (packet.1.mem_nhds hy)).differentiableAt (by simp)
 obtain ⟨q,posq,mem,val,phys,ret⟩:=all y hyP
 obtain ⟨_q,_pos,_mem,_val,_nz,hsrc⟩:=
   registered921_coordinate_regular_source x d n S le inv op p source q₀ es j y hyP regular
 have positive:=incoming920_posted_positive x d S hn p (t q₀) E y hyP diff hj regular hsrc k ret phys
 simpa only [calibrated904,one_mul] using positive

end KnotHolonomy.ContractRevision20261117.SourceForward0306
