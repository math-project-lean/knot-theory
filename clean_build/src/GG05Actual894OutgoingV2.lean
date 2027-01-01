import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG04B
import Coordinate891Tangent
import Outgoing895Actual
import Incoming895Actual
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
theorem gg05_894_outgoing_actual_axis_diffeo (hn:0<n)
   (g:∀_z:CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ) (β:ℝ)
   (D4:GG04BData x d n S hn g β) (p:Completion.Surface d.disk) (a:axisPlane)
   (ha:a.val∈(S.atlas.charts p).chart.chart.source) (b:UnitS3 × capAttachmentTimeOpen x d)
   (hb:(S.atlas.charts p).chart.chart a.val=originalCollarAmbient x d S.completion true b) (ins:b.2.val<β):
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
     (fderiv ℝ E z).comp (fderiv ℝ E.symm (E z))=ContinuousLinearMap.id ℝ (Coord 4)) := by
   letI:=S.completion.ambientCharts
   letI:=S.completion.ambientManifold
   letI:=capFilledChartedSpace x d n hn
   letI:=capFilledIsManifold x d n hn
   obtain ⟨_r,_hr,_U,_ou,_E,δ,hd,_le,_W,_ow,_wu,_F,_ag,_act,L,op,_agree,post,_inv,packet⟩:=
      D4.outgoing p a ha b hb ins
   refine ⟨δ,hd,L,op,post,?_⟩
   intro q₀ es et s t j E
   obtain ⟨A,hA⟩:=packet q₀
   have oa:=hA.1
   have ua:=hA.2.1
   have sub:=hA.2.2.1
   have fw:=hA.2.2.2.1
   have bw:=hA.2.2.2.2.1
   have maps:MapsTo E A j.source:=by
     intro z hz
     have tar:=E.map_source (sub hz)
     exact ((coordinate880_target_iff q₀ (outgoing884Source a δ es) (outgoing884_source_openEmbedding a δ es) t op j (E z)).1 tar).1
   obtain ⟨fm,bm,fo,bo,li,ri⟩:=outgoing895_same_representative_smooth x d n hn a δ L op q₀ es et A oa sub maps fw bw
   exact ⟨A,oa,ua,fm,bm,fo,bo,li,ri,fun z hz=>coordinate891_individual_derivative_inverse E A oa sub fw bw z hz⟩
#print axioms gg05_894_outgoing_actual_axis_diffeo
end KnotHolonomy.ContractRevision20261117.SourceForward0306
