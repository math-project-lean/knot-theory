import Positive992Partial
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
open Set Function Filter Topology MeasureTheory Manifold Bundle
open scoped Topology ENNReal Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry992
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Repair809 KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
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
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingAttachment001
open KnotHolonomy.FullContracts20261013.ASDAdjoint KnotHolonomy.FullContracts20261013.ASDSectors
open Geometry.GP01

open Geometry.GG02.Native911
open KnotHolonomy.ContractRevision20261029.ActualNormalChartThomIntegral
open KnotHolonomy.ContractRevision20261020.NativeParameterTopForm
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02 (coordinate880Partial)

open GG02.Reentry983 GG02.Reentry990
theorem outgoing992_source_safe_partial_window (hn:0<n)
    (g:∀_z:CapFilledCarrier x d n,E4→L[ℝ]E4→L[ℝ]ℝ) (β:ℝ) (p:Completion.Surface d.disk) (a:axisPlane)
    (D:Outgoing933SignedNativeWindow x d n S hn g β p a):
    letI:=S.completion.ambientCharts
    letI:=S.completion.ambientManifold
    letI:=capFilledChartedSpace x d n hn
    letI:=capFilledIsManifold x d n hn
    ∃δ:ℝ,0<δ ∧ ∃L:C(axisBox a δ,ActualOutgoingFilledSeam x d n),
    ∃emb:IsOpenEmbedding (fun q=>(L q).val.2),
    (∀q,originalCollarAmbient x d S.completion true (L q).val.1=
      uniformizingMap S.completion n (S.atlas.charts p).chart (originalBoxPos q)) ∧
    (∀q:axisBox a δ,originalBoxPos q∈uniformizingSource S.completion n (S.atlas.charts p).chart) ∧
    ∀q₀:axisBox a δ,
      let es:=GG02.original891SourceFrame
      let et:=GG02.original891TargetFrame
      let E:=outgoing884Pair x d n hn a δ L emb q₀ es et
      let r:=outgoing865SameInteriorLift x d n hn L q₀
      let c:=es.symm (originalBoxPos q₀)
      let ws:=normalAmbientOrientationCoefficient S.completion (S.atlas.charts p).chart
        (normalUniformizingCoordinates n (es c))
      let wt:= -(sc02ChartSign x d n hn r (et (E c)))
      ∃(V:Set (Coord 4)) (oV:IsOpen V),c∈V ∧ V⊆E.source ∧
        (∀v∈V,es v∈uniformizingSource S.completion n (S.atlas.charts p).chart) ∧
        let Q:=coordinate990Partial E ws wt V oV
        axis953Frame ws c∈Q.source ∧ Q (axis953Frame ws c)=axis953Frame wt (E c) ∧
        ContDiffOn ℝ ∞ Q Q.source ∧ ContDiffOn ℝ ∞ Q.symm Q.target ∧
        (∀u∈Q.source,0<(fderiv ℝ Q u).det) ∧ (∀v∈Q.target,0<(fderiv ℝ Q.symm v).det) := by
  letI:=S.completion.ambientCharts
  letI:=S.completion.ambientManifold
  letI:=capFilledChartedSpace x d n hn
  letI:=capFilledIsManifold x d n hn
  obtain ⟨r₀,hr,U,ou,E₀,δ,hd,le,W,ow,wu,F,ag,act,L,emb,agree,post,inv,dd,sc,packet⟩:=D
  refine ⟨δ,hd,L,emb,post,sc,?_⟩
  intro q₀
  let es:=GG02.original891SourceFrame
  let et:=GG02.original891TargetFrame
  let E:=outgoing884Pair x d n hn a δ L emb q₀ es et
  let r:=outgoing865SameInteriorLift x d n hn L q₀
  let c:=es.symm (originalBoxPos q₀)
  let ws:=fun v=>normalAmbientOrientationCoefficient S.completion (S.atlas.charts p).chart
    (normalUniformizingCoordinates n (es v))
  let wt:= -(sc02ChartSign x d n hn r (et (E c)))
  obtain ⟨A,four,_,_,_,_,_,_,_,signed,_⟩:=packet q₀
  have cal:0<wt*(fderiv ℝ E c).det/ws c := (signed.2 c four.2.1).1
  obtain ⟨V,op,mem,sub,packet⟩:=positive992_partial E A four.1 c
    four.2.1 four.2.2.1 four.2.2.2.1 four.2.2.2.2.1 (ws c) wt cal
  refine ⟨V,op,mem,fun v hv=>four.2.2.1 (sub hv),?_,packet⟩
  intro v hv
  obtain ⟨q,hq,_⟩ := ((outgoing884_domains x d n hn a δ L emb q₀ es et).1 v).mp (four.2.2.1 (sub hv))
  rw [←hq,ContinuousLinearEquiv.apply_symm_apply]
  exact sc q
#print axioms outgoing992_source_safe_partial_window
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry992
