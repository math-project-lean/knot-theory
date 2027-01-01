import Posted906NativeDomainV3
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

namespace Geometry.GG02
open GC03 GG01 GG25Canonical
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingAttachment001
theorem incoming906_same_L_ordinary_germs (p:Completion.Surface d.disk) (a:axisPlane) (δ:ℝ)
  (L:C(axisBox a δ,IncomingNativeFilledSeam x d n)) (op:IsOpenEmbedding (fun q=>incoming773LiftPoint x d n (L q)))
  (post:∀q,originalCollarAmbient x d S.completion false (L q).val.1=uniformizingMap S.completion n (S.atlas.charts p).chart (originalBoxPos q))
  (q₀:axisBox a δ) (es:Coord 4 ≃L[ℝ] Model 4) (et:Coord 4 ≃L[ℝ] E4):
  let s:=fun q:axisBox a δ=>es.symm (originalBoxPos q)
  let hs:=es.symm.toHomeomorph.isOpenEmbedding.comp (original786_fullBox_openEmbedding a δ)
  let t:=fun q:axisBox a δ=>incoming773LiftPoint x d n (L q)
  let j:=incoming872CoordinateChart (t q₀) et
  let E:=coordinate880Partial q₀ s hs t op j
  ∃ k:Model 4→UnitS3 × capAttachmentTimeOpen x d,
    (∀q:axisBox a δ,k (originalBoxPos q)=(L q).val.1) ∧
    ((fun y=>(incomingNativeBallMap n y).val) ∘ native895Forward es E j) =ᶠ[𝓝 (originalBoxPos q₀)] ((fun k=>(incomingAttachmentCapPoint x d k).val) ∘ k) ∧
    ((originalCollarAmbient x d S.completion false) ∘ k) =ᶠ[𝓝 (originalBoxPos q₀)]
       (uniformizingMap S.completion n (S.atlas.charts p).chart) :=by
  intro s hs t j E
  let _:Nonempty (axisBox a δ):=⟨q₀⟩
  let asrc:=es.toHomeomorph ∘ s
  let X:=(es.toHomeomorph.isOpenEmbedding.comp hs).toOpenPartialHomeomorph asrc
  let kk:=fun q:axisBox a δ=>(L q).val.1
  let k:=kk ∘ X.symm
  have ass:∀q:axisBox a δ,asrc q=originalBoxPos q:=fun q=>es.apply_symm_apply _
  have kw:∀q:axisBox a δ,k (originalBoxPos q)=(L q).val.1:=by
   intro q;rw [←ass q];exact congrArg kk (X.left_inv (mem_univ q))
  have isT:t q₀∈j.target:=by
    change t q₀ ∈ (incoming863InverseChart (t q₀)).target ∧
      (incoming863InverseChart (t q₀)).symm (t q₀) ∈ et.toHomeomorph.toOpenPartialHomeomorph.target
    constructor
    · rw [(incoming863_chart_geometry (t q₀)).2.1];trivial
    · trivial
  have caplaw:∀q:axisBox a δ,(fun y=>(incomingNativeBallMap n y).val) (t q)=(fun k=>(incomingAttachmentCapPoint x d k).val) (kk q):=by
    intro q
    exact congrArg Subtype.val (incoming773LiftPoint_projection x d n (L q))
  have rep:=posted906_native_parameter_germ q₀ s hs t op j es.toHomeomorph kk (fun k=>(incomingAttachmentCapPoint x d k).val) (fun y=>(incomingNativeBallMap n y).val) caplaw isT
  refine ⟨k,kw,?_,?_⟩
  · rw [←ass q₀];exact rep
  · have mem:asrc q₀∈X.target:=X.map_source (mem_univ q₀)
    rw [←ass q₀]
    filter_upwards [X.open_target.mem_nhds mem] with z hz
    have e:originalBoxPos (X.symm z)=z:=(ass _).symm.trans (X.right_inv hz)
    exact (post (X.symm z)).trans (congrArg (uniformizingMap S.completion n (S.atlas.charts p).chart) e)
#print axioms incoming906_same_L_ordinary_germs
end Geometry.GG02
end KnotHolonomy.ContractRevision20261117.SourceForward0306
