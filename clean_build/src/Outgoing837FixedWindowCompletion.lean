import Range837CompletionReadback
import Completion837MapFormulas
import Outgoing833SamePostedConsequence
set_option allowUnsafeReducibility true in
attribute [local reducible] KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.ActualOutgoingFilledSeam KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.punctBox KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.axisPlane
set_option warn.classDefReducibility false in
attribute [local instance] KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.incomingNativeSeamTopology
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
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
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩
open SourceUnknotNormalCoordinates SourceCapBranchedTopology SourceNativeDiskPositiveLift
open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeProductAngleCover
set_option allowUnsafeReducibility true in
attribute [local reducible] axisBox fullDisk
def Outgoing837CompletionOnWindow (hS:S.GeometryConditions) (hn:0<n)
    (g:∀ _z:CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (p:Completion.Surface d.disk) (a:axisPlane) (δ:ℝ)
    (W:Set (ActualOutgoingFilledSeam x d n)) (F:punctBox (a:=a) (R:=δ) ≃ₜ W)
    (L:C(axisBox a δ,ActualOutgoingFilledSeam x d n))
    (emb:IsOpenEmbedding (fun q=>(L q).val.2))
    (distances:Outgoing833WindowDistances x d n S hn g p a δ W F L emb) : Prop :=
    letI:=S.completion.ambientCharts
    letI:=S.completion.ambientManifold
    letI:=capFilledChartedSpace x d n hn
    letI:=capFilledIsManifold x d n hn
    let Gs:=actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p)
    let f:=originalBoxPos (a:=a) (R:=δ)
    let h:=fun q=>(L q).val.2
    let hf:= (original786_fullBox_openEmbedding a δ).injective
    let hh:=emb.injective
    let eq:=distances.2
    let sep : ∀u v:range f,ambientIntrinsic 𝓘(ℝ,Model 4) Gs (range f) u.val v.val=0→u=v :=
      fun u v hz=>Subtype.ext (native828_relative_separates x d n S hS p (range f) u.val v.val hz)
    let DA:=range837SourceEMetric 𝓘(ℝ,Model 4) Gs f sep
    let DB:=range837TargetEMetric 𝓘(ℝ,Model 4) (𝓡∂ 4) Gs g f h hf hh eq sep
    letI : EMetricSpace (range f):=DA
    letI : EMetricSpace (range h):=DB
    letI : PseudoEMetricSpace (range f):=DA.toPseudoEMetricSpace
    letI : PseudoEMetricSpace (range h):=DB.toPseudoEMetricSpace
    letI : EDist (range f):=DA.toPseudoEMetricSpace.toEDist
    letI : EDist (range h):=DB.toPseudoEMetricSpace.toEDist
    letI : UniformSpace (range f):=DA.toPseudoEMetricSpace.toUniformSpace
    letI : UniformSpace (range h):=DB.toPseudoEMetricSpace.toUniformSpace
    let e:=range837RelativeIsometry 𝓘(ℝ,Model 4) (𝓡∂ 4) Gs g f h hf hh eq sep
    letI:=canonicalCompletedIntrinsicEMetric DA
    letI:=canonicalCompletedIntrinsicEMetric DB
    letI : PseudoEMetricSpace (UniformSpace.Completion (range f)) := (canonicalCompletedIntrinsicEMetric DA).toPseudoEMetricSpace
    letI : PseudoEMetricSpace (UniformSpace.Completion (range h)) := (canonicalCompletedIntrinsicEMetric DB).toPseudoEMetricSpace
    letI : EDist (UniformSpace.Completion (range f)) := (canonicalCompletedIntrinsicEMetric DA).toPseudoEMetricSpace.toEDist
    letI : EDist (UniformSpace.Completion (range h)) := (canonicalCompletedIntrinsicEMetric DB).toPseudoEMetricSpace.toEDist
    let C:=range837CompletionIsometry 𝓘(ℝ,Model 4) (𝓡∂ 4) Gs g f h hf hh eq sep
    (∀z:range f,(e z).val=h ((Equiv.ofInjective f hf).symm z)) ∧
    (∀z:range h,(e.symm z).val=f ((Equiv.ofInjective h hh).symm z)) ∧
    (∀q:axisBox a δ,C (⟨f q,⟨q,rfl⟩⟩:range f)=(⟨h q,⟨q,rfl⟩⟩:range h)) ∧
    (∀q:axisBox a δ,C.symm (⟨h q,⟨q,rfl⟩⟩:range h)=(⟨f q,⟨q,rfl⟩⟩:range f)) ∧
    (∀z:UniformSpace.Completion (range f),C.symm (C z)=z) ∧
    (∀z:UniformSpace.Completion (range h),C (C.symm z)=z) ∧
    Continuous C ∧ Continuous C.symm ∧
    (fun z=>C z)=UniformSpace.Completion.map e ∧
    (fun z=>C.symm z)=UniformSpace.Completion.map e.symm

theorem outgoing837_fixed_window_completion (hS:S.GeometryConditions) (hn:0<n)
    (g:∀ _z:CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (p:Completion.Surface d.disk) (a:axisPlane) (δ:ℝ)
    (W:Set (ActualOutgoingFilledSeam x d n)) (F:punctBox (a:=a) (R:=δ) ≃ₜ W)
    (L:C(axisBox a δ,ActualOutgoingFilledSeam x d n))
    (emb:IsOpenEmbedding (fun q=>(L q).val.2))
    (distances:Outgoing833WindowDistances x d n S hn g p a δ W F L emb) :
    Outgoing837CompletionOnWindow x d n S hS hn g p a δ W F L emb distances := by
  letI:=S.completion.ambientCharts
  letI:=S.completion.ambientManifold
  letI:=capFilledChartedSpace x d n hn
  letI:=capFilledIsManifold x d n hn
  let Gs:=actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p)
  let f:=originalBoxPos (a:=a) (R:=δ)
  let h:=fun q=>(L q).val.2
  let hf:= (original786_fullBox_openEmbedding a δ).injective
  let hh:=emb.injective
  let eq:=distances.2
  let sep : ∀u v:range f,ambientIntrinsic 𝓘(ℝ,Model 4) Gs (range f) u.val v.val=0→u=v :=
    fun u v hz=>Subtype.ext (native828_relative_separates x d n S hS p (range f) u.val v.val hz)
  let DA:=range837SourceEMetric 𝓘(ℝ,Model 4) Gs f sep
  let DB:=range837TargetEMetric 𝓘(ℝ,Model 4) (𝓡∂ 4) Gs g f h hf hh eq sep
  letI : EMetricSpace (range f):=DA
  letI : EMetricSpace (range h):=DB
  letI : PseudoEMetricSpace (range f):=DA.toPseudoEMetricSpace
  letI : PseudoEMetricSpace (range h):=DB.toPseudoEMetricSpace
  letI : EDist (range f):=DA.toPseudoEMetricSpace.toEDist
  letI : EDist (range h):=DB.toPseudoEMetricSpace.toEDist
  letI : UniformSpace (range f):=DA.toPseudoEMetricSpace.toUniformSpace
  letI : UniformSpace (range h):=DB.toPseudoEMetricSpace.toUniformSpace
  let e:=range837RelativeIsometry 𝓘(ℝ,Model 4) (𝓡∂ 4) Gs g f h hf hh eq sep
  letI:=canonicalCompletedIntrinsicEMetric DA
  letI:=canonicalCompletedIntrinsicEMetric DB
  letI : PseudoEMetricSpace (UniformSpace.Completion (range f)) := (canonicalCompletedIntrinsicEMetric DA).toPseudoEMetricSpace
  letI : PseudoEMetricSpace (UniformSpace.Completion (range h)) := (canonicalCompletedIntrinsicEMetric DB).toPseudoEMetricSpace
  letI : EDist (UniformSpace.Completion (range f)) := (canonicalCompletedIntrinsicEMetric DA).toPseudoEMetricSpace.toEDist
  letI : EDist (UniformSpace.Completion (range h)) := (canonicalCompletedIntrinsicEMetric DB).toPseudoEMetricSpace.toEDist
  let C:=range837CompletionIsometry 𝓘(ℝ,Model 4) (𝓡∂ 4) Gs g f h hf hh eq sep
  have reps:=range837_completion_representatives 𝓘(ℝ,Model 4) (𝓡∂ 4) Gs g f h hf hh eq sep
  have coords:=range837_coordinate_readback f h hf hh
  have maps:=completion837_actual_maps e
  exact ⟨coords.1,coords.2,reps.1,reps.2.1,reps.2.2.1,reps.2.2.2.1,reps.2.2.2.2.1,reps.2.2.2.2.2,maps.1,maps.2⟩
#print axioms outgoing837_fixed_window_completion
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
