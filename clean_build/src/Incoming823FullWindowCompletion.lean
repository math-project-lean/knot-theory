import Incoming823RelativeCompletionReadout
import Incoming800LiftEmbeddingV2
import Incoming799ActiveEmbeddings
import Incoming799PropertyCostSets
set_option allowUnsafeReducibility true in
attribute [local reducible] KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.IncomingNativeFilledSeam KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.punctBox KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.axisPlane
set_option warn.classDefReducibility false in
attribute [local instance] KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.incomingNativeSeamTopology
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology Filter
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
open SourceActualIncomingGlobalMetric001 SourceActualIncomingMetricRestriction001 SourceActualIncomingNativeCapGauge001
open SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
open KnotHolonomy.ContractRevision20261110.SourceActualCapOrdinaryMetric001
open scoped BigOperators
set_option allowUnsafeReducibility true in
attribute [local reducible] axisBox fullDisk
theorem incoming823_full_window_completion (hn : 0<n) (hS : S.GeometryConditions)
    {a : axisPlane} {δ : ℝ}
    (W : Set (IncomingNativeFilledSeam x d n)) (F : punctBox (a:=a) (R:=δ) ≃ₜ W)
    (L : C(axisBox a δ,IncomingNativeFilledSeam x d n))
    (emb : IsOpenEmbedding (fun q=>incoming773LiftPoint x d n (L q)))
    (agree : ∀ q : punctBox (a:=a) (R:=δ),L (incDiskBox q)=(F q).val)
    (u : ℕ → punctBox (a:=a) (R:=δ)) (q : axisBox a δ)
    (lim : Tendsto (fun i=>incDiskBox (u i)) atTop (𝓝 q)) :
    let K := fun q=>incoming773LiftPoint x d n (L q)
    let B := range K
    let uq : ℕ→B := fun i=>⟨incoming773LiftPoint x d n (F (u i)).val,
      ⟨incDiskBox (u i),congrArg (incoming773LiftPoint x d n) (agree (u i))⟩⟩
    let bq : B := ⟨K q,⟨q,rfl⟩⟩
    let D := intrinsic805PseudoEMetric 𝓘(ℝ,E4) (incomingGlobalTensor x d S hn) B
    letI : PseudoEMetricSpace B := D
    letI : EDist B := D.toEDist
    letI : UniformSpace B := D.toUniformSpace
    letI : TopologicalSpace B := D.toUniformSpace.toTopologicalSpace
    Tendsto uq atTop (𝓝 bq) ∧
      Tendsto (fun i=>(uq i : UniformSpace.Completion B)) atTop
        (𝓝 (bq : UniformSpace.Completion B)) := by
  intro K B uq bq
  have hlim : Tendsto (fun i=>(uq i).val) atTop (𝓝 bq.val) := by
    have h := emb.continuous.continuousAt.tendsto.comp lim
    have eq : (fun i=>K (incDiskBox (u i)))=(fun i=>(uq i).val) :=
      funext fun i=>congrArg (incoming773LiftPoint x d n) (agree (u i))
    exact eq ▸ h
  exact incoming823_relative_completion_readout x d S hS hn B emb.isOpen_range bq atTop uq hlim
#print axioms incoming823_full_window_completion
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
