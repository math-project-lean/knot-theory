import Outgoing827RelativeCompletion
import Outgoing822PostedWindowV2
import Outgoing805GivenPropertyCosts
set_option maxHeartbeats 2500000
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
set_option maxHeartbeats 8000000
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩
set_option allowUnsafeReducibility true in
attribute [local reducible] axisBox fullDisk
theorem outgoing827_posted_window_completion (hn : 0<n)
    (g : ∀ _z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (k : Circle) (sigma : Measure (CapFilledCarrier x d n)) (nu : Measure ClosedBall4)
    (W0 : TopologicalSpace.Opens (CapFilledCarrier x d n)) (V0 : TopologicalSpace.Opens ClosedBall4)
    (tuple : ActualOutgoingPhysicalTuple x d n S hn k g sigma nu W0 V0)
    {a : axisPlane} {δ : ℝ} (W : Set (ActualOutgoingFilledSeam x d n))
    (F : punctBox (a:=a) (R:=δ) ≃ₜ W)
    (L : C(axisBox a δ,ActualOutgoingFilledSeam x d n))
    (emb : IsOpenEmbedding (fun q=>(L q).val.2))
    (agree : ∀ q : punctBox (a:=a) (R:=δ),L (incDiskBox q)=(F q).val)
    (u : ℕ → punctBox (a:=a) (R:=δ)) (q : axisBox a δ) :
    let original := Filter.Tendsto (fun i=>incDiskBox (u i)) Filter.atTop (𝓝 q)
    let K := fun q=>(L q).val.2
    let B := range K
    let uq : ℕ→B := fun i=>⟨(F (u i)).val.val.2,
      ⟨incDiskBox (u i),congrArg (fun z : ActualOutgoingFilledSeam x d n=>z.val.2) (agree (u i))⟩⟩
    let bq : B := ⟨K q,⟨q,rfl⟩⟩
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    let D := intrinsic805PseudoEMetric (𝓡∂ 4) g B
    letI : PseudoEMetricSpace B := D
    letI : EDist B := D.toEDist
    letI : UniformSpace B := D.toUniformSpace
    letI : TopologicalSpace B := D.toUniformSpace.toTopologicalSpace
    (original ↔ Filter.Tendsto (fun i=>(uq i : UniformSpace.Completion B)) Filter.atTop
      (𝓝 (bq : UniformSpace.Completion B))) ∧
    (original → ∀ c : UniformSpace.Completion B,
      Filter.Tendsto (fun i=>(uq i : UniformSpace.Completion B)) Filter.atTop (𝓝 c) →
        c=(bq : UniformSpace.Completion B)) := by
  intro original K B uq bq
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro D
  letI : PseudoEMetricSpace B := D
  letI : EDist B := D.toEDist
  letI : UniformSpace B := D.toUniformSpace
  letI : TopologicalSpace B := D.toUniformSpace.toTopologicalSpace
  have eq : (fun i=>K (incDiskBox (u i)))=(fun i=>(uq i).val) :=
    funext fun i=>congrArg (fun z : ActualOutgoingFilledSeam x d n=>z.val.2) (agree (u i))
  have hcoords : original ↔ Filter.Tendsto (fun i=>(uq i).val) Filter.atTop (𝓝 bq.val) := by
    have h := emb.isEmbedding.isInducing.tendsto_nhds_iff (f:=fun i=>incDiskBox (u i)) (l:=Filter.atTop) (y:=q)
    change original ↔ Filter.Tendsto (fun i=>K (incDiskBox (u i))) Filter.atTop (𝓝 bq.val) at h
    rwa [eq] at h
  have h := hcoords.trans (outgoing827_relative_completion_iff x d n S hn k g sigma nu W0 V0 tuple
    B emb.isOpen_range bq Filter.atTop uq)
  refine ⟨h,?_⟩
  intro orig c hc
  exact tendsto_nhds_unique hc (h.mp orig)
#print axioms outgoing827_posted_window_completion
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
