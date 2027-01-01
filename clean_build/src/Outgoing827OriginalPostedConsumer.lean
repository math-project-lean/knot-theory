import Outgoing827PostedWindowCompletion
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
def Outgoing827WindowReadout (hn : 0<n)
    (g : ∀ _z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ)
    {a : axisPlane} {δ : ℝ} (W : Set (ActualOutgoingFilledSeam x d n))
    (F : punctBox (a:=a) (R:=δ) ≃ₜ W)
    (L : C(axisBox a δ,ActualOutgoingFilledSeam x d n))
    (agree : ∀ q : punctBox (a:=a) (R:=δ),L (incDiskBox q)=(F q).val) : Prop :=
  ∀ (u : ℕ → punctBox (a:=a) (R:=δ)) (q : axisBox a δ),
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
        c=(bq : UniformSpace.Completion B))

theorem outgoing827_original_posted_window_readout (hn : 0<n)
    (g : ∀ _z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (k : Circle) (sigma : Measure (CapFilledCarrier x d n)) (nu : Measure ClosedBall4)
    (W0 : TopologicalSpace.Opens (CapFilledCarrier x d n)) (V0 : TopologicalSpace.Opens ClosedBall4)
    (tuple : ActualOutgoingPhysicalTuple x d n S hn k g sigma nu W0 V0)
    (p : Completion.Surface d.disk) (a : axisPlane) (r β : ℝ)
    (U : Set (ActualOutgoingFilledSeam x d n)) (E : punctBox (a:=a) (R:=r) ≃ₜ U)
    (H : Outgoing822PostedWindow x d n S hn p a r β U E) :
    ∃ δ : ℝ,0<δ ∧ ∃ hδ : δ≤r,∃ W : Set (ActualOutgoingFilledSeam x d n),IsOpen W ∧ W⊆U ∧
    ∃ F : punctBox (a:=a) (R:=δ) ≃ₜ W,
    (∀ q,(F q).val=(E (signed770_shrink hδ q)).val) ∧
    (∀ q,(F q).val.val.1.2.val<β) ∧
    ∃ L : C(axisBox a δ,ActualOutgoingFilledSeam x d n),
    IsOpenEmbedding (fun q=>(L q).val.2) ∧
    ∃ agree : ∀ q : punctBox (a:=a) (R:=δ),L (incDiskBox q)=(F q).val,
    (∀ q,originalCollarAmbient x d S.completion true (L q).val.1=
      uniformizingMap S.completion n (S.atlas.charts p).chart (originalBoxPos q)) ∧
    (∀ q,(L q).val.2∈range (capBranchInclusion x d n) ↔ q.2.val=0) ∧
    Outgoing822DeckData x d n hn L ∧ Outgoing827WindowReadout x d n hn g W F L agree := by
  obtain ⟨δ,hδ,hd,W,ow,wu,F,ag,act,L,_ol,ok,agree,post,_source,axis,_ran,dd⟩ := H
  refine ⟨δ,hδ,hd,W,ow,wu,F,ag,act,L,ok,agree,post,axis,dd,?_⟩
  intro u q
  exact outgoing827_posted_window_completion x d n S hn g k sigma nu W0 V0 tuple W F L ok agree u q
#print axioms outgoing827_original_posted_window_readout
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
