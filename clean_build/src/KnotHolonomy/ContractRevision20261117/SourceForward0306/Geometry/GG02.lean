import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02Elementary
import Outgoing801GivenForwardInverseV3
import Incoming801GivenForwardInverseV3
import GenuineSignedNativeAxisRemovalPass2
import ExactMeasuredPhysicalOrbitCoversPass2
set_option allowUnsafeReducibility true in
attribute [local reducible] KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.IncomingNativeFilledSeam KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.punctBox KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.axisPlane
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
open SourceActualIncomingGlobalMetric001 SourceActualIncomingMetricRestriction001 SourceActualIncomingNativeCapGauge001
open SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
open KnotHolonomy.ContractRevision20261110.SourceActualCapOrdinaryMetric001
open scoped BigOperators
def RegisteredIncomingSignedLengths (hn:0<n) (p:Completion.Surface d.disk) (a:axisPlane) (β:ℝ) : Prop :=
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ (r : ℝ) (U : Set (IncomingNativeFilledSeam x d n))
      (E : punctBox (a:=a) (R:=r) ≃ₜ U)
      (H : ∀ q,(E q).val.val.2≠0 ∧
      origPunctPos q∈OffAxisSource n (S.atlas.charts p).chart ∧
      originalCollarAmbient x d S.completion false (E q).val.val.1=
        uniformizingMap S.completion n (S.atlas.charts p).chart (origPunctPos q)),
    let A := {q | (E q).val.val.1.2.val < β}
    let ret : A → retainedOriginalComplementOpen x d S.completion β := fun q =>
      incoming755_retainedPoint x d S.completion n β (E q.val).val (H q.val).1 q.property
    let up : A → incomingCapBall := fun q=>incoming773LiftPoint x d n (E q.val).val
    incoming787ForwardProperty x d n S hn p β ret up (fun q : A=>origPunctPos q.val) ∧
    ∀ N : ℕ,
    let B : Set U := {v | v.val.val.1.2.val < β}
    let F := restricted755_homeomorph E B
    ∀ ζ : Fin (N+1) → ℝ → B,
    let η := fun i t=>F.symm (ζ i t)
    (∀ i t,t∈Icc (0:ℝ) 1 → ContinuousAt (ζ i) t) →
    (∀ i t,t∈Icc (0:ℝ) 1 →
      ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 4) 1 (fun s=>incoming773LiftPoint x d n (ζ i s).val.val) t) →
    (∀ i : Fin N,ζ i.castSucc 1=ζ i.succ 0) →
    (∀ i t,up (η i t)=incoming773LiftPoint x d n (ζ i t).val.val) ∧
    incoming787FiniteConclusion x d n S hn p β ret up (fun q : A=>origPunctPos q.val) N η
set_option allowUnsafeReducibility true in
attribute [local reducible] ActualOutgoingFilledSeam
def RegisteredOutgoingSignedLengths (hn:0<n) (p:Completion.Surface d.disk) (a:axisPlane)
    (g:∀ _z:CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ) (β:ℝ):Prop :=
  ∀ (r:ℝ) (U:Set (ActualOutgoingFilledSeam x d n)) (E:punctBox (a:=a) (R:=r) ≃ₜ U)
    (H:Outgoing794Posting x d n S p a r U E),
    Outgoing794Forward x d n S hn p a r U E H g β ∧ Outgoing794Inverse x d n S hn p a r U E H g β
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
end
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
open Set Function Filter Topology MeasureTheory Manifold Bundle
open scoped Topology ENNReal Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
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
/-- The two fixed GG02 fields on the literal caps and native box. The first is stated for
every supplied physically posted chart; in particular it does not reselect the signed GG01 map. -/
structure GG02Data (x:TargetSpectralPoint) (d:SourceWorkingDisk x) (n:ℕ) (hn:0<n)
    (S:ASDSetup.Raw.{u} d.disk n x.omega)
    (g:∀ _z:CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ) (gamma:ℝ):Prop where
  signedLengths :
    (∀ (p:Completion.Surface d.disk) (a:axisPlane), RegisteredIncomingSignedLengths x d n S hn p a gamma) ∧
    (∀ (p:Completion.Surface d.disk) (a:axisPlane), RegisteredOutgoingSignedLengths x d n S hn p a g gamma)
  removeNormalAxis :
    ∀ (p:Completion.Surface d.disk) (a:axisPlane) (r:ℝ), Actual794FixedEndpointRemoval x d n S p a r
namespace GG02Data
theorem ofPhysical (hS:S.GeometryConditions) (hn:0<n) (k:Circle)
    (g:∀ _z:CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (sigma:Measure (CapFilledCarrier x d n)) (nu:Measure ClosedBall4)
    (W:TopologicalSpace.Opens (CapFilledCarrier x d n)) (V:TopologicalSpace.Opens ClosedBall4) (gamma:ℝ) :
    letI:=S.completion.ambientCharts
    letI:=S.completion.ambientManifold
    letI:=capFilledChartedSpace x d n hn
    letI:=capFilledIsManifold x d n hn
    ∀ gX:SmoothMetric (n:=4) (ActualTwoCapComplement x d S.completion),
    ActualOutgoingPhysicalTuple x d n S hn k g sigma nu W V →
    ActualSameCapMetricRestrictions x d n S hn g gamma gX → GG02Data x d n hn S g gamma := by
  letI:=S.completion.ambientCharts
  letI:=S.completion.ambientManifold
  letI:=capFilledChartedSpace x d n hn
  letI:=capFilledIsManifold x d n hn
  intro gX phys res
  have deck:=exactR013OutgoingDeck_readback x d n S hn k g sigma nu W V phys
  refine ⟨⟨?_,?_⟩,actual794_fixedEndpointRemoval x d n S hS⟩
  · intro p a r U E H
    exact incoming801_given_forwardinverse x d n S hn hS p a g r U E H gamma gX res
  · intro p a r U E H
    exact outgoing801_given_forwardinverse x d n S hn hS p a g deck r U E H gamma gX res
end GG02Data
theorem exists_GG02Data_actual_same_witness (hS:S.GeometryConditions) (hn:0<n) (k:Circle) :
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
      GG02Data x d n hn S g gamma := by
  letI:=S.completion.ambientCharts
  letI:=S.completion.ambientManifold
  letI:=capFilledChartedSpace x d n hn
  letI:=capFilledIsManifold x d n hn
  obtain ⟨g,sigma,nu,W,V,gamma,gX,mu,phys,hg,hw,hb,res,meas,fin,nul,pm,_⟩ :=
    exact013PhysicalFullMetricOrbitCoversInCompletion x d n S hS hn k
  exact ⟨g,sigma,nu,W,V,gamma,gX,mu,phys,hg,hw,hb,res,meas,fin,nul,pm,
    GG02Data.ofPhysical x d n S hS hn k g sigma nu W V gamma gX phys res⟩
#print axioms GG02Data.ofPhysical
#print axioms exists_GG02Data_actual_same_witness
end KnotHolonomy.ContractRevision20261117.SourceForward0306
