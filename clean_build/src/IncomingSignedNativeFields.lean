import GenuineSignedNativeAxisRemovalPass2
import ActualSignedActiveWindow
import Incoming787SameEWitnessPaths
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
def Actual798IncomingSignedField (hn:0<n) (p:Completion.Surface d.disk) (a:axisPlane) (β:ℝ):Prop:=
  letI:=S.completion.ambientCharts
  letI:=S.completion.ambientManifold
  ∃ r : ℝ,0<r ∧ ∃ U : Set (IncomingNativeFilledSeam x d n),IsOpen U ∧
    ∃ E : punctBox (a:=a) (R:=r) ≃ₜ U,
    ∃ H : ∀ q,(E q).val.val.2≠0 ∧
      origPunctPos q∈OffAxisSource n (S.atlas.charts p).chart ∧
      originalCollarAmbient x d S.completion false (E q).val.val.1=
        uniformizingMap S.completion n (S.atlas.charts p).chart (origPunctPos q),
    (∀s:ℝ,0<s → s≤r → Actual794FixedEndpointRemoval x d n S p a s) ∧
    ActiveOriginalSignedSubbox x d a r (fun q=>(E q).val.val.1) β ∧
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
theorem actual798IncomingSignedField_supplied
    (hn:0<n) (hS:S.GeometryConditions) (pos:PositiveNormalConvention S)
    (p:Completion.Surface d.disk) (a:axisPlane) (ha:a.val∈(S.atlas.charts p).chart.chart.source)
    (k0:UnitS3 × capAttachmentTimeOpen x d)
    (at0:(S.atlas.charts p).chart.chart a.val=originalCollarAmbient x d S.completion false k0)
    (g:∀ _z:CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ) (β:ℝ) (inside:k0.2.val<β):
    letI:=S.completion.ambientCharts
    letI:=S.completion.ambientManifold
    ∀gX:SmoothMetric (n:=4) (ActualTwoCapComplement x d S.completion),
      ActualSameCapMetricRestrictions x d n S hn g β gX → Actual798IncomingSignedField x d n S hn p a β:=by
  letI:=S.completion.ambientCharts
  letI:=S.completion.ambientManifold
  intro gX res
  obtain ⟨r,hr,U,hU,E,H,tail⟩:=incoming787_same_E_forward_inverse x d n S hn hS pos p a ha ⟨k0,at0.symm⟩ g
  exact ⟨r,hr,U,hU,E,H,fun s _ _=>actual794_fixedEndpointRemoval x d n S hS p a s,
    active795_original_smaller_signed_box x d n S p a false ha k0 at0 r hr (fun q=>(E q).val.val.1) (fun q=>(H q).2.2) β inside,tail β gX res⟩
#print axioms actual798IncomingSignedField_supplied
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
