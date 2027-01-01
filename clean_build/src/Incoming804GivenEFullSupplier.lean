import Incoming804FullInjectivity
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceUnknotNormalCoordinates
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001
open SourceActualIncomingBallNative001 SourceActualIncomingMetricDeck001 SourceNativeComplexCover
open KnotHolonomy.Dots.Development.ReferenceConnection (normalComplexCLM)
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
set_option allowUnsafeReducibility true in
attribute [local reducible] IncomingNativeFilledSeam



open SourceActualTwoCapComplement SourceActualIncomingNativeCapGauge001

open SourceActualIncomingAttachmentSmooth001
set_option warn.classDefReducibility false in
attribute [local instance] incomingNativeSeamTopology

open GG25Canonical
set_option allowUnsafeReducibility true in
attribute [local reducible] axisPlane punctBox


open GG02
set_option allowUnsafeReducibility true in
attribute [local reducible] axisBox fullDisk
set_option maxHeartbeats 500000


open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open ASDGeometry ASDAdjoint
open SourceNativeDiskRadial SourceNativeProductAngleCover


theorem incoming804_given_E_continuous_injective_extension
    (G : Completion.Geometry d.disk) (C : AdaptedNormalChart G)
    (hn : 0<n) (a : axisPlane) (ha : a.val∈C.chart.source)
    (hp : C.chart a.val∈range (originalCollarAmbient x d G false))
    (r : ℝ) (hr : 0<r) (U : Set (IncomingNativeFilledSeam x d n))
    (E : punctBox (a:=a) (R:=r) ≃ₜ U)
    (post : ∀ q,originalCollarAmbient x d G false (E q).val.val.1 =
      uniformizingMap G n C (origPunctPos q)) :
    ∃ ρ : ℝ,0<ρ ∧ ∃ hρ : ρ≤r,
    ∃ Z : C(axisBox a ρ,IncomingNativeFilledSeam x d n),
      (∀ (q : axisBox a ρ) (hq : q.2.val≠0),Z q=(E (punct778_fromFull hρ q hq)).val) ∧
      (∀ q,originalCollarAmbient x d G false (Z q).val.1 =
        uniformizingMap G n C (originalBoxPos q)) ∧
      (∀ q,(Z q).val.2=0 ↔ q.2.val=0) ∧
      (∀ q : axisBox a ρ,originalBoxPos q∈uniformizingSource G n C) ∧
      Injective Z ∧
      Continuous (fun q=>incoming773LiftPoint x d n (Z q)) ∧
      Injective (fun q=>incoming773LiftPoint x d n (Z q)) := by
  obtain ⟨ρ,hρ,h,Z,agree,posted,axis,source⟩ :=
    incoming804_given_signed_full_extension x d n G C hn a ha hp r hr U E post
  have inj := incoming804_full_extension_injective x d n G C h E Z agree posted axis source
  exact ⟨ρ,hρ,h,Z,agree,posted,axis,source,inj,
    (incoming800LiftPoint_openEmbedding x d n).continuous.comp Z.continuous,
    (incoming800LiftPoint_openEmbedding x d n).injective.comp inj⟩
#print axioms incoming804_given_E_continuous_injective_extension
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
