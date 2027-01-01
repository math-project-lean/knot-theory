import Incoming804GivenSignedExtensionV2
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

theorem incoming804_full_extension_injective
    (G : Completion.Geometry d.disk) (C : AdaptedNormalChart G) {a : axisPlane} {r ρ : ℝ} (hρ : ρ≤r)
    {U : Set (IncomingNativeFilledSeam x d n)} (E : punctBox (a:=a) (R:=r) ≃ₜ U)
    (Z : C(axisBox a ρ,IncomingNativeFilledSeam x d n))
    (agree : ∀ (q : axisBox a ρ) (hq : q.2.val≠0),Z q=(E (punct778_fromFull hρ q hq)).val)
    (post : ∀ q,originalCollarAmbient x d G false (Z q).val.1 =
      uniformizingMap G n C (originalBoxPos q))
    (axis : ∀ q,(Z q).val.2=0 ↔ q.2.val=0)
    (source : ∀ q : axisBox a ρ,originalBoxPos q∈uniformizingSource G n C) :
    Injective Z := by
  intro q w eq
  have ez : (Z q).val.2=(Z w).val.2 := congrArg (fun z : IncomingNativeFilledSeam x d n=>z.val.2) eq
  have za : q.2.val=0 ↔ w.2.val=0 := by
    rw [←axis q,←axis w,ez]
  by_cases hq : q.2.val=0
  · have hw := za.mp hq
    have ep : uniformizingMap G n C (originalBoxPos q)=
        uniformizingMap G n C (originalBoxPos w) := by
      rw [←post q,←post w,eq]
    have ec := C.chart.injOn (source q) (source w) ep
    change normalUniformizingCoordinates n (axisBoxJoin (q.1.val,q.2.val))=
      normalUniformizingCoordinates n (axisBoxJoin (w.1.val,w.2.val)) at ec
    rw [join_cov,join_cov] at ec
    have et := congrArg (fun v=>(boxSplit v).1) ec
    simp only [boxSplit_join] at et
    apply Prod.ext
    · exact Subtype.ext et
    · exact Subtype.ext (hq.trans hw.symm)
  · have hw : w.2.val≠0 := fun e=>hq (za.mpr e)
    have ee : E (punct778_fromFull hρ q hq)=E (punct778_fromFull hρ w hw) :=
      Subtype.ext ((agree q hq).symm.trans (eq.trans (agree w hw)))
    have e := E.injective ee
    apply Prod.ext
    · exact Subtype.ext (congrArg (fun v=>v.1.val) e)
    · exact Subtype.ext (congrArg (fun v=>v.2.val) e)

#print axioms incoming804_full_extension_injective
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
