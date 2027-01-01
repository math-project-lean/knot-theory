import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01ActualSeamTraceHomotopy
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier SourceUnknotNormalCoordinates
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001 SourceActualIncomingAttachment001
open GG25Canonical GP01 GG13
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk) (C : AdaptedNormalChart G)
open GG17 GG13CoverNative
open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeProductAngleCover SourceCapLocalNativeLift
variable (n : ℕ) (hn : 0<n)
open SourceActualSeifertCap SourceActualCapCyclicCover
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open SourceCapBranchedTopology
open SourceActualCapNormalCharts SourceActualCapLocalNativeTube SourceCapNativeTubeDiffeomorph
open SourceCapHalfspaceModel SourceActualCapContractibleCharts
open KnotHolonomy.Geometry.SurfaceLocalGeometry (Plane)
open SourceActualCapSphereCoordinates SourceActualCapSphereRegularity SourceActualCapInteriorCollar
open SourceCapPointMeridianCharacter SourcePositiveMeridianCharacter KnotHolonomy.Family.KnotComplement
open scoped Topology ContDiff
variable {a : axisPlane} {R : ℝ}
open GG20 GG24
theorem actualSeamTraceCharacter (k : C(axisBox a R,UnitS3 × capAttachmentTimeOpen x d))
    (H : C(punctBox (a:=a) (R:=R),SourceCapComplement x d))
    (hH : ∀ q,(H q).val.val=(capAttachmentCapPoint x d (k (incDiskBox q))).val) :
    ∃ Q : C(punctBox (a:=a) (R:=R),Complement d.representative),
    (∀ q,(Q q).val=(k (incDiskBox q)).1) ∧ ∀ (v : punctBox (a:=a) (R:=R)) (g : FundamentalGroup _ v),
      capLinkingCharacterAt x d (H v) (FundamentalGroup.map H v g) =
      originalBoundaryCapInteger x d (Q v) (FundamentalGroup.map Q v g) := by
  obtain ⟨P,eq,_,⟨h⟩⟩ := postedSeamHomotopy x d k H hH
  let Q := ContinuousMap.fst.comp P
  refine ⟨Q,fun q=>(eq q).1,?_⟩
  intro v g
  have e := h.fundamentalGroupMulEquivOfPath_evalAt_map v g
  rw [←e]
  rw [capLinkingCharacterAt_baseChange]
  induction g using Quotient.inductionOn with
  | _ γ => rfl
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.actualSeamTraceCharacter
