import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01ActualCapCollarHomotopy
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
abbrev punctBox := Metric.ball a R × puncturedNativeDisk R
theorem postedSeamHomotopy (k : C(axisBox a R,UnitS3 × capAttachmentTimeOpen x d))
    (H : C(punctBox (a:=a) (R:=R),SourceCapComplement x d))
    (hH : ∀ q,(H q).val.val=(capAttachmentCapPoint x d (k (incDiskBox q))).val) :
    ∃ P : C(punctBox (a:=a) (R:=R),trueCapParam x d),
      (∀ q,(P q).1.val=(k (incDiskBox q)).1 ∧ (P q).2=(k (incDiskBox q)).2) ∧
      (trueCapInterior x d).comp P=H ∧
      (((sourceCapBoundaryInclusion x d).comp (ContinuousMap.fst.comp P))).Homotopic H := by
  have ci : Continuous (incDiskBox (a:=a) (R:=R)) := continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
  have ck := k.continuous.comp ci
  have off (q) : (k (incDiskBox q)).1∉range d.representative := by
    intro hz
    have e := (capInteriorCollar_divisor_iff x d (capAttachmentParameter x d (k (incDiskBox q)))).mpr hz
    apply (H q).property; rw [hH]; exact e
  let P : C(punctBox (a:=a) (R:=R),trueCapParam x d) :=
    ⟨fun q=>(⟨(k (incDiskBox q)).1,off q⟩,(k (incDiskBox q)).2),
      ((continuous_fst.comp ck).subtype_mk _).prodMk (continuous_snd.comp ck)⟩
  have eh : (trueCapInterior x d).comp P=H := by
    apply ContinuousMap.ext; intro q; exact Subtype.ext (Subtype.ext ((actualInteriorPosting x d (P q)).trans (hH q).symm))
  refine ⟨P,fun _=>⟨rfl,rfl⟩,eh,?_⟩
  rw [←eh]; exact ⟨(actualCollarToBoundary x d).compContinuousMap P⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.postedSeamHomotopy
