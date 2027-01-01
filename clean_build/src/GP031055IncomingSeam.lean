import GP031054ActualOrientationGate
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031055
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031042RadialV2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031042Band
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043Outgoing
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043OverlapV2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031044Record
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045Divisor
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031046
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031047
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031048
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031049
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031050
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031051
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031052
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031053
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031054
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualIncomingUnknotCollar001 SourceActualCapInteriorCollar
open SourceActualCapSphereCoordinates SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261029.ActualNegativeCollarDerivative
open KnotHolonomy.ContractRevision20261110.SourceOriginalAxisAmbientOrientation
local notation "V4" => KnotHolonomy.Dots.SharedGeometry.E4
local notation "V3" => EuclideanSpace ℝ (Fin 3)
open Geometry.GP01
open SourceActualSeifertCap SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
abbrev IncomingSurfaceParam := Circle × capAttachmentTimeOpen x d
def incomingKnotParam (u : IncomingSurfaceParam x d) : UnitS3 × capAttachmentTimeOpen x d :=
  (unknotRepresentative u.1,u.2)
def incomingCapSeamPt (u : IncomingSurfaceParam x d) : incomingCapDivisor :=
  ⟨incomingAttachmentCapPoint x d (incomingKnotParam x d u),
    (incomingCapPoint_divisor_iff _ (capAttachmentWidth_pos x d) _).mpr (mem_range_self _)⟩
def incomingDiskSeamPt (u : IncomingSurfaceParam x d) : physicalIncomingDisk :=
  incomingPlaneDiskHomeomorph.symm (incomingCapSeamPt x d u)
def incomingOriginalSurfaceSeamPt (u : IncomingSurfaceParam x d) : originalSurfacePortion x d G :=
  ⟨actualOpenSurfaceEnd d.disk false (u.1,capAttachmentShift x d u.2),by
    have h := (incomingAttachmentOriginalPoint x d G (incomingKnotParam x d u)).property
    change Completion.surfaceMap d.disk _ ∈ (capAttachmentOriginalPiece x d G : Set _)
    rw [actualOpenSurfaceEnd_ambient]
    exact h⟩
theorem incomingDiskSeam_raw (u : IncomingSurfaceParam x d) :
    incomingDiskToBall (incomingDiskSeamPt x d u) = incomingAttachmentCapPoint x d (incomingKnotParam x d u) := by
  exact congrArg Subtype.val (incomingPlaneDiskHomeomorph.apply_symm_apply (incomingCapSeamPt x d u))
theorem incomingRetainedSeam_raw (u : IncomingSurfaceParam x d) :
    originalSurfacePointInPiece x d G (incomingOriginalSurfaceSeamPt x d G u) =
      incomingAttachmentOriginalPoint x d G (incomingKnotParam x d u) := by
  apply Subtype.ext
  exact actualOpenSurfaceEnd_ambient d.disk false _
theorem incoming_exact_seam (u : IncomingSurfaceParam x d) :
    incomingDiskInDivisor x d G (incomingDiskSeamPt x d u) =
      retainedInDivisor x d G (incomingOriginalSurfaceSeamPt x d G u) := by
  apply Subtype.ext
  change leftInclusion _ (Sum.inr (incomingDiskToBall _)) = rightInclusion _ (originalSurfacePointInPiece _ _ _ _)
  rw [left_right_eq_iff,incomingDiskSeam_raw,incomingRetainedSeam_raw]
  let v : actualTwoCapParameters x d := Sum.inr (incomingKnotParam x d u)
  exact ⟨(actualTwoCapOverlap_source x d G ▸ mem_range_self v),actualTwoCapOverlap_on x d G v⟩
theorem incomingRetainedSeam_smooth :
    letI := G.surfaceCharts
    ContMDiff Completion.surfaceEndModel (𝓡 2) ∞ (incomingOriginalSurfaceSeamPt x d G) := by
  let := G.surfaceCharts
  let := G.surfaceManifold
  apply (ContMDiff.subtypeVal_comp_iff _ _).mp
  exact (actualOpenSurfaceEnd_contMDiff G false).comp
    (contMDiff_fst.prodMk ((actualAttachmentShift_smooth x d).comp contMDiff_snd))
theorem incoming_seam_full_graph (z : physicalIncomingDisk) (p : originalSurfacePortion x d G) :
    incomingDiskInDivisor x d G z = retainedInDivisor x d G p ↔
    ∃ u : IncomingSurfaceParam x d, z = incomingDiskSeamPt x d u ∧ p = incomingOriginalSurfaceSeamPt x d G u := by
  constructor
  · intro e
    have eq := congrArg Subtype.val e
    change leftInclusion _ (Sum.inr (incomingDiskToBall z)) = rightInclusion _ (originalSurfacePointInPiece _ _ _ p) at eq
    rw [left_right_eq_iff,actualTwoCapOverlap_source] at eq
    obtain ⟨⟨w,hw⟩,_⟩ := eq
    cases w with
    | inl t => cases hw
    | inr t =>
      have ht : incomingAttachmentCapPoint x d t = incomingDiskToBall z := Sum.inr.inj hw
      have hd : incomingAttachmentCapPoint x d t ∈ incomingCapDivisor := ht ▸ (incomingPlaneDiskHomeomorph z).property
      obtain ⟨c,hc⟩ := (incomingCapPoint_divisor_iff _ (capAttachmentWidth_pos x d) t).mp hd
      let u : IncomingSurfaceParam x d := (c,t.2)
      have hp : incomingKnotParam x d u = t := Prod.ext hc rfl
      have hz : z = incomingDiskSeamPt x d u := by
        apply incomingPlaneDiskHomeomorph.injective
        apply Subtype.ext
        change incomingDiskToBall z = incomingDiskToBall _
        rw [incomingDiskSeam_raw,hp,ht]
      exact ⟨u,hz,(retainedInDivisor_open x d G).injective (e.symm.trans (hz ▸ incoming_exact_seam x d G u))⟩
  · rintro ⟨u,rfl,rfl⟩
    exact incoming_exact_seam x d G u
#print axioms incoming_seam_full_graph
#print axioms incomingRetainedSeam_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031055
