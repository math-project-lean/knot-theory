import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01ActualAttachmentParameterSmooth
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology
open scoped ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualCollarIdentification Completion

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

def actualOriginalSidePoint (side : Bool) (p : UnitS3 × capAttachmentTimeOpen x d) :
    capAttachmentOriginalPiece x d G :=
  if side then capAttachmentOriginalPoint x d G p else incomingAttachmentOriginalPoint x d G p

theorem actualOriginalSidePoint_isOpenEmbedding (side : Bool) :
    IsOpenEmbedding (actualOriginalSidePoint x d G side) := by
  cases side
  · exact incomingAttachmentOriginalPoint_isOpenEmbedding x d G
  · exact capAttachmentOriginalPoint_isOpenEmbedding x d G

theorem actualOriginalSidePoint_value (side : Bool) (p : UnitS3 × capAttachmentTimeOpen x d) :
    letI := G.ambientCharts; letI := G.ambientManifold
    (actualOriginalSidePoint x d G side p).val =
      (actualEndDiffeomorph G side (actualShiftedAttachmentParameter x d p)).val := by
  letI := G.ambientCharts; letI := G.ambientManifold
  cases side <;> rfl

theorem actualOriginalSidePoint_smooth (side : Bool) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ContMDiff ambientEndModel (𝓡 4) ∞ (actualOriginalSidePoint x d G side) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  cases side
  · exact actualIncomingOriginalPoint_smooth x d G
  · exact actualOutgoingOriginalPoint_smooth x d G

def actualOriginalSideBand (side : Bool) : TopologicalSpace.Opens (capAttachmentOriginalPiece x d G) :=
  ⟨range (actualOriginalSidePoint x d G side),(actualOriginalSidePoint_isOpenEmbedding x d G side).isOpen_range⟩

def actualOriginalBandEndLift (side : Bool) (q : actualOriginalSideBand x d G side) :
    actualEndOpen G side := by
  letI := G.ambientCharts; letI := G.ambientManifold
  refine ⟨q.val.val,?_⟩
  
  obtain ⟨p,hp⟩ := q.property
  rw [← hp, actualOriginalSidePoint_value x d G side p]
  exact (actualEndDiffeomorph G side (actualShiftedAttachmentParameter x d p)).property

theorem actualOriginalBandEndLift_smooth (side : Bool) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ContMDiff (𝓡 4) (𝓡 4) ∞ (actualOriginalBandEndLift x d G side) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  apply (ContMDiff.subtypeVal_comp_iff (actualEndOpen G side) _).mp
  exact (contMDiff_subtype_val (U := capAttachmentOriginalPiece x d G)).comp
    (contMDiff_subtype_val (U := actualOriginalSideBand x d G side))

theorem actualOriginalBandEndInverse_readback (side : Bool)
    (q : actualOriginalSideBand x d G side)
    (p : UnitS3 × capAttachmentTimeOpen x d) (hp : actualOriginalSidePoint x d G side p = q.val) :
    letI := G.ambientCharts; letI := G.ambientManifold
    (actualEndDiffeomorph G side).symm (actualOriginalBandEndLift x d G side q) =
      actualShiftedAttachmentParameter x d p := by
  letI := G.ambientCharts; letI := G.ambientManifold
  have he : actualOriginalBandEndLift x d G side q =
      actualEndDiffeomorph G side (actualShiftedAttachmentParameter x d p) :=
    Subtype.ext ((congrArg (fun u : capAttachmentOriginalPiece x d G => u.val) hp.symm).trans (actualOriginalSidePoint_value x d G side p))
  rw [he,Diffeomorph.symm_apply_apply]

/-- Undo exactly the literal original ambient collar identification, with
time 2+t recovered by its inverse and then shifted back by 2. -/
def actualOriginalBandInverse (side : Bool) (q : actualOriginalSideBand x d G side) :
    UnitS3 × capAttachmentTimeOpen x d :=
  letI := G.ambientCharts; letI := G.ambientManifold
  let u := (actualEndDiffeomorph G side).symm (actualOriginalBandEndLift x d G side q)
  (u.1,⟨u.2.val-2,by
    obtain ⟨p,hp⟩ := q.property
    change (((actualEndDiffeomorph G side).symm
      (actualOriginalBandEndLift x d G side q)).2.val - 2) ∈ _
    rw [actualOriginalBandEndInverse_readback x d G side q p hp]
    have ht : (actualShiftedAttachmentParameter x d p).2.val - 2 = p.2.val := by
      change 2+p.2.val-2=p.2.val
      ring
    rw [ht]
    exact p.2.property⟩)

theorem actualOriginalBandInverse_readback (side : Bool) (q : actualOriginalSideBand x d G side)
    (p : UnitS3 × capAttachmentTimeOpen x d) (hp : actualOriginalSidePoint x d G side p = q.val) :
    actualOriginalBandInverse x d G side q = p := by
  letI := G.ambientCharts; letI := G.ambientManifold
  have he := actualOriginalBandEndInverse_readback x d G side q p hp
  apply Prod.ext
  · change ((actualEndDiffeomorph G side).symm (actualOriginalBandEndLift x d G side q)).1 = p.1
    exact congrArg (fun z : UnitS3 × Completion.PositiveTime => z.1) he
  · apply Subtype.ext
    change ((actualEndDiffeomorph G side).symm
      (actualOriginalBandEndLift x d G side q)).2.val - 2 = p.2.val
    rw [he]
    change 2 + p.2.val - 2 = p.2.val
    ring

theorem actualOriginalBandInverse_smooth (side : Bool) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ContMDiff (𝓡 4) ambientEndModel ∞ (actualOriginalBandInverse x d G side) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  have h := (actualEndDiffeomorph G side).symm.contMDiff.comp (actualOriginalBandEndLift_smooth x d G side)
  have ht : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q => (actualOriginalBandInverse x d G side q).2) := by
    apply (ContMDiff.subtypeVal_comp_iff (capAttachmentTimeOpen x d) _).mp
    simpa only [Function.comp_def, actualOriginalBandInverse] using (((contMDiff_subtype_val (U := Completion.positiveTimeOpen)).comp h.snd).sub
      (contMDiff_const (c := (2 : ℝ))))
  have hs : ContMDiff (𝓡 4) (𝓡 3) ∞ (fun q => (actualOriginalBandInverse x d G side q).1) := by
    change ContMDiff (𝓡 4) (𝓡 3) ∞ (fun q => ((actualEndDiffeomorph G side).symm
      (actualOriginalBandEndLift x d G side q)).1)
    exact h.fst
  exact hs.prodMk ht

def actualOriginalSideBandDiffeomorph (side : Bool) :
    letI := G.ambientCharts; letI := G.ambientManifold
    Diffeomorph ambientEndModel (𝓡 4)
      (UnitS3 × capAttachmentTimeOpen x d) (actualOriginalSideBand x d G side) ∞ := by
  letI := G.ambientCharts; letI := G.ambientManifold
  exact
    { toEquiv :=
        { toFun := fun p => ⟨actualOriginalSidePoint x d G side p,mem_range_self p⟩
          invFun := actualOriginalBandInverse x d G side
          left_inv := fun p => actualOriginalBandInverse_readback x d G side _ p rfl
          right_inv := fun q => by
            obtain ⟨p,hp⟩ := q.property
            apply Subtype.ext
            exact (congrArg _ (actualOriginalBandInverse_readback x d G side q p hp)).trans hp }
      contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff (actualOriginalSideBand x d G side) _).mp
        (actualOriginalSidePoint_smooth x d G side)
      contMDiff_invFun := actualOriginalBandInverse_smooth x d G side }

#print axioms actualOriginalSideBandDiffeomorph
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
