import KnotHolonomy.ContractRevision20261110.SourceActualCapAttachment
import KnotHolonomy.ContractRevision20261109.SourceSmoothCollarInclusions

/-!
Smoothness of the same actual SOURCE cap attachment.  Both chart inverses
are read back through the previously verified literal cap flow and original
end diffeomorphisms.  No smooth overlap, cap cast, or replacement original
completion is supplied as an assumption.
The incoming end, orientation, bundle and closed operator still require
their own direct constructions; this proves the ordinary smooth attachment.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option maxRecDepth 4096
open Set Function Manifold Filter Topology Metric
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261110.SourceActualCapAttachmentSmooth
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap
open SourceActualCapSphereCoordinates SourceActualCapSphereRegularity
open SourceActualCapInteriorCollar SourceActualCapOriginalCollar
open SourceActualCollarIdentification SourceTruncatedCollarGluing SourceOpenCollarGluing
open SourceSmoothCollarGluing SourceActualCapAttachment

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem capAttachmentParameter_smooth :
    ContMDiff SphereTimeModel SphereTimeModel ∞ (capAttachmentParameter x d) := by
  apply (ContMDiff.subtypeVal_comp_iff (capInteriorParameterOpen x d) _).mp
  exact contMDiff_fst.prodMk (contMDiff_subtype_val.comp contMDiff_snd)

theorem capAttachmentCapPoint_smooth :
    ContMDiff SphereTimeModel (𝓡 4) ∞ (capAttachmentCapPoint x d) := by
  apply (ContMDiff.subtypeVal_comp_iff (capAttachmentBall x d) _).mp
  exact (contMDiff_subtype_val (U := capInteriorCollarOpen x d)).comp
    ((capInteriorCollarDiffeomorph x d).contMDiff.comp (capAttachmentParameter_smooth x d))

def capAttachmentCapImage : TopologicalSpace.Opens (capAttachmentBall x d) :=
  ⟨range (capAttachmentCapPoint x d),(capAttachmentCapPoint_isOpenEmbedding x d).isOpen_range⟩

def capAttachmentCapImageToCollar (y : capAttachmentCapImage x d) :
    capInteriorCollarOpen x d :=
  ⟨y.val.val,by
    obtain ⟨p,hp⟩ := y.property
    rw [← hp]
    exact (capInteriorCollarDiffeomorph x d (capAttachmentParameter x d p)).property⟩

theorem capAttachmentCapImageToCollar_smooth :
    ContMDiff (𝓡 4) (𝓡 4) ∞ (capAttachmentCapImageToCollar x d) := by
  apply (ContMDiff.subtypeVal_comp_iff (capInteriorCollarOpen x d) _).mp
  exact (contMDiff_subtype_val (U := capAttachmentBall x d)).comp
    (contMDiff_subtype_val (U := capAttachmentCapImage x d))

def capAttachmentCapChart :
    OpenPartialHomeomorph (UnitS3 × capAttachmentTimeOpen x d) (capAttachmentBall x d) := by
  letI : Nonempty (UnitS3 × capAttachmentTimeOpen x d) := ⟨capAttachmentAnchor x d⟩
  exact (capAttachmentCapPoint_isOpenEmbedding x d).toOpenPartialHomeomorph
    (capAttachmentCapPoint x d)

def capAttachmentCapInverse (y : capAttachmentCapImage x d) :
    UnitS3 × capAttachmentTimeOpen x d :=
  (capAttachmentCapChart x d).symm y.val

theorem capAttachmentCapInverse_readback (y : capAttachmentCapImage x d) :
    (capInteriorCollarDiffeomorph x d).symm (capAttachmentCapImageToCollar x d y) =
      capAttachmentParameter x d (capAttachmentCapInverse x d y) := by
  rcases y with ⟨y,p,rfl⟩
  have h := (capAttachmentCapChart x d).left_inv (mem_univ p)
  change (capAttachmentCapChart x d).symm (capAttachmentCapPoint x d p)=p at h
  change (capInteriorCollarDiffeomorph x d).symm
    (capInteriorCollarDiffeomorph x d (capAttachmentParameter x d p)) =
    capAttachmentParameter x d
      ((capAttachmentCapChart x d).symm (capAttachmentCapPoint x d p))
  rw [Diffeomorph.symm_apply_apply,h]

theorem capAttachmentCapInverse_smooth :
    ContMDiff (𝓡 4) SphereTimeModel ∞ (capAttachmentCapInverse x d) := by
  have he := contMDiff_subtype_val.comp
    ((capInteriorCollarDiffeomorph x d).symm.contMDiff.comp
      (capAttachmentCapImageToCollar_smooth x d))
  have hf : ContMDiff (𝓡 4) (𝓡 3) ∞
      (fun y => (capAttachmentCapInverse x d y).1) := by
    apply he.fst.congr
    intro y
    exact (congrArg (fun p : capInteriorParameterOpen x d => p.val.1)
      (capAttachmentCapInverse_readback x d y)).symm
  have ht : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞
      (fun y => (capAttachmentCapInverse x d y).2) := by
    apply (ContMDiff.subtypeVal_comp_iff (capAttachmentTimeOpen x d) _).mp
    apply he.snd.congr
    intro y
    exact (congrArg (fun p : capInteriorParameterOpen x d => p.val.2)
      (capAttachmentCapInverse_readback x d y)).symm
  exact hf.prodMk ht

theorem capAttachmentCapChart_inverse_smoothOn :
    ContMDiffOn (𝓡 4) SphereTimeModel ∞ (capAttachmentCapChart x d).symm
      (capAttachmentCapChart x d).target := by
  intro y hy
  have hy' : y ∈ capAttachmentCapImage x d := by
    change y ∈ range (capAttachmentCapPoint x d)
    simpa only [capAttachmentCapChart,IsOpenEmbedding.toOpenPartialHomeomorph_target] using hy
  exact ((contMDiffAt_subtype_iff (U := capAttachmentCapImage x d) (x := ⟨y,hy'⟩)).mp
    (capAttachmentCapInverse_smooth x d ⟨y,hy'⟩)).contMDiffWithinAt

theorem capAttachmentShift_smooth :
    ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (capAttachmentShift x d) := by
  apply (ContMDiff.subtypeVal_comp_iff Completion.positiveTimeOpen _).mp
  exact contMDiff_const.add contMDiff_subtype_val

variable (G : Completion.Geometry d.disk)

theorem capAttachmentOriginalPoint_smooth :
    letI := G.ambientCharts; letI := G.ambientManifold
    ContMDiff SphereTimeModel (𝓡 4) ∞ (capAttachmentOriginalPoint x d G) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  apply (ContMDiff.subtypeVal_comp_iff (capAttachmentOriginalPiece x d G) _).mp
  exact (contMDiff_subtype_val (U := actualEndOpen G true)).comp
    ((actualEndDiffeomorph G true).contMDiff.comp
      (contMDiff_id.prodMap (capAttachmentShift_smooth x d)))

def capAttachmentOriginalImage : TopologicalSpace.Opens (capAttachmentOriginalPiece x d G) :=
  ⟨range (capAttachmentOriginalPoint x d G),
    (capAttachmentOriginalPoint_isOpenEmbedding x d G).isOpen_range⟩

def capAttachmentOriginalImageToEnd (y : capAttachmentOriginalImage x d G) :
    actualEndOpen G true :=
  ⟨y.val.val,by
    obtain ⟨p,hp⟩ := y.property
    rw [← hp]
    exact (actualEndDiffeomorph G true (p.1,capAttachmentShift x d p.2)).property⟩

theorem capAttachmentOriginalImageToEnd_smooth :
    letI := G.ambientCharts; letI := G.ambientManifold
    ContMDiff (𝓡 4) (𝓡 4) ∞ (capAttachmentOriginalImageToEnd x d G) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  apply (ContMDiff.subtypeVal_comp_iff (actualEndOpen G true) _).mp
  exact (contMDiff_subtype_val (U := capAttachmentOriginalPiece x d G)).comp
    (contMDiff_subtype_val (U := capAttachmentOriginalImage x d G))

def capAttachmentOriginalChart :
    OpenPartialHomeomorph (UnitS3 × capAttachmentTimeOpen x d)
      (capAttachmentOriginalPiece x d G) := by
  letI : Nonempty (UnitS3 × capAttachmentTimeOpen x d) := ⟨capAttachmentAnchor x d⟩
  exact (capAttachmentOriginalPoint_isOpenEmbedding x d G).toOpenPartialHomeomorph
    (capAttachmentOriginalPoint x d G)

def capAttachmentOriginalInverse (y : capAttachmentOriginalImage x d G) :
    UnitS3 × capAttachmentTimeOpen x d :=
  (capAttachmentOriginalChart x d G).symm y.val

theorem capAttachmentOriginalInverse_readback (y : capAttachmentOriginalImage x d G) :
    letI := G.ambientCharts; letI := G.ambientManifold
    (actualEndDiffeomorph G true).symm (capAttachmentOriginalImageToEnd x d G y) =
      ((capAttachmentOriginalInverse x d G y).1,
        capAttachmentShift x d (capAttachmentOriginalInverse x d G y).2) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  rcases y with ⟨y,p,rfl⟩
  have h := (capAttachmentOriginalChart x d G).left_inv (mem_univ p)
  change (capAttachmentOriginalChart x d G).symm (capAttachmentOriginalPoint x d G p)=p at h
  change (actualEndDiffeomorph G true).symm
    (actualEndDiffeomorph G true (p.1,capAttachmentShift x d p.2)) =
    (((capAttachmentOriginalChart x d G).symm (capAttachmentOriginalPoint x d G p)).1,
      capAttachmentShift x d
        ((capAttachmentOriginalChart x d G).symm (capAttachmentOriginalPoint x d G p)).2)
  rw [Diffeomorph.symm_apply_apply,h]

theorem capAttachmentOriginalInverse_smooth :
    letI := G.ambientCharts; letI := G.ambientManifold
    ContMDiff (𝓡 4) SphereTimeModel ∞ (capAttachmentOriginalInverse x d G) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  have he := (actualEndDiffeomorph G true).symm.contMDiff.comp
    (capAttachmentOriginalImageToEnd_smooth x d G)
  have hf : ContMDiff (𝓡 4) (𝓡 3) ∞
      (fun y => (capAttachmentOriginalInverse x d G y).1) := by
    apply he.fst.congr
    intro y
    exact (congrArg Prod.fst (capAttachmentOriginalInverse_readback x d G y)).symm
  have ht : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞
      (fun y => (capAttachmentOriginalInverse x d G y).2) := by
    apply (ContMDiff.subtypeVal_comp_iff (capAttachmentTimeOpen x d) _).mp
    apply ((contMDiff_subtype_val.comp he.snd).sub contMDiff_const).congr
    intro y
    have h := congrArg (fun p : UnitS3 × Completion.PositiveTime => p.2.val)
      (capAttachmentOriginalInverse_readback x d G y)
    change (capAttachmentOriginalInverse x d G y).2.val =
      ((actualEndDiffeomorph G true).symm (capAttachmentOriginalImageToEnd x d G y)).2.val - 2
    rw [h]
    change (capAttachmentOriginalInverse x d G y).2.val =
      2+(capAttachmentOriginalInverse x d G y).2.val-2
    ring
  exact hf.prodMk ht

theorem capAttachmentOriginalChart_inverse_smoothOn :
    letI := G.ambientCharts; letI := G.ambientManifold
    ContMDiffOn (𝓡 4) SphereTimeModel ∞ (capAttachmentOriginalChart x d G).symm
      (capAttachmentOriginalChart x d G).target := by
  letI := G.ambientCharts; letI := G.ambientManifold
  intro y hy
  have hy' : y ∈ capAttachmentOriginalImage x d G := by
    change y ∈ range (capAttachmentOriginalPoint x d G)
    simpa only [capAttachmentOriginalChart,IsOpenEmbedding.toOpenPartialHomeomorph_target] using hy
  exact ((contMDiffAt_subtype_iff (U := capAttachmentOriginalImage x d G) (x := ⟨y,hy'⟩)).mp
    (capAttachmentOriginalInverse_smooth x d G ⟨y,hy'⟩)).contMDiffWithinAt

theorem actualCapOverlap_smoothOn :
    letI := G.ambientCharts; letI := G.ambientManifold
    ContMDiffOn (𝓡 4) (𝓡 4) ∞ (actualCapOverlap x d G) (actualCapOverlap x d G).source := by
  letI := G.ambientCharts; letI := G.ambientManifold
  exact (capAttachmentOriginalPoint_smooth x d G).comp_contMDiffOn
    ((capAttachmentCapChart_inverse_smoothOn x d).mono (fun _ h => h.1))

theorem actualCapOverlap_inverse_smoothOn :
    letI := G.ambientCharts; letI := G.ambientManifold
    ContMDiffOn (𝓡 4) (𝓡 4) ∞ (actualCapOverlap x d G).symm (actualCapOverlap x d G).target := by
  letI := G.ambientCharts; letI := G.ambientManifold
  exact (capAttachmentCapPoint_smooth x d).comp_contMDiffOn
    ((capAttachmentOriginalChart_inverse_smoothOn x d G).mono (fun _ h => h.1))

theorem actualCapAttachment_isManifold :
    letI := G.ambientCharts; letI := G.ambientManifold
    IsManifold (𝓡 4) ∞ (GluedCollar (actualCapOverlap x d G)) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  exact gluedCollar_isManifold (𝓡 4) (actualCapOverlap x d G)
    (actualCapOverlap_smoothOn x d G) (actualCapOverlap_inverse_smoothOn x d G)

theorem actualCapAttachment_secondCountable :
    SecondCountableTopology (GluedCollar (actualCapOverlap x d G)) := by
  letI := G.ambientSecondCountable
  infer_instance

#print axioms actualCapAttachment_isManifold
#print axioms actualCapAttachment_secondCountable
end KnotHolonomy.ContractRevision20261110.SourceActualCapAttachmentSmooth
