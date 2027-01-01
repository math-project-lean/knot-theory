import KnotHolonomy.ContractRevision20261110.SourceActualIncomingAttachment001
import KnotHolonomy.ContractRevision20261110.SourceActualCapAttachmentSmooth

/-! Smoothness of the literal incoming unknot attachment. The radial inverse
is read back as norm-normalization and the affine inverse radius clock.
The original-end half reuses the reviewed outgoing proof with the actual
incoming end diffeomorphism. No smoothness field is added to Input. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option maxRecDepth 4096
open Set Function Manifold Topology Metric
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261110.SourceActualIncomingAttachmentSmooth001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualCapSphereRegularity SourceActualCollarIdentification
open SourceActualCapAttachment SourceActualCapAttachmentSmooth
open SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001

local instance : Fact (Module.finrank ℝ E4=3+1) := ⟨by
  simp [E4,KnotHolonomy.Unknotting.SphereChart.E4]⟩

theorem incomingCollarInverse_first (b : ℝ) (hb : 0<b) (y : incomingAnnulus) :
    (((incomingCollarHomeomorph b hb).symm y).1).val=‖y.val‖⁻¹ • y.val := by
  change (dist y.val (0 : E4))⁻¹ • (y.val-0)=_
  simp only [dist_zero_right,sub_zero]

theorem incomingCollarInverse_time (b : ℝ) (hb : 0<b) (y : incomingAnnulus) :
    (((incomingCollarHomeomorph b hb).symm y).2).val=2*b*(1-‖y.val‖) := by
  change 2*b*(1-dist y.val 0)=_
  rw [dist_zero_right]

theorem incomingCollarInverse_smooth (b : ℝ) (hb : 0<b) :
    ContMDiff (𝓡 4) SphereTimeModel ∞ (incomingCollarHomeomorph b hb).symm := by
  have hv : ContMDiff (𝓡 4) 𝓘(ℝ,E4) ∞ (fun y : incomingAnnulus => y.val) :=
    contMDiff_subtype_val
  have hn : ∀ y : incomingAnnulus, y.val≠0 := by
    intro y hz
    have h := y.property.1
    change (1/2 : ℝ)<dist y.val 0 at h
    rw [hz,dist_self] at h
    norm_num at h
  have hfval : ContMDiff (𝓡 4) 𝓘(ℝ,E4) ∞
      (fun y : incomingAnnulus => (((incomingCollarHomeomorph b hb).symm y).1).val) :=
    (contMDiff_normalize_of_ne_zero hv hn).congr (incomingCollarInverse_first b hb)
  have hf : ContMDiff (𝓡 4) (𝓡 3) ∞
      (fun y : incomingAnnulus => ((incomingCollarHomeomorph b hb).symm y).1) :=
    hfval.codRestrict_sphere (fun y => (((incomingCollarHomeomorph b hb).symm y).1).property)
  have ht : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞
      (fun y : incomingAnnulus => ((incomingCollarHomeomorph b hb).symm y).2) := by
    apply (ContMDiff.subtypeVal_comp_iff (incomingTimeOpen b) _).mp
    exact (contMDiff_const.mul (contMDiff_const.sub (contMDiff_norm_of_ne_zero hv hn))).congr
      (incomingCollarInverse_time b hb)
  exact hf.prodMk ht

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem incomingAttachmentCapPoint_smooth :
    ContMDiff SphereTimeModel (𝓡 4) ∞ (incomingAttachmentCapPoint x d) := by
  apply (ContMDiff.subtypeVal_comp_iff incomingCapBall _).mp
  have hs : ContMDiff SphereTimeModel 𝓘(ℝ,E4) ∞
      (fun p : UnitS3 × capAttachmentTimeOpen x d =>
        (1-p.2.val/(2*capAttachmentWidth x d)) • p.1.val) :=
    (contMDiff_const.sub ((contMDiff_subtype_val.comp contMDiff_snd).div_const _)).smul
      (contMDiff_coe_sphere.comp contMDiff_fst)
  exact hs.congr (incomingCapPoint_value (capAttachmentWidth x d) (capAttachmentWidth_pos x d))

def incomingAttachmentCapImage : TopologicalSpace.Opens incomingCapBall :=
  ⟨range (incomingAttachmentCapPoint x d),(incomingAttachmentCapPoint_isOpenEmbedding x d).isOpen_range⟩

def incomingAttachmentCapImageToAnnulus (y : incomingAttachmentCapImage x d) : incomingAnnulus :=
  ⟨y.val.val,by
    obtain ⟨p,hp⟩ := y.property
    rw [←hp]
    exact (incomingCollarHomeomorph (capAttachmentWidth x d) (capAttachmentWidth_pos x d) p).property⟩

theorem incomingAttachmentCapImageToAnnulus_smooth :
    ContMDiff (𝓡 4) (𝓡 4) ∞ (incomingAttachmentCapImageToAnnulus x d) := by
  apply (ContMDiff.subtypeVal_comp_iff incomingAnnulus _).mp
  exact (contMDiff_subtype_val (U := incomingCapBall)).comp
    (contMDiff_subtype_val (U := incomingAttachmentCapImage x d))

def incomingAttachmentCapChart :
    OpenPartialHomeomorph (UnitS3 × capAttachmentTimeOpen x d) incomingCapBall := by
  letI : Nonempty (UnitS3 × capAttachmentTimeOpen x d) := ⟨capAttachmentAnchor x d⟩
  exact (incomingAttachmentCapPoint_isOpenEmbedding x d).toOpenPartialHomeomorph
    (incomingAttachmentCapPoint x d)

def incomingAttachmentCapInverse (y : incomingAttachmentCapImage x d) :
    UnitS3 × capAttachmentTimeOpen x d :=
  (incomingAttachmentCapChart x d).symm y.val

theorem incomingAttachmentCapInverse_readback (y : incomingAttachmentCapImage x d) :
    (incomingCollarHomeomorph (capAttachmentWidth x d) (capAttachmentWidth_pos x d)).symm
      (incomingAttachmentCapImageToAnnulus x d y)=incomingAttachmentCapInverse x d y := by
  rcases y with ⟨y,p,rfl⟩
  have h := (incomingAttachmentCapChart x d).left_inv (mem_univ p)
  change (incomingAttachmentCapChart x d).symm (incomingAttachmentCapPoint x d p)=p at h
  change (incomingCollarHomeomorph (capAttachmentWidth x d) (capAttachmentWidth_pos x d)).symm
    (incomingCollarHomeomorph (capAttachmentWidth x d) (capAttachmentWidth_pos x d) p)=
      (incomingAttachmentCapChart x d).symm (incomingAttachmentCapPoint x d p)
  rw [Homeomorph.symm_apply_apply,h]

theorem incomingAttachmentCapInverse_smooth :
    ContMDiff (𝓡 4) SphereTimeModel ∞ (incomingAttachmentCapInverse x d) :=
  ((incomingCollarInverse_smooth (capAttachmentWidth x d) (capAttachmentWidth_pos x d)).comp
    (incomingAttachmentCapImageToAnnulus_smooth x d)).congr
      (fun y => (incomingAttachmentCapInverse_readback x d y).symm)

theorem incomingAttachmentCapChart_inverse_smoothOn :
    ContMDiffOn (𝓡 4) SphereTimeModel ∞ (incomingAttachmentCapChart x d).symm
      (incomingAttachmentCapChart x d).target := by
  intro y hy
  have hy' : y ∈ incomingAttachmentCapImage x d := by
    change y ∈ range (incomingAttachmentCapPoint x d)
    simpa only [incomingAttachmentCapChart,IsOpenEmbedding.toOpenPartialHomeomorph_target] using hy
  exact ((contMDiffAt_subtype_iff (U := incomingAttachmentCapImage x d) (x := ⟨y,hy'⟩)).mp
    (incomingAttachmentCapInverse_smooth x d ⟨y,hy'⟩)).contMDiffWithinAt

variable (G : Completion.Geometry d.disk)

theorem incomingAttachmentOriginalPoint_smooth :
    letI := G.ambientCharts; letI := G.ambientManifold
    ContMDiff SphereTimeModel (𝓡 4) ∞ (incomingAttachmentOriginalPoint x d G) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  apply (ContMDiff.subtypeVal_comp_iff (capAttachmentOriginalPiece x d G) _).mp
  exact (contMDiff_subtype_val (U := actualEndOpen G false)).comp
    ((actualEndDiffeomorph G false).contMDiff.comp
      (contMDiff_id.prodMap (capAttachmentShift_smooth x d)))

def incomingAttachmentOriginalImage : TopologicalSpace.Opens (capAttachmentOriginalPiece x d G) :=
  ⟨range (incomingAttachmentOriginalPoint x d G),
    (incomingAttachmentOriginalPoint_isOpenEmbedding x d G).isOpen_range⟩

def incomingAttachmentOriginalImageToEnd (y : incomingAttachmentOriginalImage x d G) :
    actualEndOpen G false :=
  ⟨y.val.val,by
    obtain ⟨p,hp⟩ := y.property
    rw [← hp]
    exact (actualEndDiffeomorph G false (p.1,capAttachmentShift x d p.2)).property⟩

theorem incomingAttachmentOriginalImageToEnd_smooth :
    letI := G.ambientCharts; letI := G.ambientManifold
    ContMDiff (𝓡 4) (𝓡 4) ∞ (incomingAttachmentOriginalImageToEnd x d G) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  apply (ContMDiff.subtypeVal_comp_iff (actualEndOpen G false) _).mp
  exact (contMDiff_subtype_val (U := capAttachmentOriginalPiece x d G)).comp
    (contMDiff_subtype_val (U := incomingAttachmentOriginalImage x d G))

def incomingAttachmentOriginalChart :
    OpenPartialHomeomorph (UnitS3 × capAttachmentTimeOpen x d)
      (capAttachmentOriginalPiece x d G) := by
  letI : Nonempty (UnitS3 × capAttachmentTimeOpen x d) := ⟨capAttachmentAnchor x d⟩
  exact (incomingAttachmentOriginalPoint_isOpenEmbedding x d G).toOpenPartialHomeomorph
    (incomingAttachmentOriginalPoint x d G)

def incomingAttachmentOriginalInverse (y : incomingAttachmentOriginalImage x d G) :
    UnitS3 × capAttachmentTimeOpen x d :=
  (incomingAttachmentOriginalChart x d G).symm y.val

theorem incomingAttachmentOriginalInverse_readback (y : incomingAttachmentOriginalImage x d G) :
    letI := G.ambientCharts; letI := G.ambientManifold
    (actualEndDiffeomorph G false).symm (incomingAttachmentOriginalImageToEnd x d G y) =
      ((incomingAttachmentOriginalInverse x d G y).1,
        capAttachmentShift x d (incomingAttachmentOriginalInverse x d G y).2) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  rcases y with ⟨y,p,rfl⟩
  have h := (incomingAttachmentOriginalChart x d G).left_inv (mem_univ p)
  change (incomingAttachmentOriginalChart x d G).symm (incomingAttachmentOriginalPoint x d G p)=p at h
  change (actualEndDiffeomorph G false).symm
    (actualEndDiffeomorph G false (p.1,capAttachmentShift x d p.2)) =
    (((incomingAttachmentOriginalChart x d G).symm (incomingAttachmentOriginalPoint x d G p)).1,
      capAttachmentShift x d
        ((incomingAttachmentOriginalChart x d G).symm (incomingAttachmentOriginalPoint x d G p)).2)
  rw [Diffeomorph.symm_apply_apply,h]

theorem incomingAttachmentOriginalInverse_smooth :
    letI := G.ambientCharts; letI := G.ambientManifold
    ContMDiff (𝓡 4) SphereTimeModel ∞ (incomingAttachmentOriginalInverse x d G) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  have he := (actualEndDiffeomorph G false).symm.contMDiff.comp
    (incomingAttachmentOriginalImageToEnd_smooth x d G)
  have hf : ContMDiff (𝓡 4) (𝓡 3) ∞
      (fun y => (incomingAttachmentOriginalInverse x d G y).1) := by
    apply he.fst.congr
    intro y
    exact (congrArg Prod.fst (incomingAttachmentOriginalInverse_readback x d G y)).symm
  have ht : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞
      (fun y => (incomingAttachmentOriginalInverse x d G y).2) := by
    apply (ContMDiff.subtypeVal_comp_iff (capAttachmentTimeOpen x d) _).mp
    apply ((contMDiff_subtype_val.comp he.snd).sub contMDiff_const).congr
    intro y
    have h := congrArg (fun p : UnitS3 × Completion.PositiveTime => p.2.val)
      (incomingAttachmentOriginalInverse_readback x d G y)
    change (incomingAttachmentOriginalInverse x d G y).2.val =
      ((actualEndDiffeomorph G false).symm (incomingAttachmentOriginalImageToEnd x d G y)).2.val - 2
    rw [h]
    change (incomingAttachmentOriginalInverse x d G y).2.val =
      2+(incomingAttachmentOriginalInverse x d G y).2.val-2
    ring
  exact hf.prodMk ht

theorem incomingAttachmentOriginalChart_inverse_smoothOn :
    letI := G.ambientCharts; letI := G.ambientManifold
    ContMDiffOn (𝓡 4) SphereTimeModel ∞ (incomingAttachmentOriginalChart x d G).symm
      (incomingAttachmentOriginalChart x d G).target := by
  letI := G.ambientCharts; letI := G.ambientManifold
  intro y hy
  have hy' : y ∈ incomingAttachmentOriginalImage x d G := by
    change y ∈ range (incomingAttachmentOriginalPoint x d G)
    simpa only [incomingAttachmentOriginalChart,IsOpenEmbedding.toOpenPartialHomeomorph_target] using hy
  exact ((contMDiffAt_subtype_iff (U := incomingAttachmentOriginalImage x d G) (x := ⟨y,hy'⟩)).mp
    (incomingAttachmentOriginalInverse_smooth x d G ⟨y,hy'⟩)).contMDiffWithinAt

theorem actualIncomingOverlap_smoothOn :
    letI := G.ambientCharts; letI := G.ambientManifold
    ContMDiffOn (𝓡 4) (𝓡 4) ∞ (actualIncomingOverlap x d G) (actualIncomingOverlap x d G).source := by
  letI := G.ambientCharts; letI := G.ambientManifold
  exact (incomingAttachmentOriginalPoint_smooth x d G).comp_contMDiffOn
    ((incomingAttachmentCapChart_inverse_smoothOn x d).mono (fun _ h => h.1))

theorem actualIncomingOverlap_inverse_smoothOn :
    letI := G.ambientCharts; letI := G.ambientManifold
    ContMDiffOn (𝓡 4) (𝓡 4) ∞ (actualIncomingOverlap x d G).symm (actualIncomingOverlap x d G).target := by
  letI := G.ambientCharts; letI := G.ambientManifold
  exact (incomingAttachmentCapPoint_smooth x d).comp_contMDiffOn
    ((incomingAttachmentOriginalChart_inverse_smoothOn x d G).mono (fun _ h => h.1))

#print axioms incomingCollarInverse_smooth
#print axioms actualIncomingOverlap_smoothOn
#print axioms actualIncomingOverlap_inverse_smoothOn
end KnotHolonomy.ContractRevision20261110.SourceActualIncomingAttachmentSmooth001
