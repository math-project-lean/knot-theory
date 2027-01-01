import KnotHolonomy.ContractRevision20261110.SourceActualIncomingAttachmentSmooth001
import KnotHolonomy.ContractRevision20261110.SourceActualTwoCapComplement
import KnotHolonomy.ContractRevision20261110.SourceOpenInclusionSmooth001
import Mathlib.MeasureTheory.Measure.Comap

/-!
The original physical measure in the SAME incoming radial-ball collar.
The ordinary map is literally the existing actualIncomingOverlap on its
genuine source, restricted by the fixed planar divisor. It depends only
on the original completion G, never on a gauge anchor, hR or a new cap.
Its smooth local inverse is a composition of the already proved actual
overlap inverse and literal open inclusions. The comparison measure is
the comap of S.measure by this actual open embedding, then the inclusion
into the SAME incoming ball. Metric-volume equality is a later caller.
DRAFT_UNCOMPILED: source and exact-owner audit pending.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
open Set Function Filter Topology Manifold Bundle MeasureTheory Metric
open scoped Topology Manifold ContDiff ENNReal

namespace KnotHolonomy.ContractRevision20261110.SourceActualIncomingOriginalMeasure001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open SourceActualIncomingAttachment001 SourceActualIncomingAttachmentSmooth001
open SourceActualTwoCapComplement SourceOpenInclusionSmooth001

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def incomingOriginalMeasureCollarOpen : TopologicalSpace.Opens incomingCapBall :=
  incomingAttachmentCapImage x d ⊓ incomingComplementOpen

theorem incomingOriginalMeasureCollarOpen_iff (p : incomingCapBall) :
    p ∈ incomingOriginalMeasureCollarOpen x d ↔
      (1 / 2 : ℝ) < ‖p.val‖ ∧ p ∉ incomingCapDivisor := by
  constructor
  · intro hp
    have h := (incomingAttachmentCapImageToAnnulus x d ⟨p,hp.1⟩).property.1
    change (1 / 2 : ℝ) < dist p.val 0 at h
    exact ⟨by simpa only [dist_zero_right] using h, hp.2⟩
  · intro hp
    let y : incomingAnnulus := ⟨p.val,by
      change (1/2 : ℝ) < dist p.val 0 ∧ dist p.val 0 < 1
      exact ⟨by simpa only [dist_zero_right] using hp.1,p.property⟩⟩
    let q := (incomingCollarHomeomorph (capAttachmentWidth x d)
      (capAttachmentWidth_pos x d)).symm y
    refine ⟨⟨q,?_⟩,hp.2⟩
    apply Subtype.ext
    change (incomingCollarHomeomorph (capAttachmentWidth x d)
      (capAttachmentWidth_pos x d) q).val = p.val
    exact congrArg (fun z : incomingAnnulus => z.val) ((incomingCollarHomeomorph (capAttachmentWidth x d)
      (capAttachmentWidth_pos x d)).apply_symm_apply y)

variable (G : Completion.Geometry d.disk)

theorem incomingOriginalMeasureCollar_source (q : incomingOriginalMeasureCollarOpen x d) :
    q.val ∈ (actualIncomingOverlap x d G).source := by
  rw [actualIncomingOverlap_source]
  exact q.property.1

def incomingOriginalMeasurePoint (q : incomingOriginalMeasureCollarOpen x d) :
    ASDGeometry.Complement G :=
  ⟨(actualIncomingOverlap x d G q.val).val,by
    obtain ⟨p,hp⟩ := (show q.val ∈ range (incomingAttachmentCapPoint x d) from q.property.1)
    intro h
    have hs : (incomingAttachmentOriginalPoint x d G p).val ∈
        range (Completion.surfaceMap d.disk) := by
      simpa only [←hp,actualIncomingOverlap_on] using h
    apply q.property.2
    rw [←hp]
    exact (actualIncomingAttachment_divisor_iff x d G p).mpr hs⟩

theorem incomingOriginalMeasurePoint_readback (q : incomingOriginalMeasureCollarOpen x d) :
    (incomingOriginalMeasurePoint x d G q).val = (actualIncomingOverlap x d G q.val).val := rfl

def incomingOriginalOverlapDiffeomorph :
    letI := G.ambientCharts; letI := G.ambientManifold
    PartialDiffeomorph (𝓡 4) (𝓡 4) incomingCapBall (capAttachmentOriginalPiece x d G) ∞ := by
  letI := G.ambientCharts; letI := G.ambientManifold
  exact
    { (actualIncomingOverlap x d G).toPartialEquiv with
      open_source := (actualIncomingOverlap x d G).open_source
      open_target := (actualIncomingOverlap x d G).open_target
      contMDiffOn_toFun := actualIncomingOverlap_smoothOn x d G
      contMDiffOn_invFun := actualIncomingOverlap_inverse_smoothOn x d G }

/-- The anchor changes only values outside the inverse's actual domain.
The whole incoming physical collar is in this local diffeomorphism's source. -/
def incomingOriginalMeasureLocalDiffeomorph (a : incomingOriginalMeasureCollarOpen x d) :
    letI := G.ambientCharts; letI := G.ambientManifold
    PartialDiffeomorph (𝓡 4) (𝓡 4) (incomingOriginalMeasureCollarOpen x d)
      (ASDGeometry.Complement G) ∞ := by
  letI := G.ambientCharts; letI := G.ambientManifold
  let f := openInclusionPartialDiffeomorph (𝓡 4) (incomingOriginalMeasureCollarOpen x d) a
  let e := incomingOriginalOverlapDiffeomorph x d G
  let j := openInclusionPartialDiffeomorph (𝓡 4) (capAttachmentOriginalPiece x d G)
    (actualIncomingOverlap x d G a.val)
  let k := openInclusionPartialDiffeomorph (𝓡 4) G.complementOpen
    (incomingOriginalMeasurePoint x d G a)
  exact ((f.trans e).trans j).trans k.symm

theorem incomingOriginalMeasureLocalDiffeomorph_apply
    (a q : incomingOriginalMeasureCollarOpen x d) :
    letI := G.ambientCharts; letI := G.ambientManifold
    incomingOriginalMeasureLocalDiffeomorph x d G a q = incomingOriginalMeasurePoint x d G q := by
  letI := G.ambientCharts; letI := G.ambientManifold
  change (openInclusionPartialDiffeomorph (𝓡 4) G.complementOpen
    (incomingOriginalMeasurePoint x d G a)).symm
      (incomingOriginalMeasurePoint x d G q).val = _
  exact openInclusionPartialDiffeomorph_inverse (𝓡 4) G.complementOpen
    (incomingOriginalMeasurePoint x d G a) (incomingOriginalMeasurePoint x d G q)

theorem incomingOriginalMeasureLocalDiffeomorph_mem_source
    (a q : incomingOriginalMeasureCollarOpen x d) :
    letI := G.ambientCharts; letI := G.ambientManifold
    q ∈ (incomingOriginalMeasureLocalDiffeomorph x d G a).source := by
  letI := G.ambientCharts; letI := G.ambientManifold
  change ((q ∈ (univ : Set (incomingOriginalMeasureCollarOpen x d)) ∧
    q.val ∈ (actualIncomingOverlap x d G).source) ∧
    actualIncomingOverlap x d G q.val ∈ (univ : Set (capAttachmentOriginalPiece x d G))) ∧
    (incomingOriginalMeasurePoint x d G q).val ∈
      (openInclusionPartialDiffeomorph (𝓡 4) G.complementOpen
        (incomingOriginalMeasurePoint x d G a)).target
  rw [openInclusionPartialDiffeomorph_target]
  exact ⟨⟨⟨mem_univ _,incomingOriginalMeasureCollar_source x d G q⟩,mem_univ _⟩,
    (incomingOriginalMeasurePoint x d G q).property⟩

theorem incomingOriginalMeasurePoint_smooth :
    letI := G.ambientCharts; letI := G.ambientManifold
    ContMDiff (𝓡 4) (𝓡 4) ∞ (incomingOriginalMeasurePoint x d G) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  intro q
  let e := incomingOriginalMeasureLocalDiffeomorph x d G q
  have he : (e : incomingOriginalMeasureCollarOpen x d → ASDGeometry.Complement G) =
      incomingOriginalMeasurePoint x d G :=
    funext (incomingOriginalMeasureLocalDiffeomorph_apply x d G q)
  rw [←he]
  exact (e.contMDiffOn_toFun q (incomingOriginalMeasureLocalDiffeomorph_mem_source x d G q q)).contMDiffAt
    (e.open_source.mem_nhds (incomingOriginalMeasureLocalDiffeomorph_mem_source x d G q q))

theorem incomingOriginalMeasurePoint_mfderiv_bijective
    (q : incomingOriginalMeasureCollarOpen x d) :
    letI := G.ambientCharts; letI := G.ambientManifold
    Bijective (mfderiv (𝓡 4) (𝓡 4) (incomingOriginalMeasurePoint x d G) q) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  let e := incomingOriginalMeasureLocalDiffeomorph x d G q
  have he : (e : incomingOriginalMeasureCollarOpen x d → ASDGeometry.Complement G) =
      incomingOriginalMeasurePoint x d G :=
    funext (incomingOriginalMeasureLocalDiffeomorph_apply x d G q)
  let L := (e.isLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞
    (incomingOriginalMeasureLocalDiffeomorph_mem_source x d G q q)).mfderivToContinuousLinearEquiv
      (by simp)
  rw [← he]
  exact L.bijective

theorem incomingOriginalMeasurePoint_isOpenEmbedding :
    IsOpenEmbedding (incomingOriginalMeasurePoint x d G) := by
  let e := actualIncomingOverlap x d G
  let i : incomingOriginalMeasureCollarOpen x d → e.source :=
    fun q => ⟨q.val,incomingOriginalMeasureCollar_source x d G q⟩
  have hi : IsOpenEmbedding i := by
    apply IsOpenEmbedding.of_comp i e.open_source.isOpenEmbedding_subtypeVal
    exact (incomingOriginalMeasureCollarOpen x d).isOpen.isOpenEmbedding_subtypeVal
  apply IsOpenEmbedding.of_comp (incomingOriginalMeasurePoint x d G)
    G.complementOpen.isOpen.isOpenEmbedding_subtypeVal
  exact (capAttachmentOriginalPiece x d G).isOpen.isOpenEmbedding_subtypeVal.comp
    (e.open_target.isOpenEmbedding_subtypeVal.comp (e.toHomeomorphSourceTarget.isOpenEmbedding.comp hi))

variable {nu : ℕ} {omega : ℝ} (S : ASDSetup.Raw d.disk nu omega)
local instance : MeasurableSpace incomingCapBall := borel _
local instance : BorelSpace incomingCapBall := ⟨rfl⟩
local instance : MeasurableSpace (incomingOriginalMeasureCollarOpen x d) := borel _
local instance : BorelSpace (incomingOriginalMeasureCollarOpen x d) := ⟨rfl⟩
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

def incomingOriginalCollarMeasure : Measure (incomingOriginalMeasureCollarOpen x d) :=
  Measure.comap (incomingOriginalMeasurePoint x d S.completion) S.measure

theorem incomingOriginalCollarMeasure_physical_image
    (A : Set (incomingOriginalMeasureCollarOpen x d)) :
    incomingOriginalCollarMeasure x d S A =
      S.measure (incomingOriginalMeasurePoint x d S.completion '' A) :=
  (incomingOriginalMeasurePoint_isOpenEmbedding x d S.completion).measurableEmbedding.comap_apply
    S.measure A

def incomingOriginalCollarBallMeasure : Measure incomingCapBall :=
  Measure.map (Subtype.val : incomingOriginalMeasureCollarOpen x d → incomingCapBall)
    (incomingOriginalCollarMeasure x d S)

theorem incomingOriginalCollarBallMeasure_image
    (A : Set (incomingOriginalMeasureCollarOpen x d)) :
    incomingOriginalCollarBallMeasure x d S (Subtype.val '' A) =
      S.measure (incomingOriginalMeasurePoint x d S.completion '' A) := by
  have hEmb : MeasurableEmbedding
      (Subtype.val : incomingOriginalMeasureCollarOpen x d → incomingCapBall) := by
    have hi : IsOpenEmbedding
        (Subtype.val : incomingOriginalMeasureCollarOpen x d → incomingCapBall) :=
      (incomingOriginalMeasureCollarOpen x d).isOpen.isOpenEmbedding_subtypeVal
    exact hi.measurableEmbedding
  rw [incomingOriginalCollarBallMeasure, hEmb.map_apply]
  rw [Set.preimage_image_eq _ Subtype.val_injective]
  exact incomingOriginalCollarMeasure_physical_image x d S A

#print axioms incomingOriginalMeasurePoint_smooth
#print axioms incomingOriginalMeasurePoint_mfderiv_bijective
#print axioms incomingOriginalMeasurePoint_isOpenEmbedding
#print axioms incomingOriginalCollarMeasure_physical_image
#print axioms incomingOriginalCollarBallMeasure_image
end KnotHolonomy.ContractRevision20261110.SourceActualIncomingOriginalMeasure001
