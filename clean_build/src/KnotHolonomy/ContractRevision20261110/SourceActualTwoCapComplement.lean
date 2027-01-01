import KnotHolonomy.ContractRevision20261110.SourceActualTwoCapDivisor001
import KnotHolonomy.ContractRevision20261110.SourceActualTwoCapSmooth001

/-!
The actual open complement of the SAME compact two-cap quotient and its
SAME closed divisor. The three maps below are literal restrictions of the
existing quotient inclusions. On the original piece the physical point map
lands in the original ASDGeometry.Complement, with the original time cut.

Only carrier, open-cover and smooth inclusion data are supplied here. No
orbifold bundle, glued metric/connection, closed operator or index is assumed
or claimed, and the divisor complement is not asserted to be compact.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option maxRecDepth 4096
open Set Function Manifold Topology
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261110.SourceActualTwoCapComplement
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceOpenCollarGluing SourceSmoothCollarInclusions
open SourceActualSeifertCap SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open SourceActualTwoCapGluing001 SourceActualTwoCapCompact001 SourceActualTwoCapSmooth001
open SourceActualTwoCapDivisor001

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

def actualTwoCapComplementOpen : TopologicalSpace.Opens (ActualTwoCapAttachment x d G) :=
  ⟨(actualTwoCapDivisor x d G)ᶜ, (actualTwoCapDivisor_isClosed x d G).isOpen_compl⟩

/-- A named definition keeps the original G visible to instance inference.
Its points are exactly q in the existing quotient with q outside its divisor. -/
def ActualTwoCapComplement : Type := actualTwoCapComplementOpen x d G

instance complementTopology : TopologicalSpace (ActualTwoCapComplement x d G) :=
  inferInstanceAs (TopologicalSpace (actualTwoCapComplementOpen x d G))

instance complementCharts : ChartedSpace (Model 4) (ActualTwoCapComplement x d G) := by
  letI := G.ambientCharts
  exact inferInstanceAs (ChartedSpace (Model 4) (actualTwoCapComplementOpen x d G))

instance complementManifold : IsManifold (𝓡 4) ∞ (ActualTwoCapComplement x d G) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := actualTwoCapAttachment_isManifold x d G
  exact inferInstanceAs (IsManifold (𝓡 4) ∞ (actualTwoCapComplementOpen x d G))

instance complementT2 : T2Space (ActualTwoCapComplement x d G) := by
  letI := actualTwoCapAttachment_t2Space x d G
  exact inferInstanceAs (T2Space (actualTwoCapComplementOpen x d G))

instance complementSecondCountable : SecondCountableTopology (ActualTwoCapComplement x d G) := by
  letI := actualTwoCapAttachment_secondCountable x d G
  exact inferInstanceAs (SecondCountableTopology (actualTwoCapComplementOpen x d G))

theorem complement_val_isOpenEmbedding :
    IsOpenEmbedding (Subtype.val : ActualTwoCapComplement x d G → ActualTwoCapAttachment x d G) :=
  (actualTwoCapComplementOpen x d G).isOpen.isOpenEmbedding_subtypeVal

def originalComplementOpen : TopologicalSpace.Opens (capAttachmentOriginalPiece x d G) :=
  ⟨(twoCapOriginalDivisor x d G)ᶜ, (twoCapOriginalDivisor_isClosed x d G).isOpen_compl⟩

def outgoingComplementOpen : TopologicalSpace.Opens (capAttachmentBall x d) :=
  ⟨{q | q.val ∉ sourceCapDivisor x d},
    ((sourceCapDivisor_closed x d).preimage continuous_subtype_val).isOpen_compl⟩

def incomingComplementOpen : TopologicalSpace.Opens incomingCapBall :=
  ⟨incomingCapDivisorᶜ, by
    have hc : IsClosed incomingCapDivisor := by
      have h2 : Continuous (fun q : incomingCapBall => q.val 2) :=
        (EuclideanSpace.proj 2).continuous.comp continuous_subtype_val
      have h3 : Continuous (fun q : incomingCapBall => q.val 3) :=
        (EuclideanSpace.proj 3).continuous.comp continuous_subtype_val
      exact (isClosed_eq h2 continuous_const).inter (isClosed_eq h3 continuous_const)
    exact hc.isOpen_compl⟩

theorem complement_preimage_original :
    rightInclusion (actualTwoCapOverlap x d G) ⁻¹'
      (actualTwoCapComplementOpen x d G : Set (ActualTwoCapAttachment x d G)) =
        (originalComplementOpen x d G : Set (capAttachmentOriginalPiece x d G)) := by
  ext q
  exact not_congr (actualTwoCapDivisor_right x d G q)

theorem complement_preimage_outgoing :
    (leftInclusion (actualTwoCapOverlap x d G) ∘ Sum.inl) ⁻¹'
      (actualTwoCapComplementOpen x d G : Set (ActualTwoCapAttachment x d G)) =
        (outgoingComplementOpen x d : Set (capAttachmentBall x d)) := by
  ext q
  exact not_congr (actualTwoCapDivisor_outgoing_readback x d G q)

theorem complement_preimage_incoming :
    (leftInclusion (actualTwoCapOverlap x d G) ∘ Sum.inr) ⁻¹'
      (actualTwoCapComplementOpen x d G : Set (ActualTwoCapAttachment x d G)) =
        (incomingComplementOpen : Set incomingCapBall) := by
  ext q
  exact not_congr (actualTwoCapDivisor_incoming_readback x d G q)

def originalComplementInclusion (q : originalComplementOpen x d G) :
    ActualTwoCapComplement x d G :=
  ⟨rightInclusion (actualTwoCapOverlap x d G) q.val,
    fun h => q.property ((actualTwoCapDivisor_right x d G q.val).mp h)⟩

def outgoingComplementInclusion (q : outgoingComplementOpen x d) :
    ActualTwoCapComplement x d G :=
  ⟨leftInclusion (actualTwoCapOverlap x d G) (.inl q.val),
    fun h => q.property ((actualTwoCapDivisor_outgoing_readback x d G q.val).mp h)⟩

def incomingComplementInclusion (q : incomingComplementOpen) :
    ActualTwoCapComplement x d G :=
  ⟨leftInclusion (actualTwoCapOverlap x d G) (.inr q.val),
    fun h => q.property ((actualTwoCapDivisor_incoming_readback x d G q.val).mp h)⟩

theorem originalComplementInclusion_readback (q : originalComplementOpen x d G) :
    (originalComplementInclusion x d G q).val =
      rightInclusion (actualTwoCapOverlap x d G) q.val := rfl

theorem outgoingComplementInclusion_readback (q : outgoingComplementOpen x d) :
    (outgoingComplementInclusion x d G q).val =
      leftInclusion (actualTwoCapOverlap x d G) (.inl q.val) := rfl

theorem incomingComplementInclusion_readback (q : incomingComplementOpen) :
    (incomingComplementInclusion x d G q).val =
      leftInclusion (actualTwoCapOverlap x d G) (.inr q.val) := rfl

theorem originalComplementInclusion_isOpenEmbedding :
    IsOpenEmbedding (originalComplementInclusion x d G) := by
  apply IsOpenEmbedding.of_comp (originalComplementInclusion x d G)
    (complement_val_isOpenEmbedding x d G)
  exact (rightInclusion_isOpenEmbedding (actualTwoCapOverlap x d G)).comp
    (originalComplementOpen x d G).isOpen.isOpenEmbedding_subtypeVal

theorem outgoingComplementInclusion_isOpenEmbedding :
    IsOpenEmbedding (outgoingComplementInclusion x d G) := by
  apply IsOpenEmbedding.of_comp (outgoingComplementInclusion x d G)
    (complement_val_isOpenEmbedding x d G)
  exact ((leftInclusion_isOpenEmbedding (actualTwoCapOverlap x d G)).comp
    IsOpenEmbedding.inl).comp (outgoingComplementOpen x d).isOpen.isOpenEmbedding_subtypeVal

theorem incomingComplementInclusion_isOpenEmbedding :
    IsOpenEmbedding (incomingComplementInclusion x d G) := by
  apply IsOpenEmbedding.of_comp (incomingComplementInclusion x d G)
    (complement_val_isOpenEmbedding x d G)
  exact ((leftInclusion_isOpenEmbedding (actualTwoCapOverlap x d G)).comp
    IsOpenEmbedding.inr).comp incomingComplementOpen.isOpen.isOpenEmbedding_subtypeVal

/-- The original restricted chart maps to the SAME original physical
complement, with no change to its point, metric, bundle or reference. -/
def originalComplementToOriginal (q : originalComplementOpen x d G) : ASDGeometry.Complement G :=
  ⟨q.val.val,q.property⟩

theorem originalComplementToOriginal_readback (q : originalComplementOpen x d G) :
    (originalComplementToOriginal x d G q).val = q.val.val := rfl

theorem originalComplementToOriginal_isOpenEmbedding :
    IsOpenEmbedding (originalComplementToOriginal x d G) := by
  apply IsOpenEmbedding.of_comp (originalComplementToOriginal x d G)
    G.complementOpen.isOpen.isOpenEmbedding_subtypeVal
  exact (capAttachmentOriginalPiece x d G).isOpen.isOpenEmbedding_subtypeVal.comp
    (originalComplementOpen x d G).isOpen.isOpenEmbedding_subtypeVal

theorem originalComplementToOriginal_range :
    range (originalComplementToOriginal x d G) =
      {q : ASDGeometry.Complement G | q.val ∈ capAttachmentOriginalPiece x d G} := by
  ext q
  constructor
  · rintro ⟨p,rfl⟩
    exact p.val.property
  · intro hq
    refine ⟨⟨⟨q.val,hq⟩,q.property⟩,?_⟩
    exact Subtype.ext rfl

theorem originalComplementInclusion_smooth :
    letI := G.ambientCharts; letI := G.ambientManifold
    ContMDiff (𝓡 4) (𝓡 4) ∞ (originalComplementInclusion x d G) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := actualTwoCapAttachment_isManifold x d G
  apply (ContMDiff.subtypeVal_comp_iff (actualTwoCapComplementOpen x d G) _).mp
  exact (rightInclusion_smooth (𝓡 4) (actualTwoCapOverlap x d G)).comp
    (contMDiff_subtype_val (U := originalComplementOpen x d G))

theorem outgoingComplementInclusion_smooth :
    letI := G.ambientCharts; letI := G.ambientManifold
    ContMDiff (𝓡 4) (𝓡 4) ∞ (outgoingComplementInclusion x d G) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := actualTwoCapAttachment_isManifold x d G
  apply (ContMDiff.subtypeVal_comp_iff (actualTwoCapComplementOpen x d G) _).mp
  have hi : ContMDiff (𝓡 4) (𝓡 4) ∞
      (Sum.inl : capAttachmentBall x d → actualTwoCapPieces x d) := ContMDiff.inl
  exact ((leftInclusion_smooth (𝓡 4) (actualTwoCapOverlap x d G)).comp hi).comp
    (contMDiff_subtype_val (U := outgoingComplementOpen x d))

theorem incomingComplementInclusion_smooth :
    letI := G.ambientCharts; letI := G.ambientManifold
    ContMDiff (𝓡 4) (𝓡 4) ∞ (incomingComplementInclusion x d G) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := actualTwoCapAttachment_isManifold x d G
  apply (ContMDiff.subtypeVal_comp_iff (actualTwoCapComplementOpen x d G) _).mp
  have hi : ContMDiff (𝓡 4) (𝓡 4) ∞
      (Sum.inr : incomingCapBall → actualTwoCapPieces x d) := ContMDiff.inr
  exact ((leftInclusion_smooth (𝓡 4) (actualTwoCapOverlap x d G)).comp hi).comp
    (contMDiff_subtype_val (U := incomingComplementOpen))

theorem originalComplementToOriginal_smooth :
    letI := G.ambientCharts; letI := G.ambientManifold
    ContMDiff (𝓡 4) (𝓡 4) ∞ (originalComplementToOriginal x d G) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  apply (ContMDiff.subtypeVal_comp_iff G.complementOpen _).mp
  exact (contMDiff_subtype_val (U := capAttachmentOriginalPiece x d G)).comp
    (contMDiff_subtype_val (U := originalComplementOpen x d G))

theorem outgoing_original_eq_iff (p : outgoingComplementOpen x d)
    (q : originalComplementOpen x d G) :
    outgoingComplementInclusion x d G p = originalComplementInclusion x d G q ↔
      Sum.inl p.val ∈ (actualTwoCapOverlap x d G).source ∧
        actualTwoCapOverlap x d G (Sum.inl p.val) = q.val := by
  constructor
  · intro h
    exact (left_right_eq_iff (actualTwoCapOverlap x d G) _ _).mp (congrArg Subtype.val h)
  · intro h
    exact Subtype.ext ((left_right_eq_iff (actualTwoCapOverlap x d G) _ _).mpr h)

theorem incoming_original_eq_iff (p : incomingComplementOpen)
    (q : originalComplementOpen x d G) :
    incomingComplementInclusion x d G p = originalComplementInclusion x d G q ↔
      Sum.inr p.val ∈ (actualTwoCapOverlap x d G).source ∧
        actualTwoCapOverlap x d G (Sum.inr p.val) = q.val := by
  constructor
  · intro h
    exact (left_right_eq_iff (actualTwoCapOverlap x d G) _ _).mp (congrArg Subtype.val h)
  · intro h
    exact Subtype.ext ((left_right_eq_iff (actualTwoCapOverlap x d G) _ _).mpr h)

/-- Every actual off-divisor point comes from one of the three original
off-divisor pieces. No punctured replacement of the ambient quotient is made. -/
theorem complement_three_piece_cover :
    range (outgoingComplementInclusion x d G) ∪
      range (incomingComplementInclusion x d G) ∪
        range (originalComplementInclusion x d G) = univ := by
  apply Set.eq_univ_iff_forall.mpr
  intro q
  obtain ⟨w,hw⟩ := collarQuotient_surjective (actualTwoCapOverlap x d G) q.val
  rcases w with ((p | p) | p)
  · have hp : p.val ∉ sourceCapDivisor x d := by
      intro h
      apply q.property
      rw [←hw]
      exact (actualTwoCapDivisor_outgoing_readback x d G p).mpr h
    exact Or.inl (Or.inl ⟨⟨p,hp⟩,Subtype.ext hw⟩)
  · have hp : p ∉ incomingCapDivisor := by
      intro h
      apply q.property
      rw [←hw]
      exact (actualTwoCapDivisor_incoming_readback x d G p).mpr h
    exact Or.inl (Or.inr ⟨⟨p,hp⟩,Subtype.ext hw⟩)
  · have hp : p ∉ twoCapOriginalDivisor x d G := by
      intro h
      apply q.property
      rw [←hw]
      exact (actualTwoCapDivisor_right x d G p).mpr h
    exact Or.inr ⟨⟨p,hp⟩,Subtype.ext hw⟩

#print axioms complementManifold
#print axioms originalComplementInclusion_smooth
#print axioms originalComplementToOriginal_range
#print axioms complement_three_piece_cover
end KnotHolonomy.ContractRevision20261110.SourceActualTwoCapComplement
