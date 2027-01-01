import P015SameWitness
import P015OutgoingRegularSmooth
import P015OutgoingRawTranslation

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option linter.unusedSectionVars false
open Set Function Filter Manifold
open scoped ContDiff Topology Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41OutgoingRegularMetric
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceActualSeifertCap SourceActualCollarIdentification SourceActualCapInteriorCollar
open SourceActualCapSphereCoordinates SourceCapBranchedCarrier SourceCapFilledChartedSpace
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open SourceActualTwoCapComplement SourceActualTwoCapShrunkCover SourceActualTwoCapDivisor001
open SourceActualTwoCapMetricPieces001 SourceActualCapOrdinaryMetric001
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open GG41Original

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

/-- The literal original clock is 2+s. -/
theorem originalAttachmentShift_smooth :
    ContMDiff (𝓘(ℝ,ℝ)) (𝓘(ℝ,ℝ)) ∞ (capAttachmentShift x d) := by
  apply (ContMDiff.subtypeVal_comp_iff Completion.positiveTimeOpen _).mp
  exact contMDiff_const.add contMDiff_subtype_val

theorem originalAttachmentCapPoint_smooth :
    ContMDiff ((𝓡 3).prod 𝓘(ℝ,ℝ)) (𝓡 4) ∞ (capAttachmentCapPoint x d) := by
  apply (ContMDiff.subtypeVal_comp_iff (capAttachmentBall x d) _).mp
  exact (capSphereTimeMap_contMDiff x d).comp
    (contMDiff_fst.prodMk (contMDiff_subtype_val.comp contMDiff_snd))

theorem originalAttachmentOriginalPoint_smooth (G : Completion.Geometry d.disk) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiff ((𝓡 3).prod 𝓘(ℝ,ℝ)) (𝓡 4) ∞ (capAttachmentOriginalPoint x d G) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  apply (ContMDiff.subtypeVal_comp_iff (capAttachmentOriginalPiece x d G) _).mp
  exact (actualOpenEnd_isImmersion G true).contMDiff.comp
    (contMDiff_fst.prodMk ((originalAttachmentShift_smooth x d).comp contMDiff_snd))

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H)
  (p : M → UnitS3 × capAttachmentTimeOpen x d)
  (hreg : ∀ z, (p z).1 ∉ range d.representative)

include hreg in
theorem originalAttachmentParameter_offAxis (z : M) :
    (capAttachmentCapPoint x d (p z)).val ∉ sourceCapDivisor x d := by
  intro h
  exact hreg z ((capInteriorCollar_divisor_iff x d (capAttachmentParameter x d (p z))).mp h)

def outgoingAcceptedOrdinaryPoint (z : M) : outgoingComplementOpen x d :=
  ⟨capAttachmentCapPoint x d (p z),originalAttachmentParameter_offAxis x d p hreg z⟩

theorem outgoingAcceptedOrdinaryPoint_smooth
    (hp : ContMDiff I ((𝓡 3).prod 𝓘(ℝ,ℝ)) ∞ p) :
    ContMDiff I (𝓡 4) ∞ (outgoingAcceptedOrdinaryPoint x d p hreg) := by
  apply (ContMDiff.subtypeVal_comp_iff (outgoingComplementOpen x d) _).mp
  exact (originalAttachmentCapPoint_smooth x d).comp hp

def outgoingAcceptedRetainedPoint (G : Completion.Geometry d.disk) (β : ℝ)
    (hβ : ∀ z, (p z).2.val < β) (z : M) : retainedOriginalComplementOpen x d G β := by
  have ho : capAttachmentOriginalPoint x d G (p z) ∈ originalComplementOpen x d G := by
    intro h
    exact originalAttachmentParameter_offAxis x d p hreg z
      ((actualCapAttachment_divisor_iff x d G (p z)).mpr h)
  exact ⟨⟨capAttachmentOriginalPoint x d G (p z),ho⟩,
    (outgoing_parameter_mem_retained_iff x d G β (p z)).mpr (hβ z)⟩

theorem outgoingAcceptedRetainedPoint_smooth (G : Completion.Geometry d.disk) (β : ℝ)
    (hβ : ∀ z, (p z).2.val < β)
    (hp : ContMDiff I ((𝓡 3).prod 𝓘(ℝ,ℝ)) ∞ p) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiff I (𝓡 4) ∞ (outgoingAcceptedRetainedPoint x d p hreg G β hβ) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  apply (ContMDiff.subtypeVal_comp_iff (retainedOriginalComplementOpen x d G β) _).mp
  apply (ContMDiff.subtypeVal_comp_iff (originalComplementOpen x d G) _).mp
  exact (originalAttachmentOriginalPoint_smooth x d G).comp hp

/-- Equality in the same original quotient, before differentiating either side. -/
theorem outgoingAcceptedParameter_identification (G : Completion.Geometry d.disk) (β : ℝ)
    (hβ : ∀ z, (p z).2.val < β) :
    outgoingComplementInclusion x d G ∘ outgoingAcceptedOrdinaryPoint x d p hreg =
      retainedOriginalComplementInclusion x d G β ∘
        outgoingAcceptedRetainedPoint x d p hreg G β hβ := by
  funext z
  apply Subtype.ext
  exact actualTwoCapAttachment_outgoing_identification x d G (p z)

#print axioms outgoingAcceptedRetainedPoint_smooth
#print axioms outgoingAcceptedParameter_identification

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41OutgoingRegularMetric
