import KnotHolonomy.ContractRevision20261111.SourceActualOutgoingSeamPhysicalImage003

/-!
Actual outgoing measure compatibility, proved on the exact same two-cap X.
The cap measure is the approved normalized cover volume.  The original
measure is the literal zero extension/pullback of the same S.measure.
The matching width is chosen from the already fixed V before each gamma.
No extra compatibility assumption is inserted in the original SOURCE Input.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 2048
open Set Function Filter Topology MeasureTheory Manifold
open scoped Topology ENNReal Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261111.SourceActualOutgoingMeasureSeam004
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceOpenCollarGluing
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SourceFiniteCoverQuotientMeasure SourceCornerChartMeasure SourceCapMatchedCollarMetric
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualTwoCapGluing001 SourceActualTwoCapShrunkCover
open SourceActualTwoCapMatchedCover SourceActualTwoCapMeasurePartition
open SourceActualCapGlobalOriginalMeasure
open SourceActualTwoCapMeasureTransport001 SourceActualTwoCapPhysicalMeasureReadback003
open SourceActualOutgoingSeamPhysicalImage003

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
  (G : Completion.Geometry d.disk)

theorem outgoingSeamBallSet_measurable (gamma : ℝ)
    (A : Set (ActualTwoCapAttachment x d G)) (hA : MeasurableSet A) :
    MeasurableSet (outgoingSeamBallSet x d G gamma A) := by
  apply (outgoingAttachmentClosedPoint_isOpenEmbedding x d).measurableEmbedding.measurableSet_image.mpr
  exact ((leftInclusion_isOpenEmbedding (actualTwoCapOverlap x d G)).comp
    IsOpenEmbedding.inl).continuous.measurable
      (hA.inter (retainedOriginalInclusion_isOpenEmbedding x d G gamma).isOpen_range.measurableSet)

theorem outgoingSeamBallSet_subset_sameV (gamma : ℝ)
    (V : TopologicalSpace.Opens ClosedBall4)
    (hmatch : ∀ (p : capAttachmentBall x d) (q : retainedOriginalOpen x d G gamma),
      leftInclusion (actualTwoCapOverlap x d G) (.inl p) =
        retainedOriginalInclusion x d G gamma q →
      p.val ∈ (Subtype.val : ClosedBall4 → E4) '' (V : Set ClosedBall4))
    (A : Set (ActualTwoCapAttachment x d G)) :
    outgoingSeamBallSet x d G gamma A ⊆ V := by
  rintro y ⟨p, ⟨_, q, hq⟩, rfl⟩
  obtain ⟨v, hv, hval⟩ := hmatch p q hq.symm
  have he : v = outgoingAttachmentClosedPoint x d p := Subtype.ext hval
  exact he ▸ hv

universe u
variable (n : ℕ) (hn : 0 < n) {omega : ℝ} (S : ASDSetup.Raw.{u} d.disk n omega)
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

theorem actualOutgoingNormalizedMeasure_restrict_samePhysical
    (hS : S.GeometryConditions) (k : Circle) :
    letI := capFilledChartedSpace x d n hn
    ∀ (g : ∀ z : CapFilledCarrier x d n, TangentSpace (𝓡∂ 4) z →L[ℝ]
          TangentSpace (𝓡∂ 4) z →L[ℝ] ℝ)
      (sigma : Measure (CapFilledCarrier x d n))
      (hsigma : ∀ p, sigma.restrict (chartAt (EuclideanHalfSpace 4) p).source =
        cornerChartMeasure (𝓡∂ 4) volume (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g p)
      (W : TopologicalSpace.Opens (CapFilledCarrier x d n))
      (V : TopologicalSpace.Opens ClosedBall4)
      (hWU : (W : Set (CapFilledCarrier x d n)) ⊆ capMatchedCollarOpen x d n hn)
      (hVW : capBranchedProjection x d n ⁻¹' (V : Set ClosedBall4) ⊆ W)
      (hg : ∀ z ∈ W, g z = capMatchedCollarTensor x d n hn S k z)
      (gamma : ℝ)
      (hmatch : ∀ (p : capAttachmentBall x d)
          (q : retainedOriginalOpen x d S.completion gamma),
        leftInclusion (actualTwoCapOverlap x d S.completion) (.inl p) =
          retainedOriginalInclusion x d S.completion gamma q →
        p.val ∈ (Subtype.val : ClosedBall4 → E4) '' (V : Set ClosedBall4)),
      (actualOutgoingMeasureOnX x d S.completion
        (normalizedCoverMeasure n (capBranchedProjection x d n) sigma)).restrict
          (range (retainedOriginalInclusion x d S.completion gamma)) =
        (actualRetainedOriginalMeasureOnX x d S gamma).restrict
          (actualMeasureOutgoing x d S.completion) := by
  letI := capFilledChartedSpace x d n hn
  intro g sigma hsigma W V hWU hVW hg gamma hmatch
  apply Measure.ext
  intro A hA
  rw [Measure.restrict_apply hA, Measure.restrict_apply hA,
    actualOutgoingMeasureOnX_apply,
    actualRetainedOriginalMeasureOnX_outgoing_image x d S gamma A hA]
  change normalizedCoverMeasure n (capBranchedProjection x d n) sigma
      (outgoingSeamBallSet x d S.completion gamma A) = _
  have hphysical := actualCap_normalized_originalS_fullMatching_borel x d n hn S hS k
    g sigma hsigma W V hWU hVW hg (outgoingSeamBallSet x d S.completion gamma A)
      (outgoingSeamBallSet_measurable x d S.completion gamma A hA)
      (outgoingSeamBallSet_subset_sameV x d S.completion gamma V hmatch A)
  exact hphysical.trans (congrArg S.measure (outgoingSeam_physical_image x d n hn S k gamma A))

theorem exists_actualOutgoing_measure_sameV_refinement
    (hS : S.GeometryConditions) (k : Circle) :
    letI := capFilledChartedSpace x d n hn
    ∀ (g : ∀ z : CapFilledCarrier x d n, TangentSpace (𝓡∂ 4) z →L[ℝ]
          TangentSpace (𝓡∂ 4) z →L[ℝ] ℝ)
      (sigma : Measure (CapFilledCarrier x d n))
      (hsigma : ∀ p, sigma.restrict (chartAt (EuclideanHalfSpace 4) p).source =
        cornerChartMeasure (𝓡∂ 4) volume (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g p)
      (W : TopologicalSpace.Opens (CapFilledCarrier x d n))
      (V : TopologicalSpace.Opens ClosedBall4)
      (hV : ∀ y : ClosedBall4, ‖y.val‖ = 1 → y ∈ V)
      (hWU : (W : Set (CapFilledCarrier x d n)) ⊆ capMatchedCollarOpen x d n hn)
      (hVW : capBranchedProjection x d n ⁻¹' (V : Set ClosedBall4) ⊆ W)
      (hg : ∀ z ∈ W, g z = capMatchedCollarTensor x d n hn S k z),
      ∃ beta : ℝ, 0 < beta ∧ beta < capAttachmentWidth x d ∧
        ∀ gamma : ℝ, 0 < gamma → gamma ≤ beta →
          (actualOutgoingMeasureOnX x d S.completion
            (normalizedCoverMeasure n (capBranchedProjection x d n) sigma)).restrict
              (range (retainedOriginalInclusion x d S.completion gamma)) =
            (actualRetainedOriginalMeasureOnX x d S gamma).restrict
              (actualMeasureOutgoing x d S.completion) := by
  letI := capFilledChartedSpace x d n hn
  intro g sigma hsigma W V hV hWU hVW hg
  obtain ⟨beta, hbeta, hwidth, _, _, hmatch, _⟩ :=
    exists_sameV_twoCap_refinement x d S.completion V hV
  refine ⟨beta, hbeta, hwidth, ?_⟩
  intro gamma _ hgamma
  exact actualOutgoingNormalizedMeasure_restrict_samePhysical x d n hn S hS k
    g sigma hsigma W V hWU hVW hg gamma (hmatch gamma hgamma)

#print axioms actualOutgoingNormalizedMeasure_restrict_samePhysical
#print axioms exists_actualOutgoing_measure_sameV_refinement
end KnotHolonomy.ContractRevision20261111.SourceActualOutgoingMeasureSeam004
