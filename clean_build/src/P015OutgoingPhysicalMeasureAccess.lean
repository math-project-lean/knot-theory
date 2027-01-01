import P015OriginalCollarMeasure
import P015SameWitness

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option linter.style.haveILetI false
open Set Function MeasureTheory
open scoped ContDiff Topology Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41OutgoingPhysicalMeasure
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open SourceCapBranchedCarrier SourceCapBranchedTopology SourceCapFilledChartedSpace
open SourceCapFilledSmoothManifold SourceFiniteCoverQuotientMeasure SourceCornerChartMeasure
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapMeasurePartition
open SourceActualTwoCapComplement SourceActualIncomingPhysicalMeasure001 SourceActualCapAttachment
open KnotHolonomy.ContractRevision20261111 SourceActualTwoCapMeasureTransport001
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open GG01 GG02 GG41ProductMeasure GG41CollarMeasure

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
local instance (n : ℕ) : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance (n : ℕ) : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩
local instance (G : Completion.Geometry d.disk) : TopologicalSpace
    (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G

/-- Literal outgoing physical-cap inclusion into the original attachment. -/
def outgoingPhysicalInclusion (G : Completion.Geometry d.disk) :
    capAttachmentBall x d → ActualTwoCapAttachment x d G :=
  leftInclusion (actualTwoCapOverlap x d G) ∘ Sum.inl

theorem outgoingPhysicalInclusion_injective (G : Completion.Geometry d.disk) :
    Injective (outgoingPhysicalInclusion x d G) :=
  (leftInclusion_injective (actualTwoCapOverlap x d G)).comp Sum.inl_injective

theorem originalOutgoingRestriction_image
    (G : Completion.Geometry d.disk)
    (μ : Measure (ActualTwoCapAttachment x d G)) (ν : Measure ClosedBall4)
    (hμ : μ.restrict (actualMeasureOutgoing x d G) = actualOutgoingMeasureOnX x d G ν)
    (V : Set ClosedBall4) (hV : MeasurableSet V) :
    μ.restrict (outgoingPhysicalInclusion x d G '' (outgoingAttachmentClosedPoint x d ⁻¹' V)) =
      actualOutgoingMeasureOnX x d G (ν.restrict V) := by
  ext A hA
  rw [Measure.restrict_apply hA,actualOutgoingMeasureOnX_apply,Measure.restrict_apply' hV]
  have hsub : A ∩ outgoingPhysicalInclusion x d G '' (outgoingAttachmentClosedPoint x d ⁻¹' V) ⊆
      actualMeasureOutgoing x d G := by
    rintro z ⟨_,y,hy,rfl⟩
    exact ⟨y,rfl⟩
  rw [← μ.restrict_eq_self hsub,hμ,actualOutgoingMeasureOnX_apply]
  change ν (outgoingAttachmentClosedPoint x d ''
      (outgoingPhysicalInclusion x d G ⁻¹' (A ∩ outgoingPhysicalInclusion x d G ''
        (outgoingAttachmentClosedPoint x d ⁻¹' V)))) =
    ν ((outgoingAttachmentClosedPoint x d '' (outgoingPhysicalInclusion x d G ⁻¹' A)) ∩ V)
  rw [preimage_inter,(outgoingPhysicalInclusion_injective x d G).preimage_image]
  rw [image_inter_preimage]

variable (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ))
  (hn : 0<n) (anchor : Circle) (B : GG41OriginalSelection x d n S hn anchor)

theorem sameOutgoingMetricVolume_finite : IsFiniteMeasure B.sigma :=
  B.physical.2.2.2.2.1

theorem sameOutgoingMetricVolume_chart (p : CapFilledCarrier x d n) :
    letI := capFilledChartedSpace x d n hn
    B.sigma.restrict (chartAt (EuclideanHalfSpace 4) p).source =
      cornerChartMeasure (modelWithCornersEuclideanHalfSpace 4) volume
        (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis B.g p :=
  B.physical.2.2.2.2.2.2.1 p

theorem sameOutgoing_physical_normalization :
    B.nu = normalizedCoverMeasure n (capBranchedProjection x d n) B.sigma :=
  B.physical.2.2.2.2.2.2.2.1

/-- Exact image-density readback for the original σ in an arbitrary genuine
interior parameter of the same native filled cap. -/
theorem sameOutgoingMetricVolume_parameter_image
    (p : CapFilledCarrier x d n) (f : E4 → CapFilledCarrier x d n)
    (Q : Set E4) (hQ : MeasurableSet Q)
    (hsource : letI := capFilledChartedSpace x d n hn
      ∀ z∈Q, f z∈(SourceInteriorEuclideanCharts.euclideanChart
        (modelWithCornersEuclideanHalfSpace 4) p).source)
    (hinj : InjOn f Q)
    (hf : letI := capFilledChartedSpace x d n hn
      ∀ z∈Q, ContMDiffAt (𝓡 4) (modelWithCornersEuclideanHalfSpace 4) ∞ f z) :
    letI := capFilledChartedSpace x d n hn
    B.sigma (f '' Q) = ∫⁻ z in Q, ENNReal.ofReal
      (SourcePositiveMetricGram.metricDensity (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
        (actualCornerParameterTensor (modelWithCornersEuclideanHalfSpace 4) B.g f z)) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  exact actualCornerMetricMeasure_parameter_image (modelWithCornersEuclideanHalfSpace 4)
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis B.g volume B.sigma p
    (sameOutgoingMetricVolume_chart x d n S hn anchor B p) f Q hQ hsource hinj hf

theorem sameOutgoingPhysicalMeasure_restrict_normalized
    (V : Set ClosedBall4) (hV : MeasurableSet V) :
    B.nu.restrict V = normalizedCoverMeasure n (capBranchedProjection x d n)
      (B.sigma.restrict ((capBranchedProjection x d n) ⁻¹' V)) := by
  rw [sameOutgoing_physical_normalization x d n S hn anchor B]
  unfold normalizedCoverMeasure
  rw [Measure.restrict_smul,Measure.restrict_map
    (capBranchedProjection_continuous x d n).measurable hV]

/-- The original GG07/GG08 μ restricted to an actual physical outgoing region
is exactly one degree-normalization of the SAME cap volume on its full preimage. -/
theorem sameOutgoingPhysicalMeasure_restrict_fullPreimage
    (V : Set ClosedBall4) (hV : MeasurableSet V) :
    B.mu.restrict (outgoingPhysicalInclusion x d S.completion ''
      (outgoingAttachmentClosedPoint x d ⁻¹' V)) =
      actualOutgoingMeasureOnX x d S.completion
        (normalizedCoverMeasure n (capBranchedProjection x d n)
          (B.sigma.restrict ((capBranchedProjection x d n) ⁻¹' V))) := by
  have hμ := samePhysicalMeasure_outgoing x d S B.gamma B.nu
    (incomingActualPhysicalMeasure x d S hn) B.mu B.measure_eq
  rw [originalOutgoingRestriction_image x d S.completion B.mu B.nu hμ V hV,
    sameOutgoingPhysicalMeasure_restrict_normalized x d n S hn anchor B V hV]

#print axioms sameOutgoingMetricVolume_parameter_image
#print axioms sameOutgoingPhysicalMeasure_restrict_fullPreimage

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41OutgoingPhysicalMeasure
