import P015IncomingCollarGlobalMeasure

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
open Set Function MeasureTheory Filter
open scoped ContDiff Topology Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41IncomingPhysicalMeasure
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceFiniteCoverQuotientMeasure
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001
open SourceActualIncomingAttachmentSmooth001 SourceActualIncomingPhysicalMeasure001
open SourceActualIncomingMetricWindows001 SourceActualIncomingBallNative001
open GG41 GG41Original GG41Product GG41ProductMeasure GG41IncomingMeasure GG41CollarMeasure
open GG41IncomingCollarVolume GG41IncomingCollarGlobal
local instance : Fact (Module.finrank ℝ E4 = 3+1) := ⟨by simp [E4]⟩
local instance : MeasurableSpace incomingCapBall := borel _
local instance : BorelSpace incomingCapBall := ⟨rfl⟩
local instance : MeasurableSpace UnitS3 := borel _
local instance : BorelSpace UnitS3 := ⟨rfl⟩

/-- Normalization is applied once to the original finite cover and commutes with raw-time product. -/
theorem normalizedCoverMeasure_prod_any {Y Z T : Type*}
    [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace T]
    (n : ℕ) (π : Y → Z) (σ : Measure Y) [SFinite σ]
    (τ : Measure T) [SFinite τ] (hπ : Measurable π) :
    (normalizedCoverMeasure n π σ).prod τ =
      normalizedCoverMeasure n (Prod.map π (id : T → T)) (σ.prod τ) := by
  unfold normalizedCoverMeasure
  rw [Measure.prod_smul_left]
  congr 1
  simpa only [Measure.map_id] using Measure.map_prod_map σ τ hπ measurable_id

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem incomingNativeCollarSet_eq (γ : ℝ) :
    incomingNativeCollarSet x d γ =
      incomingAttachmentCapPoint x d '' (univ ×ˢ incomingAcceptedTime x d γ) := by
  unfold incomingNativeCollarSet
  congr 1
  ext p
  simp only [incomingAcceptedTime,mem_setOf_eq,mem_prod,mem_univ,true_and]

theorem incomingNativeCollarSet_measurable (γ : ℝ) :
    MeasurableSet (incomingNativeCollarSet x d γ) := by
  rw [incomingNativeCollarSet_eq]
  exact (incomingCap_measurableEmbedding x d).measurableSet_image.mpr
    (MeasurableSet.univ.prod (incomingAcceptedTime_measurable x d γ))

variable {n : ℕ} (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ))
  (hS : S.GeometryConditions) (hn : 0<n)

theorem incomingActualPhysicalMeasure_restrict_normalized (γ : ℝ) :
    (incomingActualPhysicalMeasure x d S hn).restrict (incomingNativeCollarSet x d γ) =
      normalizedCoverMeasure n (incomingNativeBallMap n)
        ((incomingActualMetricVolume x d S hn).restrict (incomingNativeCollarSet x d γ)) := by
  unfold incomingActualPhysicalMeasure normalizedCoverMeasure
  rw [Measure.restrict_smul,
    Measure.restrict_map (incomingNativeBallMap n).continuous.measurable
      (incomingNativeCollarSet_measurable x d γ),incomingNativeCollarSet_preimage]

include hS in
/-- The degree-normalized original physical cap measure is the pushforward of
its original normalized boundary volume times unchanged raw time on the full collar. -/
theorem incomingActualPhysicalMeasure_product_pushforward
    (γ : ℝ) (hγ : γ ≤ incomingMetricUniformWidth x d) :
    Measure.map (incomingAttachmentCapPoint x d)
        ((incomingPhysicalBoundaryMeasure x d S hS hn).prod (incomingRawTimeMeasure x d γ)) =
      (incomingActualPhysicalMeasure x d S hn).restrict (incomingNativeCollarSet x d γ) := by
  letI := incomingBoundaryMeasure_finite x d S hS hn
  letI := incomingRawTimeMeasure_finite x d γ
  rw [incomingPhysicalBoundaryMeasure,normalizedCoverMeasure_prod_any n (incomingNativeSphereMap n)
    (incomingBoundaryMeasure x d S hS hn) (incomingRawTimeMeasure x d γ)
    (incomingNativeSphereMap n).continuous.measurable]
  have hcommute : incomingAttachmentCapPoint x d ∘
      Prod.map (incomingNativeSphereMap n) (id : capAttachmentTimeOpen x d → capAttachmentTimeOpen x d) =
      incomingNativeBallMap n ∘ incomingAttachmentCapPoint x d := by
    funext p
    exact incomingProductCap_projection_eq x d n p
  have hmap : Measure.map (incomingAttachmentCapPoint x d)
      (normalizedCoverMeasure n (Prod.map (incomingNativeSphereMap n) id)
        ((incomingBoundaryMeasure x d S hS hn).prod (incomingRawTimeMeasure x d γ))) =
      normalizedCoverMeasure n (incomingNativeBallMap n)
        (Measure.map (incomingAttachmentCapPoint x d)
          ((incomingBoundaryMeasure x d S hS hn).prod (incomingRawTimeMeasure x d γ))) := by
    unfold normalizedCoverMeasure
    rw [Measure.map_smul _ (incomingCap_measurableEmbedding x d).measurable.aemeasurable,
      Measure.map_map (incomingCap_measurableEmbedding x d).measurable
        ((incomingNativeSphereMap n).continuous.measurable.prodMap measurable_id),
      Measure.map_map (incomingNativeBallMap n).continuous.measurable
        (incomingCap_measurableEmbedding x d).measurable,hcommute]
  rw [hmap,incomingActualMetricVolume_product_pushforward x d S hS hn γ hγ,
    ← incomingNativeCollarSet_eq,← incomingActualPhysicalMeasure_restrict_normalized]

#print axioms incomingActualPhysicalMeasure_product_pushforward

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41IncomingPhysicalMeasure
