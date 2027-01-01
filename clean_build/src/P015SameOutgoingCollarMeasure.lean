import P015OutgoingFixedParameterVolume
import P015OutgoingFixedParameterImages
import P015OutgoingCollarGlobalMeasure
import P015OriginalClockMeasure

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option linter.style.haveILetI false
open Set Function MeasureTheory
open scoped ContDiff Topology Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41OutgoingPhysicalMeasure
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261111 SourceActualTwoCapMeasureTransport001
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open GG02 GG41Original GG41Product GG41ProductMeasure

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor) (hS : S.GeometryConditions)
local instance : MeasurableSpace (OutgoingBoundary x d n) := borel _
local instance : BorelSpace (OutgoingBoundary x d n) := ⟨rfl⟩
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩
local instance : MeasurableSpace UnitS3 := borel _
local instance : BorelSpace UnitS3 := ⟨rfl⟩
local instance (G : Completion.Geometry d.disk) : TopologicalSpace
    (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G

include hS

/-- Exact original σ on each complete finite boundary-chart rectangle and
every measurable accepted raw-time set. No native axis is removed. -/
theorem sameOutgoingPulledCollarMeasure_fixedRectangle
    (i : OutgoingChartIndex x d n hn) (U : Set BoundaryCoord)
    (A : Set (outgoingSmallTime B.gamma))
    (hU : MeasurableSet U) (hA : MeasurableSet A)
    (hUt : U⊆(outgoingFixedBoundaryChart x d n hn i).target) :
    outgoingPulledCollarMeasure x d n S hn anchor B
      (((outgoingFixedBoundaryChart x d n hn i).symm '' U) ×ˢ A) =
    sameOutgoingBoundaryMeasure x d n S hn anchor B
      ((outgoingFixedBoundaryChart x d n hn i).symm '' U) * outgoingAcceptedRawTimeMeasure B.gamma A := by
  have hJ : MeasurableSet (Subtype.val '' A : Set ℝ) :=
    (outgoingAcceptedTime_measurableEmbedding B.gamma).measurableSet_image.mpr hA
  have hQ : MeasurableSet (originalProductCoordinates.symm '' (U ×ˢ (Subtype.val '' A))) :=
    originalProductCoordinates.symm.toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr (hU.prod hJ)
  have hsub := outgoingFixedCapParameter_product_subset_source x d n hn B.gamma
    B.gamma_pos B.gamma_lt_width.le i U A hUt
  rw [outgoingPulledCollarMeasure_apply,
    ← outgoingFixedCapParameter_image_product x d n hn B.gamma B.gamma_pos B.gamma_lt_width.le i U A hUt,
    sameOutgoingMetricVolume_fixedChart_image x d n S hn anchor B hS i _ hQ hsub,
    sameOutgoingBoundaryMeasure_fixedChart_image x d n S hn anchor B i U hU hUt,
    outgoingAcceptedRawTimeMeasure_apply B.gamma A hA]
  have hc := originalProductCoordinates_symm_measurePreserving.setLIntegral_comp_emb
    originalProductCoordinates.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (fun w : E4 => outgoingFixedBoundaryDensity x d n hn B.g i (originalProductCoordinates w).1)
    (U ×ˢ (Subtype.val '' A))
  simp only [ContinuousLinearEquiv.apply_symm_apply] at hc
  rw [← hc]
  exact sameOutgoingFixedDensity_product_integral x d n S hn anchor B i U _ hU hUt

/-- The full accepted collar's original native volume is exactly the product
of the original induced boundary volume and the unchanged raw-time measure. -/
theorem sameOutgoingMetricVolume_product_pushforward :
    Measure.map (outgoingAcceptedProductCap x d n B.gamma B.gamma_lt_width.le)
      ((sameOutgoingBoundaryMeasure x d n S hn anchor B).prod (outgoingAcceptedRawTimeMeasure B.gamma)) =
    B.sigma.restrict (range (outgoingAcceptedProductCap x d n B.gamma B.gamma_lt_width.le)) :=
  sameOutgoingMetricVolume_product_pushforward_of_rectangles x d n S hn anchor B
    (sameOutgoingPulledCollarMeasure_fixedRectangle x d n S hn anchor B hS)

theorem sameOutgoingPhysicalMeasure_product_pushforward :
    Measure.map (outgoingPhysicalProductCap x d B.gamma B.gamma_lt_width.le)
      ((outgoingPhysicalBoundaryMeasure x d n S hn anchor B).prod (outgoingAcceptedRawTimeMeasure B.gamma)) =
    B.nu.restrict (outgoingAcceptedPhysicalCollarSet x d B.gamma B.gamma_lt_width.le) :=
  sameOutgoingPhysicalMeasure_product_of_nativeVolume x d n S hn anchor B
    (sameOutgoingMetricVolume_product_pushforward x d n S hn anchor B hS)

/-- The SAME original GG07/GG08 μ on the entire accepted outgoing collar is
the transport of its original degree-normalized boundary measure times raw time.
The physical cap map uses the literal original 2+s attachment clock. -/
theorem sameOutgoingFullMu_product_fullAcceptedCollar :
    B.mu.restrict (outgoingPhysicalInclusion x d S.completion ''
      (outgoingAttachmentClosedPoint x d ⁻¹' outgoingAcceptedPhysicalCollarSet x d B.gamma B.gamma_lt_width.le)) =
      actualOutgoingMeasureOnX x d S.completion
        (Measure.map (outgoingPhysicalProductCap x d B.gamma B.gamma_lt_width.le)
          ((outgoingPhysicalBoundaryMeasure x d n S hn anchor B).prod (outgoingAcceptedRawTimeMeasure B.gamma))) :=
  sameOutgoingFullMu_product_of_nativeVolume x d n S hn anchor B
    (sameOutgoingMetricVolume_product_pushforward x d n S hn anchor B hS)

omit hS in
theorem sameOutgoingD5_le_width : B.D.charts.beta≤capAttachmentWidth x d := by
  have hb : B.D.charts.beta=B.gamma := B.same_beta
  rw [hb]
  exact B.gamma_lt_width.le

/-- Literal original D5 beta, without choosing a smaller witness or width. -/
theorem sameOutgoingFullMu_product_fullD5Collar :
    B.mu.restrict (outgoingPhysicalInclusion x d S.completion ''
      (outgoingAttachmentClosedPoint x d ⁻¹' outgoingAcceptedPhysicalCollarSet x d B.D.charts.beta
        (sameOutgoingD5_le_width x d n S hn anchor B))) =
      actualOutgoingMeasureOnX x d S.completion
        (Measure.map (outgoingPhysicalProductCap x d B.D.charts.beta
          (sameOutgoingD5_le_width x d n S hn anchor B))
          ((outgoingPhysicalBoundaryMeasure x d n S hn anchor B).prod
            (outgoingAcceptedRawTimeMeasure B.D.charts.beta))) := by
  have hb : B.D.charts.beta=B.gamma := B.same_beta
  have htransport : ∀ (β : ℝ) (hβb : β≤capAttachmentWidth x d), β=B.gamma →
      B.mu.restrict (outgoingPhysicalInclusion x d S.completion ''
        (outgoingAttachmentClosedPoint x d ⁻¹' outgoingAcceptedPhysicalCollarSet x d β hβb)) =
      actualOutgoingMeasureOnX x d S.completion
        (Measure.map (outgoingPhysicalProductCap x d β hβb)
          ((outgoingPhysicalBoundaryMeasure x d n S hn anchor B).prod
            (outgoingAcceptedRawTimeMeasure β))) := by
    intro β hβb heq
    subst β
    exact sameOutgoingFullMu_product_fullAcceptedCollar x d n S hn anchor B hS
  exact htransport B.D.charts.beta (sameOutgoingD5_le_width x d n S hn anchor B) hb

#print axioms sameOutgoingMetricVolume_product_pushforward
#print axioms sameOutgoingPhysicalMeasure_product_pushforward
#print axioms sameOutgoingFullMu_product_fullAcceptedCollar
#print axioms sameOutgoingFullMu_product_fullD5Collar

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41OutgoingPhysicalMeasure
