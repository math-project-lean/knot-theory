import KnotHolonomy.Dots.Development.SingularAnalysis.ArclengthL2Pullback
import KnotHolonomy.Dots.Development.SingularAnalysis.WholeRegularCoverPairing

/-! Genuine Bochner pairing transport from actual whole-source L2 to ordinary
Spatial L2, with support, representatives and integrability made explicit. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold MeasureTheory
open scoped Manifold ContDiff InnerProductSpace ENNReal
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open SphereIntegration ReferenceConnection SU2OneForm
attribute [local instance] tubeLongitudeBorel tubeLongitudeBorelSpace
attribute [local instance] nativeTubeSourceBorel nativeTubeSourceBorelSpace

/-- Actual L2 representatives introduce precisely the coordinate-region indicator. -/
theorem regularArclengthL2_pairing_ae (K : Representative) (c : Circle) (R : ℝ)
    (U : WholeRegularSourceL2 K R) (phi : EuclideanSpace ℝ (Fin 3) → RealForm) :
    (fun v => ⟪regularArclengthL2 K c R U v,phi v⟫_ℝ) =ᵐ[volume]
      (tubeArclengthSpatialRegion K c R).indicator
        (fun v => ⟪U ((tubeArclengthSpatialChart K c).symm v),phi v⟫_ℝ) := by
  filter_upwards [regularArclengthL2_ae K c R U] with v hv
  rw [hv]
  by_cases h : v ∈ tubeArclengthSpatialRegion K c R
  · simp only [regularArclengthFunction,Set.indicator_of_mem h]
  · simp only [regularArclengthFunction,Set.indicator_of_notMem h,inner_zero_left]

/-- A supported genuine native test pairing transports with exact volume and
both integrabilities. The Spatial function may be arbitrary off the chart. -/
theorem regularArclengthL2_pairing (K : Representative) (c : Circle) (R : ℝ)
    (U : WholeRegularSourceL2 K R) (F : Source → RealForm)
    (hF : MemLp F 2 (regularTubeSourceMeasure K R))
    (hs : tsupport F ⊆ (tubeArclengthSpatialChart K c).source)
    (phi : EuclideanSpace ℝ (Fin 3) → RealForm)
    (he : ∀ v ∈ tubeArclengthSpatialRegion K c R,
      F ((tubeArclengthSpatialChart K c).symm v) = phi v) :
    Integrable (fun v => ⟪regularArclengthL2 K c R U v,phi v⟫_ℝ) volume ∧
    (∫ v, ⟪regularArclengthL2 K c R U v,phi v⟫_ℝ) = ⟪U,hF.toLp F⟫_ℝ := by
  have hi := wholeRegularSourceL2_integrable_inner K R U F hF
  obtain ⟨hp,hpint⟩ := tubeArclengthSpatialChart_integral K c R
    (fun x => ⟪U x,F x⟫_ℝ) hi.restrict
  have ha : (fun v => ⟪U ((tubeArclengthSpatialChart K c).symm v),
      F ((tubeArclengthSpatialChart K c).symm v)⟫_ℝ) =ᵐ[
        volume.restrict (tubeArclengthSpatialRegion K c R)]
      (fun v => ⟪U ((tubeArclengthSpatialChart K c).symm v),phi v⟫_ℝ) := by
    filter_upwards [ae_restrict_mem (tubeArclengthSpatialRegion_isOpen K c R).measurableSet] with v hv
    rw [he v hv]
  have hpi : Integrable ((tubeArclengthSpatialRegion K c R).indicator
      (fun v => ⟪U ((tubeArclengthSpatialChart K c).symm v),phi v⟫_ℝ)) volume :=
    (integrable_indicator_iff (tubeArclengthSpatialRegion_isOpen K c R).measurableSet).mpr (hp.congr ha)
  have hl := regularArclengthL2_pairing_ae K c R U phi
  refine ⟨hpi.congr hl.symm,?_⟩
  rw [integral_congr_ae hl,integral_indicator (tubeArclengthSpatialRegion_isOpen K c R).measurableSet,
    ← integral_congr_ae ha]
  change (∫ v in tubeArclengthSpatialRegion K c R,
    (fun x => ⟪U x,F x⟫_ℝ) ((tubeArclengthSpatialChart K c).symm v)) = _
  rw [hpint,wholeRegularSourceL2_inner_toLp K R]
  apply setIntegral_eq_integral_of_ae_compl_eq_zero
  filter_upwards with x
  intro hx
  have hn : x ∉ tsupport F := by
    intro h
    exact hx (by simpa only [tubeArclengthSpatialChart_source,Set.mem_ofPred_eq] using hs h)
  rw [(notMem_tsupport_iff_eventuallyEq.mp hn).self_of_nhds,Pi.zero_apply,inner_zero_right]

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
