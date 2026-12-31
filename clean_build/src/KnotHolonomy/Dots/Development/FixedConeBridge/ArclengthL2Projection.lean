import KnotHolonomy.Dots.Development.FixedConeBridge.ArclengthGraphTransport

/-! Exact localization of the genuine inverse arclength L2 transport.
The adjoint extension followed by pullback is the actual source-arc indicator,
for arbitrary whole-source L2 data. This supplies a literal localization
identity needed when assembling the proven local native graph approximants. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold MeasureTheory
open scoped Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open SingularAnalysis SingularAnalysis.FixedCone SU2OneForm
open SphereIntegration ReferenceConnection
attribute [local instance] tubeLongitudeBorel tubeLongitudeBorelSpace
attribute [local instance] nativeTubeSourceBorel nativeTubeSourceBorelSpace

/-- The exact source arc restriction in the unchanged whole-source L2 space. -/
def regularArclengthRestrictionL2 (K : Representative) (c : Circle) (R : ℝ)
    (V : WholeRegularSourceL2 K R) : WholeRegularSourceL2 K R :=
  ((Lp.memLp V).indicator (tubeArclengthSpatialChart K c).open_source.measurableSet).toLp
    ((tubeArclengthSpatialChart K c).source.indicator V)

theorem regularArclengthRestrictionL2_ae (K : Representative) (c : Circle) (R : ℝ)
    (V : WholeRegularSourceL2 K R) :
    regularArclengthRestrictionL2 K c R V =ᵐ[regularTubeSourceMeasure K R]
      (tubeArclengthSpatialChart K c).source.indicator V := MemLp.coeFn_toLp _

theorem regularArclengthRestrictionL2_inner (K : Representative) (c : Circle) (R : ℝ)
    (U V : WholeRegularSourceL2 K R) :
    ⟪U, regularArclengthRestrictionL2 K c R V⟫_ℝ =
      ∫ x in (tubeArclengthSpatialChart K c).source,
        ⟪U x, V x⟫_ℝ ∂regularTubeSourceMeasure K R := by
  rw [L2.inner_def, ← integral_indicator (tubeArclengthSpatialChart K c).open_source.measurableSet]
  apply integral_congr_ae
  filter_upwards [regularArclengthRestrictionL2_ae K c R V] with x hx
  rw [hx]
  by_cases hm : x ∈ (tubeArclengthSpatialChart K c).source
  · simp only [Set.indicator_of_mem hm]
  · simp only [Set.indicator_of_notMem hm, inner_zero_right]

/-- Pairing of the two literal chart pullbacks is the original source pairing
restricted to the genuine arc. No compact-support condition is imposed. -/
theorem regularArclengthL2_inner (K : Representative) (c : Circle) (R : ℝ)
    (U V : WholeRegularSourceL2 K R) :
    ⟪regularArclengthL2 K c R U, regularArclengthL2 K c R V⟫_ℝ =
      ∫ x in (tubeArclengthSpatialChart K c).source,
        ⟪U x, V x⟫_ℝ ∂regularTubeSourceMeasure K R := by
  have hi := wholeRegularSourceL2_integrable_inner K R U V (Lp.memLp V)
  have htransport := (tubeArclengthSpatialChart_integral K c R
    (fun x => ⟪U x, V x⟫_ℝ) hi.restrict).2
  rw [L2.inner_def]
  calc
    (∫ v, ⟪regularArclengthL2 K c R U v, regularArclengthL2 K c R V v⟫_ℝ) =
        ∫ v in tubeArclengthSpatialRegion K c R,
          ⟪U ((tubeArclengthSpatialChart K c).symm v),
            V ((tubeArclengthSpatialChart K c).symm v)⟫_ℝ := by
      rw [← integral_indicator (tubeArclengthSpatialRegion_isOpen K c R).measurableSet]
      apply integral_congr_ae
      filter_upwards [regularArclengthL2_ae K c R U,
        regularArclengthL2_ae K c R V] with v hu hv
      rw [hu, hv]
      by_cases hm : v ∈ tubeArclengthSpatialRegion K c R
      · simp only [regularArclengthFunction, Set.indicator_of_mem hm]
      · simp only [regularArclengthFunction, Set.indicator_of_notMem hm, inner_zero_left]
    _ = _ := by simpa only [tubeArclengthSpatialChart_source] using htransport

/-- The genuine adjoint extension exactly returns the local source arc
restriction of every original L2 vector. -/
theorem regularArclengthExtensionL2_pullback (K : Representative) (c : Circle) (R : ℝ)
    (V : WholeRegularSourceL2 K R) :
    regularArclengthExtensionL2 K c R (regularArclengthL2 K c R V) =
      regularArclengthRestrictionL2 K c R V := by
  apply ext_inner_left ℝ
  intro U
  rw [regularArclengthExtensionL2, ContinuousLinearMap.adjoint_inner_right,
    regularArclengthPullbackCLM_apply, regularArclengthL2_inner,
    regularArclengthRestrictionL2_inner]

end KnotHolonomy.Dots.Development.FixedConeBridge
