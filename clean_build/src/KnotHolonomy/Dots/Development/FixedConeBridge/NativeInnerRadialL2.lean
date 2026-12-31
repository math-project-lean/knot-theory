import KnotHolonomy.Dots.Development.FixedConeBridge.NativeFiniteArclengthLocalization
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeInnerRadialCutoff
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeTubeProjection

/-! The finite source partition descends to the literal original radial
localization, for every native L2 class. The normal cover preserves radius,
and the degree-normalized adjoint removes only the actual tube restriction.
The residual input vanishes on the genuine positive inner core tube. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
open Set Function Filter Topology Manifold MeasureTheory
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise SchwartzMap

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotNormalTwoFrame
open SingularAnalysis SingularAnalysis.FixedCone SU2OneForm SpatialHessian
open SphereIntegration ReferenceConnection
attribute [local instance] tubeLongitudeBorel tubeLongitudeBorelSpace
attribute [local instance] nativeTubeSourceBorel nativeTubeSourceBorelSpace

/-- The actual normal-plane bump used in the previously constructed native cutoff. -/
def nativeInnerSourceRadial (K : Representative) (z : E2) : ℝ :=
  radialCutoff K ((4 : ℝ) • z)

theorem nativeInnerSourceRadial_contDiff (K : Representative) :
    ContDiff ℝ ∞ (nativeInnerSourceRadial K) :=
  (radialCutoff_contDiff K).comp (((4 : ℝ) • ContinuousLinearMap.id ℝ E2).contDiff)

theorem nativeInnerSourceRadial_tsupport (K : Representative) :
    tsupport (nativeInnerSourceRadial K) ⊆ Metric.closedBall (0 : E2) (nativeInnerCutoffOuterRadius K) := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro z hz
  rw [Metric.mem_closedBall,dist_zero_right]
  by_contra hn
  apply hz
  apply radialCutoff_eq_zero K
  rw [norm_smul]
  norm_num only [Real.norm_eq_abs,abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
  dsimp [nativeInnerCutoffOuterRadius] at hn
  linarith

theorem nativeInnerSourceRadial_hasCompactSupport (K : Representative) :
    HasCompactSupport (nativeInnerSourceRadial K) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
    ((subset_tsupport _).trans (nativeInnerSourceRadial_tsupport K))

theorem nativeInnerSourceRadial_support_radius (K : Representative) :
    ∀ z ∈ tsupport (nativeInnerSourceRadial K), ‖z‖ < innerRadius K := by
  intro z hz
  have h := nativeInnerSourceRadial_tsupport K hz
  rw [Metric.mem_closedBall,dist_zero_right] at h
  exact h.trans_lt (nativeInnerCutoffOuterRadius_lt_inner K)

/-- The actual covered parameter leaves this radial scalar unchanged. -/
theorem nativeInnerRadialCutoff_covered (K : Representative) (n : ℕ)
    (x : nativeTubeSourceOpen K) (hx : ‖x.1.2‖ ≤ innerRadius K) :
    nativeInnerRadialCutoff K (nativeTubeCoveredParam K n x) = nativeInnerSourceRadial K x.1.2 := by
  have hp : nativeTubeCoveredParam K n x ∈ puncturedTube K :=
    nativeTubeParam_mem_puncturedTube K (nativeTubeSourceCover K n x)
  have hr : ‖(tubeInverse K (nativeTubeCoveredParam K n x)).2‖ ≤ innerRadius K := by
    change ‖(tubeInverse K (nativeTubeParam K (nativeTubeSourceCover K n x))).2‖ ≤ _
    rw [tubeInverse_nativeTubeParam]
    change ‖NormalCone.coverMap n x.1.2‖ ≤ _
    rwa [NormalCone.coverMap_norm]
  rw [nativeInnerRadialCutoff,nativeCollarCoefficientExtension_near K _ hp hr]
  change radialCutoff K ((4 : ℝ) • (tubeInverse K (nativeTubeParam K (nativeTubeSourceCover K n x))).2) = _
  rw [tubeInverse_nativeTubeParam]
  change radialCutoff K ((4 : ℝ) • NormalCone.coverMap n x.1.2) = radialCutoff K ((4 : ℝ) • x.1.2)
  apply radialCutoff_eq_of_norm_eq
  simp only [norm_smul,NormalCone.coverMap_norm]

/-- Literal bounded multiplication by the actual native smooth cutoff. -/
def nativeInnerRadialL2 (K : Representative) (nu : ℝ) : H K nu →L[ℝ] H K nu :=
  realScalarL2 (patchedConeMeasure K nu) (nativeInnerRadialCutoff K)
    (nativeInnerRadialCutoff_contMDiff K).continuous.aestronglyMeasurable 1
    (Eventually.of_forall (nativeInnerRadialCutoff_norm_le K))

theorem nativeInnerRadialL2_ae (K : Representative) (nu : ℝ) (u : H K nu) :
    nativeInnerRadialL2 K nu u =ᵐ[patchedConeMeasure K nu] fun p => nativeInnerRadialCutoff K p • u p :=
  realScalarL2_ae (patchedConeMeasure K nu) (nativeInnerRadialCutoff K)
    (nativeInnerRadialCutoff_contMDiff K).continuous.aestronglyMeasurable 1
    (Eventually.of_forall (nativeInnerRadialCutoff_norm_le K)) u

/-- The original compact smooth multiplication and the genuine L2 multiplier
are the same actual class. -/
theorem nativeInnerRadialL2_toH (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (z₀ : Circle) (u : SmoothExtended K)
    (hu : HasCompactSupport (fieldCoordinates K nu z₀ (smoothNativeField K u))) :
    nativeInnerRadialL2 K nu (toH K nu z₀ (smoothNativeField K u) (smoothNativeField_memL2 K hnu z₀ u hu)) =
      toH K nu z₀ (smoothNativeField K (nativeInnerLocalized K u))
        (smoothNativeField_memL2 K hnu z₀ (nativeInnerLocalized K u) (nativeInnerLocalized_compact K nu z₀ u hu)) := by
  apply Lp.ext
  filter_upwards [nativeInnerRadialL2_ae K nu
      (toH K nu z₀ (smoothNativeField K u) (smoothNativeField_memL2 K hnu z₀ u hu)),
    toH_ae K nu z₀ (smoothNativeField K u) (smoothNativeField_memL2 K hnu z₀ u hu),
    toH_ae K nu z₀ (smoothNativeField K (nativeInnerLocalized K u))
      (smoothNativeField_memL2 K hnu z₀ (nativeInnerLocalized K u) (nativeInnerLocalized_compact K nu z₀ u hu))]
    with p hl hu hr
  rw [hl,hu,hr,nativeInnerLocalized_coordinates]

theorem regularCoverLift_innerRadial_ae (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (z₀ : Circle) (b : Complement K) (u : H K (n : ℝ)) :
    regularCoverLift K hn ell z₀ b (le_refl (innerRadius K)) (nativeInnerRadialL2 K (n : ℝ) u) =ᵐ[
      regularOpenSourceMeasure K (innerRadius K)]
      fun x => nativeInnerSourceRadial K x.1.2 • regularCoverLift K hn ell z₀ b (le_refl (innerRadius K)) u x := by
  filter_upwards [regularCoverLift_ae K hn ell z₀ b (le_refl (innerRadius K))
      (nativeInnerRadialL2 K (n : ℝ) u),
    regularCoverLift_ae K hn ell z₀ b (le_refl (innerRadius K)) u,
    nativeTubeCoveredParam_ae K hn b (le_refl (innerRadius K)) (nativeInnerRadialL2_ae K (n : ℝ) u),
    regularOpenSourceMeasure_ae_radius K (le_refl (innerRadius K))] with x hl hu hc hx
  rw [hl,hu]
  simp only [regularCoverFunction,hc,map_smul,nativeInnerRadialCutoff_covered K n x hx.le]

/-- Literal commutation of the native L2 cutoff with the whole regular-cover
lift, with no trace on the omitted axis and no global-inverse assertion. -/
theorem wholeRegularCoverL2Map_innerRadial (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (z₀ : Circle) (b : Complement K) (u : H K (n : ℝ)) :
    wholeRegularCoverL2Map K hn ell z₀ b (le_refl (innerRadius K)) (nativeInnerRadialL2 K (n : ℝ) u) =
      nativeRadialSourceMultiplier K (innerRadius K) (nativeInnerSourceRadial K)
        (nativeInnerSourceRadial_contDiff K) (nativeInnerSourceRadial_hasCompactSupport K)
        (wholeRegularCoverL2Map K hn ell z₀ b (le_refl (innerRadius K)) u) := by
  let W := wholeRegularCoverL2Map K hn ell z₀ b (le_refl (innerRadius K)) u
  let V := nativeRadialSourceMultiplier K (innerRadius K) (nativeInnerSourceRadial K)
    (nativeInnerSourceRadial_contDiff K) (nativeInnerSourceRadial_hasCompactSupport K) W
  have hv := (regularSourceInclusionMeasurePreserving K (le_refl (innerRadius K))).quasiMeasurePreserving.ae_eq_comp
    (nativeRadialSourceMultiplier_ae K (innerRadius K) (nativeInnerSourceRadial K)
      (nativeInnerSourceRadial_contDiff K) (nativeInnerSourceRadial_hasCompactSupport K) W)
  have hw := regularSourceL2Equiv_symm_ae K (le_refl (innerRadius K))
    (regularCoverL2Map K hn ell z₀ b (le_refl (innerRadius K)) u)
  apply (regularSourceL2Equiv K (le_refl (innerRadius K))).injective
  change regularSourceL2Equiv K (le_refl (innerRadius K))
      ((regularSourceL2Equiv K (le_refl (innerRadius K))).symm
        (regularCoverL2Map K hn ell z₀ b (le_refl (innerRadius K)) (nativeInnerRadialL2 K (n : ℝ) u))) =
    regularSourceL2Equiv K (le_refl (innerRadius K)) V
  rw [LinearIsometryEquiv.apply_symm_apply]
  change regularCoverLift K hn ell z₀ b (le_refl (innerRadius K)) (nativeInnerRadialL2 K (n : ℝ) u) =
    regularSourceRestriction K (le_refl (innerRadius K)) V
  apply Lp.ext
  filter_upwards [regularCoverLift_innerRadial_ae K hn ell z₀ b u,
    Lp.coeFn_compMeasurePreserving V (regularSourceInclusionMeasurePreserving K (le_refl (innerRadius K))),
    hv,hw] with x hl hr hv hw
  change regularCoverLift K hn ell z₀ b (le_refl (innerRadius K)) (nativeInnerRadialL2 K (n : ℝ) u) x =
    Lp.compMeasurePreserving _ (regularSourceInclusionMeasurePreserving K (le_refl (innerRadius K))) V x
  rw [hl,hr,hv]
  change nativeInnerSourceRadial K x.1.2 • regularCoverLift K hn ell z₀ b (le_refl (innerRadius K)) u x =
    nativeInnerSourceRadial K x.1.2 • W (x : Source)
  exact congrArg (fun v : RealForm => nativeInnerSourceRadial K x.1.2 • v) hw.symm

theorem nativeTubeRestrictionL2_innerRadial (K : Representative) (nu : ℝ) (u : H K nu) :
    nativeTubeRestrictionL2 K nu (le_refl (innerRadius K)) (nativeInnerRadialL2 K nu u) =
      nativeInnerRadialL2 K nu u := by
  apply Lp.ext
  filter_upwards [nativeTubeRestrictionL2_ae K nu (le_refl (innerRadius K)) (nativeInnerRadialL2 K nu u),
    nativeInnerRadialL2_ae K nu u] with p hr hu
  rw [hr]
  by_cases hp : p ∈ complementTubeBall K (innerRadius K)
  · rw [indicator_of_mem hp]
  · rw [indicator_of_notMem hp,hu]
    have hz : nativeInnerRadialCutoff K p = 0 :=
      notMem_support.mp (fun hh => hp (nativeInnerRadialCutoff_tsupport K (subset_tsupport _ hh)))
    rw [hz,zero_smul]

/-- Exact native input of the proved finite graph assembly. -/
theorem nativeWholeSourceDescent_innerRadial (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (z₀ : Circle) (b : Complement K) (u : H K (n : ℝ)) :
    nativeWholeSourceDescent K hn ell z₀ b (le_refl (innerRadius K))
      (nativeRadialSourceMultiplier K (innerRadius K) (nativeInnerSourceRadial K)
        (nativeInnerSourceRadial_contDiff K) (nativeInnerSourceRadial_hasCompactSupport K)
        (wholeRegularCoverL2Map K hn ell z₀ b (le_refl (innerRadius K)) u)) =
      nativeInnerRadialL2 K (n : ℝ) u := by
  rw [← wholeRegularCoverL2Map_innerRadial,nativeWholeSourceDescent_lift_eq_restriction,
    nativeTubeRestrictionL2_innerRadial]

theorem nativeInnerRadialL2_ae_core (K : Representative) (nu : ℝ) (u : H K nu) :
    ∀ᵐ p ∂patchedConeMeasure K nu,
      p ∈ complementTubeBall K (nativeInnerCutoffCoreRadius K) → nativeInnerRadialL2 K nu u p = u p := by
  filter_upwards [nativeInnerRadialL2_ae K nu u] with p hp
  intro hcore
  rw [hp,(nativeInnerRadialCutoff_one_germ K hcore).self_of_nhds,one_smul]

/-- The genuine L2 remainder vanishes near the omitted knot, as required by
the separate exterior graph approximation. No support of its output is assumed. -/
theorem nativeInnerRadialL2_remainder_ae_zero (K : Representative) (nu : ℝ) (u : H K nu) :
    ∀ᵐ p ∂patchedConeMeasure K nu,
      p ∈ complementTubeBall K (nativeInnerCutoffCoreRadius K) →
        (u - nativeInnerRadialL2 K nu u : H K nu) p = 0 := by
  filter_upwards [Lp.coeFn_sub u (nativeInnerRadialL2 K nu u),nativeInnerRadialL2_ae_core K nu u] with p hs hc
  intro hp
  rw [hs,Pi.sub_apply,hc hp,sub_self]

end KnotHolonomy.Dots.Development.FixedConeBridge
