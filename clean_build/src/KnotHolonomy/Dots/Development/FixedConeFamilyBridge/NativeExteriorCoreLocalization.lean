import KnotHolonomy.Dots.Development.FixedConeFamilyBridge.NativeExteriorNormalization
import KnotHolonomy.Dots.Development.FixedConeFamilyBridge.NativeExteriorCompactAssembly
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeExteriorPlateauSupport

/-!
# Exact bounded localization of the genuine native compact core

The local L² map is the actual original exterior coordinate transport,
followed by the actual frozen linear pullback and the constructed scalar
cutoff.  Its value on every genuine compact native field is exactly the
corresponding compact Schwartz field.  Both the original measure density and
the general linear-change determinant are retained in the bounded maps.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff SchwartzMap InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.Dots.Development.FixedConeFamilyBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubularNeighborhood
open SphereIntegration GaugeGeometry ManifoldConnections
open SingularAnalysis SingularAnalysis.FixedCone SU2HilbertTrace SU2OneForm SpatialHessian
open FixedConeBridge EuclideanDirac KnotHolonomy.Analysis.SU2AngularConnection

/-- Actual L² coordinate transport of any specified native representative.
The support indicator is retained literally, without a claim about arbitrary
chosen L² representatives outside the original exterior. -/
theorem nativeExteriorForwardL2_of_native_ae (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K)
    (u : H K nu) (f : Spatial → RealForm)
    (hu : u =ᵐ[patchedConeMeasure K nu] fun p => f (nativeSpatialCoordinates K z₀ p)) :
    nativeExteriorForwardL2 K hnu z₀ hR hRt u =ᵐ[volume]
      (nativeExteriorSpatialSet K z₀ R).indicator f := by
  classical
  have hcoord : nativeCoordinateL2Equiv K nu z₀ u =ᵐ[nativeCoordinateMeasure K nu z₀]
      fun x => f (nativeSpatialToCoordinate.symm x) := by
    have h := nativeCoordinateL2Equiv_symm_ae K nu z₀ (nativeCoordinateL2Equiv K nu z₀ u)
    rw [LinearIsometryEquiv.symm_apply_apply] at h
    have hn : (fun p => nativeCoordinateL2Equiv K nu z₀ u (complementCoordinates K z₀ p))
        =ᵐ[patchedConeMeasure K nu]
          (fun p => f (nativeSpatialToCoordinate.symm (complementCoordinates K z₀ p))) :=
      h.symm.trans hu
    have hi : nativeCoordinateL2Equiv K nu z₀ u =ᵐ[
        Measure.map (complementCoordinates K z₀) (patchedConeMeasure K nu)]
        (fun x => f (nativeSpatialToCoordinate.symm x)) :=
      (complementCoordinates_measurableEmbedding K z₀).ae_map_iff.mpr hn
    simpa only [(nativeCoordinates_measurePreserving K nu z₀).map_eq] using hi
  have hrestrict := (Measure.absolutelyContinuous_of_le_smul
    (nativeExteriorCoordinateMeasure_forward_bound K hnu z₀ hR hRt)).ae_eq hcoord
  have hi := (ae_eq_restrict_iff_indicator_ae_eq
    (nativeExteriorCoordinateSet_isCompact K z₀ hR hRt).measurableSet).mp hrestrict
  have hc : nativeExteriorCoordinateForwardL2 K hnu z₀ hR hRt u =ᵐ[volume]
      (nativeExteriorCoordinateSet K z₀ R).indicator
        (fun x => f (nativeSpatialToCoordinate.symm x)) :=
    (measureIndicatorL2_ae volume (nativeCoordinateMeasure K nu z₀)
      (nativeExteriorCoordinateSet_isCompact K z₀ hR hRt).measurableSet ENNReal.ofReal_ne_top
      (nativeExteriorCoordinateMeasure_forward_bound K hnu z₀ hR hRt)
      (nativeCoordinateL2Equiv K nu z₀ u)).trans hi
  have hp := (Lp.coeFn_compMeasurePreserving
    (nativeExteriorCoordinateForwardL2 K hnu z₀ hR hRt u)
    nativeSpatialToCoordinate_measurePreserving).trans
      (nativeSpatialToCoordinate_measurePreserving.quasiMeasurePreserving.ae_eq_comp hc)
  refine hp.trans (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ nativeExteriorSpatialSet K z₀ R
  · change nativeSpatialToCoordinate x ∈ nativeExteriorCoordinateSet K z₀ R at hx
    simp only [Function.comp_apply, indicator_of_mem hx,
      indicator_of_mem (show x ∈ nativeExteriorSpatialSet K z₀ R from hx),
      ContinuousLinearEquiv.symm_apply_apply]
  · change nativeSpatialToCoordinate x ∉ nativeExteriorCoordinateSet K z₀ R at hx
    simp only [Function.comp_apply, indicator_of_notMem hx,
      indicator_of_notMem (show x ∉ nativeExteriorSpatialSet K z₀ R from hx)]

/-- Actual native-to-local L² map used for exterior first regularity. -/
def nativeExteriorLocalizedValue (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K)
    (p₀ : Complement K) (eta : 𝓢(Spatial,ℝ)) : H K nu →L[ℝ] RealSpatialL2 :=
  (spatialRealScalarProduct eta).comp ((spatialLinearPullback
    (nativeFrozenSpatialChange K hnu.ne' z₀ p₀)).comp
      (nativeExteriorForwardL2 K hnu.ne' z₀
        (nativeExteriorOuterRadius_pos K z₀ hR hRt)
        (nativeExteriorOuterRadius_le_tube K z₀ hR hRt)))

/-- The genuine localized compact Schwartz field attached to an original
compact core element in the frozen coordinates. -/
def nativeExteriorLocalizedSchwartz (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (p₀ : Complement K) (eta : 𝓢(Spatial,ℝ))
    (u : compactSmoothCore K nu z₀) : 𝓢(Spatial,RealForm) :=
  SchwartzMap.pairing (ContinuousLinearMap.lsmul ℝ ℝ) eta
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
      (nativeFrozenSpatialChange K hnu z₀ p₀) (nativeCompactCoordinateSchwartz K hnu z₀ u))

@[simp] theorem nativeExteriorLocalizedSchwartz_apply (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle) (p₀ : Complement K) (eta : 𝓢(Spatial,ℝ))
    (u : compactSmoothCore K nu z₀) (x : Spatial) :
    nativeExteriorLocalizedSchwartz K hnu z₀ p₀ eta u x =
      eta x • nativeCompactCoordinateSchwartz K hnu z₀ u
        (nativeFrozenSpatialChange K hnu z₀ p₀ x) := rfl

theorem nativeExteriorLocalizedSchwartz_hasCompactSupport (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle) (p₀ : Complement K) (eta : 𝓢(Spatial,ℝ))
    (heta : HasCompactSupport (eta : Spatial → ℝ)) (u : compactSmoothCore K nu z₀) :
    HasCompactSupport (nativeExteriorLocalizedSchwartz K hnu z₀ p₀ eta u : Spatial → RealForm) :=
  heta.smul_right

/-- The actual bounded localization and the actual compact Schwartz field
agree on every genuine native compact-core input. -/
theorem nativeExteriorLocalizedValue_core (K : Representative) {nu : ℝ}
    (hnu : 0 < nu) (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K)
    (p₀ : Complement K) (eta : 𝓢(Spatial,ℝ))
    (hs : ∀ x ∈ tsupport eta, nativeFrozenSpatialChange K hnu.ne' z₀ p₀ x ∈
      tsupport (nativeExteriorOperatorPlateau K z₀ hR hRt))
    (u : compactSmoothCore K nu z₀) :
    nativeExteriorLocalizedValue K hnu z₀ hR hRt p₀ eta (compactCoreToH K z₀ hnu u) =
      (nativeExteriorLocalizedSchwartz K hnu.ne' z₀ p₀ eta u).toLp 2 volume := by
  classical
  let e := nativeFrozenSpatialChange K hnu.ne' z₀ p₀
  let F := nativeExteriorForwardL2 K hnu.ne' z₀
    (nativeExteriorOuterRadius_pos K z₀ hR hRt)
    (nativeExteriorOuterRadius_le_tube K z₀ hR hRt)
  have hf := nativeExteriorForwardL2_of_native_ae K hnu.ne' z₀
    (nativeExteriorOuterRadius_pos K z₀ hR hRt)
    (nativeExteriorOuterRadius_le_tube K z₀ hR hRt)
    (compactCoreToH K z₀ hnu u) (nativeCompactCoordinateSchwartz K hnu.ne' z₀ u)
    (nativeCompactCoordinateSchwartz_coreToH_ae K hnu z₀ u)
  apply Lp.ext
  filter_upwards [spatialRealScalarProduct_ae eta
      (spatialLinearPullback e (F (compactCoreToH K z₀ hnu u))),
    spatialLinearPullback_ae e (F (compactCoreToH K z₀ hnu u)),
    (spatialLinear_quasiMeasurePreserving e).ae_eq_comp hf,
    (nativeExteriorLocalizedSchwartz K hnu.ne' z₀ p₀ eta u).coeFn_toLp 2 volume]
      with x h1 h2 h3 h4
  change (spatialRealScalarProduct eta (spatialLinearPullback e
    (F (compactCoreToH K z₀ hnu u)))) x = _
  simp only [Function.comp_apply] at h3
  change F (compactCoreToH K z₀ hnu u) (e x) = _ at h3
  rw [h1, h2, h3, h4, nativeExteriorLocalizedSchwartz_apply]
  by_cases hz : eta x = 0
  · rw [hz, zero_smul, zero_smul]
  · have hx := nativeExteriorOperatorPlateau_tsupport_outer K z₀ hR hRt
      (hs x (subset_tsupport eta (show x ∈ support eta from hz)))
    change e x ∈ nativeExteriorSpatialSet K z₀ (nativeExteriorOuterRadius K z₀ hR hRt) at hx
    rw [indicator_of_mem hx]

end KnotHolonomy.Dots.Development.FixedConeFamilyBridge
