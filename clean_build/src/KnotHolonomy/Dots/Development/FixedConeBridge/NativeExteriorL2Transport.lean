import KnotHolonomy.Dots.Development.FixedConeBridge.NativeCoordinateL2
import KnotHolonomy.Dots.Development.FixedConeBridge.L2MeasureIndicatorTransport

/-! Actual unweighted exterior L2 transport. Constants are derived from the
original coordinate density on the constructed compact cutoff support. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
open Set Function Filter Topology Manifold MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubularNeighborhood
open SingularAnalysis SingularAnalysis.FixedCone SU2OneForm SpatialHessian
open SphereIntegration ReferenceConnection

/-- Actual global coordinates in the Euclidean Spatial carrier. -/
def nativeSpatialCoordinates (K : Representative) (z₀ : Circle) (p : Complement K) : Spatial :=
  nativeSpatialToCoordinate.symm (complementCoordinates K z₀ p)

theorem nativeSpatialCoordinates_contMDiff (K : Representative) (z₀ : Circle) :
    ContMDiff (𝓡 3) 𝓘(ℝ,Spatial) ∞ (nativeSpatialCoordinates K z₀) :=
  nativeSpatialToCoordinate.symm.contDiff.contMDiff.comp (complementCoordinates_contMDiff K z₀)

/-- The actual global Spatial coordinates preserve null sets from Lebesgue
measure to the original native measure, by the proved density formula. -/
theorem nativeSpatialCoordinates_quasiMeasurePreserving (K : Representative) (nu : ℝ) (z₀ : Circle) :
    Measure.QuasiMeasurePreserving (nativeSpatialCoordinates K z₀) (patchedConeMeasure K nu)
      (volume : Measure Spatial) := by
  have hc : Measure.QuasiMeasurePreserving (complementCoordinates K z₀) (patchedConeMeasure K nu)
      (volume : Measure R3) :=
    (nativeCoordinates_measurePreserving K nu z₀).quasiMeasurePreserving.mono_right
      (withDensity_absolutelyContinuous (volume : Measure R3)
        (patchedConeCoordinateVolumeDensity K nu z₀))
  exact nativeCoordinateToSpatial_measurePreserving.quasiMeasurePreserving.comp hc

/-- Lebesgue a.e. equalities pull back to the actual native measure. -/
theorem nativeSpatialCoordinates_ae_comp (K : Representative) (nu : ℝ) (z₀ : Circle)
    {V : Type*} {f g : Spatial → V} (h : f =ᵐ[volume] g) :
    (fun p => f (nativeSpatialCoordinates K z₀ p)) =ᵐ[patchedConeMeasure K nu]
      (fun p => g (nativeSpatialCoordinates K z₀ p)) :=
  (nativeSpatialCoordinates_quasiMeasurePreserving K nu z₀).ae_eq_comp h

/-- One actual finite bound for both directions of exterior measure comparison. -/
def nativeExteriorDensityConstant (K : Representative) {nu : ℝ} (hnu : nu ≠ 0) (z₀ : Circle)
    {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K) : ℝ :=
  (nativeCoordinateMeasure_compact_bounds_exists K hnu z₀
    (nativeExteriorCoordinateCutoff_hasCompactSupport K z₀ hR hRt)
    (nativeExteriorCoordinateCutoff_tsupport K z₀ hR hRt)).choose

theorem nativeExteriorDensityConstant_ge_one (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K) :
    1 ≤ nativeExteriorDensityConstant K hnu z₀ hR hRt :=
  (nativeCoordinateMeasure_compact_bounds_exists K hnu z₀
    (nativeExteriorCoordinateCutoff_hasCompactSupport K z₀ hR hRt)
    (nativeExteriorCoordinateCutoff_tsupport K z₀ hR hRt)).choose_spec.1

theorem nativeExteriorCoordinateSet_subset_cutoff (K : Representative) (z₀ : Circle)
    {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K) :
    nativeExteriorCoordinateSet K z₀ R ⊆ tsupport (nativeExteriorCoordinateCutoff K z₀ hR hRt) := by
  intro x hx
  apply subset_tsupport _
  change nativeExteriorCoordinateCutoff K z₀ hR hRt x ≠ 0
  rw [(nativeExteriorCoordinateCutoff_one_germ K z₀ hR hRt x hx).eq_of_nhds]
  exact one_ne_zero

theorem nativeExteriorCoordinateMeasure_forward_bound (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K) :
    (volume : Measure R3).restrict (nativeExteriorCoordinateSet K z₀ R) ≤
      ENNReal.ofReal (nativeExteriorDensityConstant K hnu z₀ hR hRt) • nativeCoordinateMeasure K nu z₀ :=
  (Measure.restrict_mono_set volume (nativeExteriorCoordinateSet_subset_cutoff K z₀ hR hRt)).trans
    (nativeCoordinateMeasure_compact_bounds_exists K hnu z₀
      (nativeExteriorCoordinateCutoff_hasCompactSupport K z₀ hR hRt)
      (nativeExteriorCoordinateCutoff_tsupport K z₀ hR hRt)).choose_spec.2.1

theorem nativeExteriorCoordinateMeasure_return_bound (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K) :
    (nativeCoordinateMeasure K nu z₀).restrict (tsupport (nativeExteriorCoordinateCutoff K z₀ hR hRt)) ≤
      ENNReal.ofReal (nativeExteriorDensityConstant K hnu z₀ hR hRt) • (volume : Measure R3) :=
  (nativeCoordinateMeasure_compact_bounds_exists K hnu z₀
    (nativeExteriorCoordinateCutoff_hasCompactSupport K z₀ hR hRt)
    (nativeExteriorCoordinateCutoff_tsupport K z₀ hR hRt)).choose_spec.2.2

/-- Unweighted coordinate transport of the actual exterior representative. -/
def nativeExteriorCoordinateForwardL2 (K : Representative) {nu : ℝ} (hnu : nu ≠ 0) (z₀ : Circle)
    {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K) : H K nu →L[ℝ] Lp RealForm 2 (volume : Measure R3) :=
  (measureIndicatorL2 volume (nativeCoordinateMeasure K nu z₀)
    (nativeExteriorCoordinateSet_isCompact K z₀ hR hRt).measurableSet ENNReal.ofReal_ne_top
    (nativeExteriorCoordinateMeasure_forward_bound K hnu z₀ hR hRt)).comp
    (nativeCoordinateL2Equiv K nu z₀).toContinuousLinearEquiv.toContinuousLinearMap

theorem nativeExteriorCoordinateRepresentative_indicator (K : Representative) (nu : ℝ)
    (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K) (u : H K nu) (x : R3) :
    nativeExteriorCoordinateRepresentative K nu z₀ R u x =
      (nativeExteriorCoordinateSet K z₀ R).indicator (complementCoordinateExtension K z₀ u) x := by
  by_cases hx : x ∈ nativeExteriorCoordinateSet K z₀ R
  · rw [indicator_of_mem hx]
    obtain ⟨p,hp,rfl⟩ := hx
    rw [nativeExteriorCoordinateRepresentative_apply,complementCoordinateExtension_apply]
    exact indicator_of_mem hp _
  · rw [indicator_of_notMem hx]
    by_contra hz
    exact hx (nativeExteriorCoordinateRepresentative_tsupport K nu z₀ hR hRt u (subset_tsupport _ hz))

theorem nativeExteriorCoordinateForwardL2_ae (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K) (u : H K nu) :
    nativeExteriorCoordinateForwardL2 K hnu z₀ hR hRt u =ᵐ[volume]
      nativeExteriorCoordinateRepresentative K nu z₀ R u := by
  have he := (Measure.absolutelyContinuous_of_le_smul
    (nativeExteriorCoordinateMeasure_forward_bound K hnu z₀ hR hRt)).ae_eq
      (nativeCoordinateL2Equiv_ae K nu z₀ u)
  have hi := (ae_eq_restrict_iff_indicator_ae_eq
    (nativeExteriorCoordinateSet_isCompact K z₀ hR hRt).measurableSet).mp he
  have hm := measureIndicatorL2_ae volume (nativeCoordinateMeasure K nu z₀)
    (nativeExteriorCoordinateSet_isCompact K z₀ hR hRt).measurableSet ENNReal.ofReal_ne_top
    (nativeExteriorCoordinateMeasure_forward_bound K hnu z₀ hR hRt) (nativeCoordinateL2Equiv K nu z₀ u)
  exact (hm.trans hi).trans (Eventually.of_forall (fun x =>
    (nativeExteriorCoordinateRepresentative_indicator K nu z₀ hR hRt u x).symm))

private theorem twoMeasureFactor (C : ℝ) (hC : 0 ≤ C) :
    (ENNReal.ofReal C).toReal ^ (1 / (2 : ℝ≥0∞)).toReal = Real.sqrt C := by
  rw [ENNReal.toReal_ofReal hC,Real.sqrt_eq_rpow]
  norm_num

theorem nativeExteriorCoordinateForwardL2_norm_le (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K) (u : H K nu) :
    ‖nativeExteriorCoordinateForwardL2 K hnu z₀ hR hRt u‖ ≤
      Real.sqrt (nativeExteriorDensityConstant K hnu z₀ hR hRt) * ‖u‖ := by
  have h := measureIndicatorL2_apply_norm_le volume (nativeCoordinateMeasure K nu z₀)
    (nativeExteriorCoordinateSet_isCompact K z₀ hR hRt).measurableSet ENNReal.ofReal_ne_top
    (nativeExteriorCoordinateMeasure_forward_bound K hnu z₀ hR hRt) (nativeCoordinateL2Equiv K nu z₀ u)
  rw [LinearIsometryEquiv.norm_map,twoMeasureFactor _
    (zero_le_one.trans (nativeExteriorDensityConstant_ge_one K hnu z₀ hR hRt))] at h
  exact h

/-- The same actual unweighted exterior input in the Euclidean Spatial carrier. -/
def nativeExteriorForwardL2 (K : Representative) {nu : ℝ} (hnu : nu ≠ 0) (z₀ : Circle)
    {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K) : H K nu →L[ℝ] RealSpatialL2 :=
  (Lp.compMeasurePreservingₗᵢ ℝ nativeSpatialToCoordinate nativeSpatialToCoordinate_measurePreserving).toContinuousLinearMap.comp
    (nativeExteriorCoordinateForwardL2 K hnu z₀ hR hRt)

theorem nativeExteriorForwardL2_ae (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K) (u : H K nu) :
    nativeExteriorForwardL2 K hnu z₀ hR hRt u =ᵐ[volume]
      (fun x => nativeExteriorCoordinateRepresentative K nu z₀ R u (nativeSpatialToCoordinate x)) :=
  (Lp.coeFn_compMeasurePreserving (nativeExteriorCoordinateForwardL2 K hnu z₀ hR hRt u)
    nativeSpatialToCoordinate_measurePreserving).trans
      (nativeSpatialToCoordinate_measurePreserving.quasiMeasurePreserving.ae_eq_comp
        (nativeExteriorCoordinateForwardL2_ae K hnu z₀ hR hRt u))

theorem nativeExteriorForwardL2_norm_le (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K) (u : H K nu) :
    ‖nativeExteriorForwardL2 K hnu z₀ hR hRt u‖ ≤
      Real.sqrt (nativeExteriorDensityConstant K hnu z₀ hR hRt) * ‖u‖ := by
  change ‖Lp.compMeasurePreserving nativeSpatialToCoordinate nativeSpatialToCoordinate_measurePreserving
    (nativeExteriorCoordinateForwardL2 K hnu z₀ hR hRt u)‖ ≤ _
  rw [Lp.norm_compMeasurePreserving]
  exact nativeExteriorCoordinateForwardL2_norm_le K hnu z₀ hR hRt u

end KnotHolonomy.Dots.Development.FixedConeBridge
