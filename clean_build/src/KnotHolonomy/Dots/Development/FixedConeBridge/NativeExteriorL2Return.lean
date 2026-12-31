import KnotHolonomy.Dots.Development.FixedConeBridge.NativeExteriorL2Transport

/-! Genuine bounded return from unweighted Spatial L2 to the unchanged native
H carrier. The actual constructed cutoff is retained. The composition recovers
every original input whose value vanishes in the fixed core tube. -/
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

private theorem exteriorCoordinateCutoff_norm (K : Representative) (z₀ : Circle) {R : ℝ}
    (hR : 0 < R) (hRt : R ≤ tubeRadius K) (x : R3) :
    ‖nativeExteriorCoordinateCutoff K z₀ hR hRt x‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (nativeExteriorCoordinateCutoff_bounds K z₀ hR hRt x).1]
  exact (nativeExteriorCoordinateCutoff_bounds K z₀ hR hRt x).2

private def exteriorWeightedScalar (K : Representative) (nu : ℝ) (z₀ : Circle) {R : ℝ}
    (hR : 0 < R) (hRt : R ≤ tubeRadius K) :
    NativeCoordinateL2 K nu z₀ →L[ℝ] NativeCoordinateL2 K nu z₀ :=
  realScalarL2 (nativeCoordinateMeasure K nu z₀) (nativeExteriorCoordinateCutoff K z₀ hR hRt)
    (nativeExteriorCoordinateCutoff K z₀ hR hRt).continuous.aestronglyMeasurable
    1 (Eventually.of_forall (exteriorCoordinateCutoff_norm K z₀ hR hRt))

private theorem exteriorWeightedScalar_ae (K : Representative) (nu : ℝ) (z₀ : Circle) {R : ℝ}
    (hR : 0 < R) (hRt : R ≤ tubeRadius K) (U : NativeCoordinateL2 K nu z₀) :
    exteriorWeightedScalar K nu z₀ hR hRt U =ᵐ[nativeCoordinateMeasure K nu z₀]
      (fun x => nativeExteriorCoordinateCutoff K z₀ hR hRt x • U x) :=
  realScalarL2_ae (nativeCoordinateMeasure K nu z₀) (nativeExteriorCoordinateCutoff K z₀ hR hRt)
    (nativeExteriorCoordinateCutoff K z₀ hR hRt).continuous.aestronglyMeasurable
    1 (Eventually.of_forall (exteriorCoordinateCutoff_norm K z₀ hR hRt)) U

private theorem exteriorWeightedScalar_norm_le (K : Representative) (nu : ℝ) (z₀ : Circle) {R : ℝ}
    (hR : 0 < R) (hRt : R ≤ tubeRadius K) (U : NativeCoordinateL2 K nu z₀) :
    ‖exteriorWeightedScalar K nu z₀ hR hRt U‖ ≤ ‖U‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [exteriorWeightedScalar_ae K nu z₀ hR hRt U] with x hx
  rw [hx,norm_smul]
  exact (mul_le_mul_of_nonneg_right (exteriorCoordinateCutoff_norm K z₀ hR hRt x)
    (norm_nonneg (U x))).trans_eq (one_mul _)

/-- Return in genuine coordinates, using the proved upper density bound and
the actual smooth cutoff. No input support condition is required. -/
def nativeExteriorCoordinateReturnL2 (K : Representative) {nu : ℝ} (hnu : nu ≠ 0) (z₀ : Circle)
    {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K) :
    Lp RealForm 2 (volume : Measure R3) →L[ℝ] NativeCoordinateL2 K nu z₀ :=
  (exteriorWeightedScalar K nu z₀ hR hRt).comp
    (measureIndicatorL2 (nativeCoordinateMeasure K nu z₀) volume
      (isClosed_tsupport _).measurableSet ENNReal.ofReal_ne_top
      (nativeExteriorCoordinateMeasure_return_bound K hnu z₀ hR hRt))

theorem nativeExteriorCoordinateReturnL2_ae (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K)
    (U : Lp RealForm 2 (volume : Measure R3)) :
    nativeExteriorCoordinateReturnL2 K hnu z₀ hR hRt U =ᵐ[nativeCoordinateMeasure K nu z₀]
      (fun x => nativeExteriorCoordinateCutoff K z₀ hR hRt x • U x) := by
  have hm := measureIndicatorL2_ae (nativeCoordinateMeasure K nu z₀) volume
    (isClosed_tsupport _).measurableSet ENNReal.ofReal_ne_top
    (nativeExteriorCoordinateMeasure_return_bound K hnu z₀ hR hRt) U
  have hs := exteriorWeightedScalar_ae K nu z₀ hR hRt
    (measureIndicatorL2 (nativeCoordinateMeasure K nu z₀) volume
      (isClosed_tsupport _).measurableSet ENNReal.ofReal_ne_top
      (nativeExteriorCoordinateMeasure_return_bound K hnu z₀ hR hRt) U)
  filter_upwards [hs,hm] with x hs hm
  change (exteriorWeightedScalar K nu z₀ hR hRt
    (measureIndicatorL2 (nativeCoordinateMeasure K nu z₀) volume
      (isClosed_tsupport _).measurableSet ENNReal.ofReal_ne_top
      (nativeExteriorCoordinateMeasure_return_bound K hnu z₀ hR hRt) U)) x = _
  rw [hs,hm]
  by_cases hx : x ∈ tsupport (nativeExteriorCoordinateCutoff K z₀ hR hRt)
  · rw [indicator_of_mem hx]
  · have hz : nativeExteriorCoordinateCutoff K z₀ hR hRt x = 0 :=
      notMem_support.mp (fun h => hx (subset_tsupport _ h))
    rw [hz,zero_smul,zero_smul]

theorem nativeExteriorCoordinateReturnL2_norm_le (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K)
    (U : Lp RealForm 2 (volume : Measure R3)) :
    ‖nativeExteriorCoordinateReturnL2 K hnu z₀ hR hRt U‖ ≤
      Real.sqrt (nativeExteriorDensityConstant K hnu z₀ hR hRt) * ‖U‖ := by
  have h := measureIndicatorL2_apply_norm_le (nativeCoordinateMeasure K nu z₀) volume
    (isClosed_tsupport _).measurableSet ENNReal.ofReal_ne_top
    (nativeExteriorCoordinateMeasure_return_bound K hnu z₀ hR hRt) U
  have he : (ENNReal.ofReal (nativeExteriorDensityConstant K hnu z₀ hR hRt)).toReal ^
      (1 / (2 : ℝ≥0∞)).toReal = Real.sqrt (nativeExteriorDensityConstant K hnu z₀ hR hRt) := by
    rw [ENNReal.toReal_ofReal (zero_le_one.trans (nativeExteriorDensityConstant_ge_one K hnu z₀ hR hRt)),
      Real.sqrt_eq_rpow]
    norm_num
  rw [he] at h
  exact (exteriorWeightedScalar_norm_le K nu z₀ hR hRt _).trans h

/-- The genuine continuous return map to the original native H carrier. -/
def nativeExteriorReturnL2 (K : Representative) {nu : ℝ} (hnu : nu ≠ 0) (z₀ : Circle)
    {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K) : RealSpatialL2 →L[ℝ] H K nu :=
  (nativeCoordinateL2Equiv K nu z₀).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((nativeExteriorCoordinateReturnL2 K hnu z₀ hR hRt).comp
      (Lp.compMeasurePreservingₗᵢ ℝ nativeSpatialToCoordinate.symm
        nativeCoordinateToSpatial_measurePreserving).toContinuousLinearMap)

theorem nativeExteriorReturnL2_ae (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K) (U : RealSpatialL2) :
    nativeExteriorReturnL2 K hnu z₀ hR hRt U =ᵐ[patchedConeMeasure K nu]
      (fun p => nativeExteriorPlateau K z₀ hR hRt p • U (nativeSpatialCoordinates K z₀ p)) := by
  let V : Lp RealForm 2 (volume : Measure R3) :=
    Lp.compMeasurePreserving nativeSpatialToCoordinate.symm nativeCoordinateToSpatial_measurePreserving U
  have he := (nativeCoordinates_measurePreserving K nu z₀).quasiMeasurePreserving.ae_eq_comp
    ((withDensity_absolutelyContinuous volume (patchedConeCoordinateVolumeDensity K nu z₀)).ae_eq
      (Lp.coeFn_compMeasurePreserving U nativeCoordinateToSpatial_measurePreserving))
  have hr := (nativeCoordinates_measurePreserving K nu z₀).quasiMeasurePreserving.ae_eq_comp
    (nativeExteriorCoordinateReturnL2_ae K hnu z₀ hR hRt V)
  have hn := nativeCoordinateL2Equiv_symm_ae K nu z₀
    (nativeExteriorCoordinateReturnL2 K hnu z₀ hR hRt V)
  filter_upwards [hn,hr,he] with p hn hr he
  exact hn.trans (hr.trans (congrArg (fun v : RealForm => nativeExteriorPlateau K z₀ hR hRt p • v) he))

theorem nativeExteriorReturnL2_norm_le (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K) (U : RealSpatialL2) :
    ‖nativeExteriorReturnL2 K hnu z₀ hR hRt U‖ ≤
      Real.sqrt (nativeExteriorDensityConstant K hnu z₀ hR hRt) * ‖U‖ := by
  change ‖(nativeCoordinateL2Equiv K nu z₀).symm
    (nativeExteriorCoordinateReturnL2 K hnu z₀ hR hRt
      (Lp.compMeasurePreserving nativeSpatialToCoordinate.symm nativeCoordinateToSpatial_measurePreserving U))‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  simpa only [Lp.norm_compMeasurePreserving] using
    nativeExteriorCoordinateReturnL2_norm_le K hnu z₀ hR hRt
      (Lp.compMeasurePreserving nativeSpatialToCoordinate.symm nativeCoordinateToSpatial_measurePreserving U)

/-- The actual exterior representative is recovered exactly in original H.
The only input support fact is vanishing a.e. on the displayed core tube. -/
theorem nativeExteriorReturnL2_forward (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K) (u : H K nu)
    (hu : ∀ᵐ p ∂patchedConeMeasure K nu, p ∈ complementTubeBall K R → u p = 0) :
    nativeExteriorReturnL2 K hnu z₀ hR hRt (nativeExteriorForwardL2 K hnu z₀ hR hRt u) = u := by
  apply Lp.ext
  have hf := nativeSpatialCoordinates_ae_comp K nu z₀
    (nativeExteriorForwardL2_ae K hnu z₀ hR hRt u)
  filter_upwards [nativeExteriorReturnL2_ae K hnu z₀ hR hRt
    (nativeExteriorForwardL2 K hnu z₀ hR hRt u),hf,hu] with p hr hf hu
  simp only [nativeSpatialCoordinates,ContinuousLinearEquiv.apply_symm_apply,
    nativeExteriorCoordinateRepresentative_apply] at hf
  rw [hr]
  change nativeExteriorPlateau K z₀ hR hRt p •
    (nativeExteriorForwardL2 K hnu z₀ hR hRt u)
      (nativeSpatialToCoordinate.symm (complementCoordinates K z₀ p)) = u p
  rw [hf]
  by_cases hp : p ∈ complementTubeBall K R
  · rw [nativeExteriorRepresentative,indicator_of_notMem (show p ∉ (complementTubeBall K R)ᶜ by simpa using hp),
      smul_zero,hu hp]
  · rw [nativeExteriorRepresentative,indicator_of_mem (show p ∈ (complementTubeBall K R)ᶜ from hp),
      (nativeExteriorPlateau_one_germ K z₀ hR hRt p hp).eq_of_nhds,one_smul]

/-- Both actual L2 graph coordinates converge after the genuine native return. -/
theorem nativeExteriorReturnL2_graph_tendsto (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K)
    {ι : Type*} {l : Filter ι} {f : ι → RealSpatialL2 × RealSpatialL2} {w : RealSpatialL2 × RealSpatialL2}
    (hf : Tendsto f l (𝓝 w)) :
    Tendsto (fun j => (nativeExteriorReturnL2 K hnu z₀ hR hRt (f j).1,
      nativeExteriorReturnL2 K hnu z₀ hR hRt (f j).2)) l
      (𝓝 (nativeExteriorReturnL2 K hnu z₀ hR hRt w.1,nativeExteriorReturnL2 K hnu z₀ hR hRt w.2)) := by
  have hc : Continuous (fun v : RealSpatialL2 × RealSpatialL2 =>
      (nativeExteriorReturnL2 K hnu z₀ hR hRt v.1,nativeExteriorReturnL2 K hnu z₀ hR hRt v.2)) := by
    fun_prop
  exact (hc.tendsto w).comp hf

end KnotHolonomy.Dots.Development.FixedConeBridge
