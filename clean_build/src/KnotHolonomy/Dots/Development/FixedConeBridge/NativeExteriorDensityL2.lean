import KnotHolonomy.Dots.Development.FixedConeBridge.NativeExteriorL2Return
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeCoordinateBochner

/-! Genuine bounded density and reciprocal-density coordinate maps. The
weights are actual compact smooth native density extensions. Every cutoff
factor is retained; on the genuine exterior input their composition is exact. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold MeasureTheory
open scoped Manifold ContDiff ENNReal SchwartzMap

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubularNeighborhood
open SingularAnalysis SingularAnalysis.FixedCone SU2OneForm SpatialHessian
open SphereIntegration ReferenceConnection

def nativeExteriorDensityWeight (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K) : 𝓢(Spatial,ℝ) :=
  nativeExteriorSpatialCoefficient K z₀ hR hRt (nativeConeCoordinateDensity K nu z₀)
    (nativeConeCoordinateDensity_contMDiff K hnu z₀)

def nativeExteriorInverseDensityWeight (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K) : 𝓢(Spatial,ℝ) :=
  nativeExteriorSpatialCoefficient K z₀ hR hRt (fun p => (nativeConeCoordinateDensity K nu z₀ p)⁻¹)
    (nativeConeCoordinateDensity_inv_contMDiff K hnu z₀)

theorem nativeExteriorDensityWeight_apply (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K) (p : Complement K) :
    nativeExteriorDensityWeight K hnu z₀ hR hRt (nativeSpatialCoordinates K z₀ p) =
      nativeExteriorPlateau K z₀ hR hRt p * nativeConeCoordinateDensity K nu z₀ p := by
  rw [nativeExteriorDensityWeight, nativeExteriorSpatialCoefficient_apply,
    nativeSpatialCoordinates, ContinuousLinearEquiv.apply_symm_apply,
    nativeExteriorCoordinateCoefficient_apply, smul_eq_mul]

theorem nativeExteriorInverseDensityWeight_apply (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K) (p : Complement K) :
    nativeExteriorInverseDensityWeight K hnu z₀ hR hRt (nativeSpatialCoordinates K z₀ p) =
      nativeExteriorPlateau K z₀ hR hRt p * (nativeConeCoordinateDensity K nu z₀ p)⁻¹ := by
  rw [nativeExteriorInverseDensityWeight, nativeExteriorSpatialCoefficient_apply,
    nativeSpatialCoordinates, ContinuousLinearEquiv.apply_symm_apply,
    nativeExteriorCoordinateCoefficient_apply, smul_eq_mul]

/-- Actual weighted exterior input U=rho*u, with the constructed cutoff kept
in the definition away from the original exterior support. -/
def nativeExteriorWeightedForwardL2 (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K) :
    H K nu →L[ℝ] RealSpatialL2 :=
  (spatialRealScalarProduct (nativeExteriorDensityWeight K hnu z₀ hR hRt)).comp
    (nativeExteriorForwardL2 K hnu z₀ hR hRt)

/-- Actual bounded reciprocal-density return into the unchanged original H. -/
def nativeExteriorWeightedReturnL2 (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K) :
    RealSpatialL2 →L[ℝ] H K nu :=
  (nativeExteriorReturnL2 K hnu z₀ hR hRt).comp
    (spatialRealScalarProduct (nativeExteriorInverseDensityWeight K hnu z₀ hR hRt))

theorem nativeExteriorWeightedForwardL2_ae (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K) (u : H K nu) :
    nativeExteriorWeightedForwardL2 K hnu z₀ hR hRt u =ᵐ[volume]
      (fun x => nativeExteriorDensityWeight K hnu z₀ hR hRt x •
        nativeExteriorCoordinateRepresentative K nu z₀ R u (nativeSpatialToCoordinate x)) := by
  filter_upwards [spatialRealScalarProduct_ae (nativeExteriorDensityWeight K hnu z₀ hR hRt)
    (nativeExteriorForwardL2 K hnu z₀ hR hRt u),
    nativeExteriorForwardL2_ae K hnu z₀ hR hRt u] with x hm hf
  exact hm.trans (congrArg (fun v : RealForm => nativeExteriorDensityWeight K hnu z₀ hR hRt x • v) hf)

theorem nativeExteriorWeightedReturnL2_ae (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K) (U : RealSpatialL2) :
    nativeExteriorWeightedReturnL2 K hnu z₀ hR hRt U =ᵐ[patchedConeMeasure K nu]
      (fun p => nativeExteriorPlateau K z₀ hR hRt p •
        (nativeExteriorInverseDensityWeight K hnu z₀ hR hRt (nativeSpatialCoordinates K z₀ p) •
          U (nativeSpatialCoordinates K z₀ p))) := by
  have hm := nativeSpatialCoordinates_ae_comp K nu z₀
    (spatialRealScalarProduct_ae (nativeExteriorInverseDensityWeight K hnu z₀ hR hRt) U)
  filter_upwards [nativeExteriorReturnL2_ae K hnu z₀ hR hRt
    (spatialRealScalarProduct (nativeExteriorInverseDensityWeight K hnu z₀ hR hRt) U), hm]
      with p hr hm
  exact hr.trans (congrArg (fun v : RealForm => nativeExteriorPlateau K z₀ hR hRt p • v) hm)

/-- Density transport and its actual reciprocal recover every genuine exterior
input exactly. All cancellation uses the derived positive original density. -/
theorem nativeExteriorWeightedReturnL2_forward (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K) (u : H K nu)
    (hu : ∀ᵐ p ∂patchedConeMeasure K nu, p ∈ complementTubeBall K R → u p = 0) :
    nativeExteriorWeightedReturnL2 K hnu z₀ hR hRt
      (nativeExteriorWeightedForwardL2 K hnu z₀ hR hRt u) = u := by
  apply Lp.ext
  have hf := nativeSpatialCoordinates_ae_comp K nu z₀
    (nativeExteriorWeightedForwardL2_ae K hnu z₀ hR hRt u)
  filter_upwards [nativeExteriorWeightedReturnL2_ae K hnu z₀ hR hRt
    (nativeExteriorWeightedForwardL2 K hnu z₀ hR hRt u), hf, hu] with p hr hf hu
  have hs : nativeSpatialToCoordinate (nativeSpatialCoordinates K z₀ p) =
      complementCoordinates K z₀ p := nativeSpatialToCoordinate.apply_symm_apply _
  simp only [hs,nativeExteriorCoordinateRepresentative_apply] at hf
  rw [hr,hf,nativeExteriorDensityWeight_apply,nativeExteriorInverseDensityWeight_apply]
  by_cases hp : p ∈ complementTubeBall K R
  · simp only [nativeExteriorRepresentative, indicator_of_notMem (show p ∉ (complementTubeBall K R)ᶜ by simpa using hp),
      smul_zero,hu hp]
  · rw [nativeExteriorRepresentative, indicator_of_mem (show p ∈ (complementTubeBall K R)ᶜ from hp),
      (nativeExteriorPlateau_one_germ K z₀ hR hRt p hp).eq_of_nhds]
    simp only [one_mul,one_smul,smul_smul,
      inv_mul_cancel₀ (nativeConeCoordinateDensity_pos K hnu z₀ p).ne',one_smul]

theorem nativeExteriorWeightedReturnL2_graph_tendsto (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K)
    {ι : Type*} {l : Filter ι} {f : ι → RealSpatialL2 × RealSpatialL2} {w : RealSpatialL2 × RealSpatialL2}
    (hf : Tendsto f l (𝓝 w)) :
    Tendsto (fun j => (nativeExteriorWeightedReturnL2 K hnu z₀ hR hRt (f j).1,
      nativeExteriorWeightedReturnL2 K hnu z₀ hR hRt (f j).2)) l
      (𝓝 (nativeExteriorWeightedReturnL2 K hnu z₀ hR hRt w.1,
        nativeExteriorWeightedReturnL2 K hnu z₀ hR hRt w.2)) := by
  have hc : Continuous (fun v : RealSpatialL2 × RealSpatialL2 =>
      (nativeExteriorWeightedReturnL2 K hnu z₀ hR hRt v.1,
        nativeExteriorWeightedReturnL2 K hnu z₀ hR hRt v.2)) := by fun_prop
  exact (hc.tendsto w).comp hf

private theorem nativeExteriorPlateau_norm_le_one (K : Representative) (z₀ : Circle)
    {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K) (p : Complement K) :
    ‖nativeExteriorPlateau K z₀ hR hRt p‖ ≤ 1 := by
  have h := nativeExteriorCoordinateCutoff_bounds K z₀ hR hRt (complementCoordinates K z₀ p)
  change ‖nativeExteriorCoordinateCutoff K z₀ hR hRt (complementCoordinates K z₀ p)‖ ≤ 1
  rw [Real.norm_eq_abs,abs_of_nonneg h.1]
  exact h.2

/-- Smooth actual native plateau localization of arbitrary original H output. -/
def nativeExteriorPlateauL2 (K : Representative) (nu : ℝ) (z₀ : Circle)
    {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K) : H K nu →L[ℝ] H K nu :=
  realScalarL2 (patchedConeMeasure K nu) (nativeExteriorPlateau K z₀ hR hRt)
    (nativeExteriorPlateau_contMDiff K z₀ hR hRt).continuous.aestronglyMeasurable 1
    (Eventually.of_forall (nativeExteriorPlateau_norm_le_one K z₀ hR hRt))

theorem nativeExteriorPlateauL2_ae (K : Representative) (nu : ℝ) (z₀ : Circle)
    {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K) (u : H K nu) :
    nativeExteriorPlateauL2 K nu z₀ hR hRt u =ᵐ[patchedConeMeasure K nu]
      (fun p => nativeExteriorPlateau K z₀ hR hRt p • u p) :=
  realScalarL2_ae (patchedConeMeasure K nu) (nativeExteriorPlateau K z₀ hR hRt)
    (nativeExteriorPlateau_contMDiff K z₀ hR hRt).continuous.aestronglyMeasurable 1
    (Eventually.of_forall (nativeExteriorPlateau_norm_le_one K z₀ hR hRt)) u

end KnotHolonomy.Dots.Development.FixedConeBridge
