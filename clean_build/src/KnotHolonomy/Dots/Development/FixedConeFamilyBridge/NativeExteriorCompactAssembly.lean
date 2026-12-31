import KnotHolonomy.Dots.Development.FixedConeFamilyBridge.SpatialLinearCompactLocalization
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeExteriorNestedL2

/-!
# Actual exterior support and bounded assembly from smaller-radius locals

The target forward map uses its genuine hard exterior indicator.  The local
H¹ supplier may use a smaller-radius forward map, where the local cutoff is
smoothly supported inside the true exterior.  We return each local compact
map through its inverse frozen coordinates and only then apply the bounded
target indicator.  This avoids any H¹ assertion across the target indicator
boundary.  The final local compactness hypotheses remain to be discharged by
the separately constructed native exterior first-regularity supplier.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000

open Set Function Filter Topology Manifold MeasureTheory
open scoped Manifold ContDiff BoundedContinuousFunction SchwartzMap ENNReal

namespace KnotHolonomy.Dots.Development.FixedConeFamilyBridge

open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development
open SingularAnalysis SingularAnalysis.FixedCone FixedConeBridge
open SphereIntegration ReferenceConnection SU2OneForm SpatialHessian

/-- The fixed compact support of the actual spatial exterior representative. -/
def nativeExteriorSpatialSet (K : Representative) (z₀ : Circle) (R : ℝ) : Set Spatial :=
  nativeSpatialToCoordinate ⁻¹' nativeExteriorCoordinateSet K z₀ R

theorem nativeExteriorSpatialSet_isCompact (K : Representative) (z₀ : Circle)
    {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K) :
    IsCompact (nativeExteriorSpatialSet K z₀ R) :=
  nativeSpatialToCoordinate.toHomeomorph.isCompact_preimage.mpr
    (nativeExteriorCoordinateSet_isCompact K z₀ hR hRt)

theorem nativeExteriorSpatialSet_antitone (K : Representative) (z₀ : Circle)
    {r R : ℝ} (hrR : r ≤ R) (hRt : R ≤ tubeRadius K) :
    nativeExteriorSpatialSet K z₀ R ⊆ nativeExteriorSpatialSet K z₀ r :=
  preimage_mono (image_mono (compl_subset_compl.mpr (nativeComplementTubeBall_mono K hrR hRt)))

theorem nativeExteriorForwardL2_fixed_support (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K)
    (u : H K nu) :
    ∀ᵐ x : Spatial ∂volume, x ∉ nativeExteriorSpatialSet K z₀ R →
      nativeExteriorForwardL2 K hnu z₀ hR hRt u x = 0 := by
  filter_upwards [nativeExteriorForwardL2_ae K hnu z₀ hR hRt u] with x hx
  intro hxs
  rw [hx]
  apply notMem_support.mp
  intro hnonzero
  exact hxs (nativeExteriorCoordinateRepresentative_tsupport K nu z₀ hR hRt u
    (subset_tsupport _ hnonzero))

/-- The actual bounded target exterior indicator on unchanged Euclidean L². -/
def nativeExteriorSpatialIndicator (K : Representative) (z₀ : Circle)
    {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K) :
    RealSpatialL2 →L[ℝ] RealSpatialL2 :=
  measureIndicatorL2 volume volume (c := (1 : ℝ≥0∞))
    (nativeExteriorSpatialSet_isCompact K z₀ hR hRt).measurableSet
    (by norm_num : (1 : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞))
    (by simpa only [one_smul] using (Measure.restrict_le_self
      (μ := (volume : Measure Spatial)) (s := nativeExteriorSpatialSet K z₀ R)))

theorem nativeExteriorSpatialIndicator_ae (K : Representative) (z₀ : Circle)
    {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K) (u : RealSpatialL2) :
    nativeExteriorSpatialIndicator K z₀ hR hRt u =ᵐ[volume]
      (nativeExteriorSpatialSet K z₀ R).indicator u :=
  measureIndicatorL2_ae volume volume (c := (1 : ℝ≥0∞))
    (nativeExteriorSpatialSet_isCompact K z₀ hR hRt).measurableSet
    (by norm_num : (1 : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞))
    (by simpa only [one_smul] using (Measure.restrict_le_self
      (μ := (volume : Measure Spatial)) (s := nativeExteriorSpatialSet K z₀ R))) u

/-- Scalar localizations commute exactly with the actual target indicator. -/
theorem nativeExteriorSpatialIndicator_scalar (K : Representative) (z₀ : Circle)
    {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K) (c : Spatial →ᵇ ℝ) :
    (nativeExteriorSpatialIndicator K z₀ hR hRt).comp (spatialRealBoundedScalar c) =
      (spatialRealBoundedScalar c).comp (nativeExteriorSpatialIndicator K z₀ hR hRt) := by
  ext u : 1
  apply Lp.ext
  filter_upwards [nativeExteriorSpatialIndicator_ae K z₀ hR hRt (spatialRealBoundedScalar c u),
    spatialRealBoundedScalar_ae c (nativeExteriorSpatialIndicator K z₀ hR hRt u),
    spatialRealBoundedScalar_ae c u, nativeExteriorSpatialIndicator_ae K z₀ hR hRt u]
    with x hi hs hsu hiu
  change nativeExteriorSpatialIndicator K z₀ hR hRt (spatialRealBoundedScalar c u) x =
    spatialRealBoundedScalar c (nativeExteriorSpatialIndicator K z₀ hR hRt u) x
  rw [hi, hs, hiu]
  by_cases hx : x ∈ nativeExteriorSpatialSet K z₀ R
  · simp only [indicator_of_mem hx, hsu]
  · simp only [indicator_of_notMem hx, smul_zero]

/-- Exact factorization of the smaller target exterior through the larger
actual exterior input and its bounded target indicator. -/
theorem nativeExteriorSpatialIndicator_forward (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle) {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    (hrR : r ≤ R) (hRt : R ≤ tubeRadius K) :
    (nativeExteriorSpatialIndicator K z₀ hR hRt).comp
      (nativeExteriorForwardL2 K hnu z₀ hr (hrR.trans hRt)) =
      nativeExteriorForwardL2 K hnu z₀ hR hRt := by
  ext u : 1
  apply Lp.ext
  filter_upwards [nativeExteriorSpatialIndicator_ae K z₀ hR hRt
      (nativeExteriorForwardL2 K hnu z₀ hr (hrR.trans hRt) u),
    nativeExteriorForwardL2_ae K hnu z₀ hr (hrR.trans hRt) u,
    nativeExteriorForwardL2_ae K hnu z₀ hR hRt u] with x hi hrx hRx
  change nativeExteriorSpatialIndicator K z₀ hR hRt
    (nativeExteriorForwardL2 K hnu z₀ hr (hrR.trans hRt) u) x =
    nativeExteriorForwardL2 K hnu z₀ hR hRt u x
  rw [hi, hRx, nativeExteriorCoordinateRepresentative_indicator K nu z₀ hR hRt]
  by_cases hx : x ∈ nativeExteriorSpatialSet K z₀ R
  · have hxr := nativeExteriorSpatialSet_antitone K z₀ hrR hRt hx
    have hxC : nativeSpatialToCoordinate x ∈ nativeExteriorCoordinateSet K z₀ R := hx
    have hxrC : nativeSpatialToCoordinate x ∈ nativeExteriorCoordinateSet K z₀ r := hxr
    rw [indicator_of_mem hx, hrx,
      nativeExteriorCoordinateRepresentative_indicator K nu z₀ hr (hrR.trans hRt),
      indicator_of_mem hxrC, indicator_of_mem hxC]
  · have hxC : nativeSpatialToCoordinate x ∉ nativeExteriorCoordinateSet K z₀ R := hx
    rw [indicator_of_notMem hx, indicator_of_notMem hxC]

/-- Actual exterior assembly from localized smaller-radius maps.  All
support and coordinate-return identifications are proved here; the local
compactness premises are supplied by native first regularity and Rellich. -/
theorem nativeExteriorForward_compact_of_local_outer
    {D : Type*} [SeminormedAddCommGroup D] [NormedSpace ℝ D]
    (K : Representative) {nu : ℝ} (hnu : nu ≠ 0) (z₀ : Circle)
    {r R : ℝ} (hr : 0 < r) (hR : 0 < R) (hrR : r ≤ R) (hRt : R ≤ tubeRadius K)
    (V : D →L[ℝ] H K nu)
    (e : nativeExteriorSpatialSet K z₀ R → Spatial ≃L[ℝ] Spatial)
    (phi : nativeExteriorSpatialSet K z₀ R → 𝓢(Spatial, ℝ))
    (hcone : ∀ p : nativeExteriorSpatialSet K z₀ R,
      ∀ᶠ y : Spatial in 𝓝 ((e p).symm p), phi p y = 1)
    (hlocal : ∀ p : nativeExteriorSpatialSet K z₀ R,
      IsCompactOperator ((spatialRealScalarProduct (phi p)).comp
        ((spatialLinearPullback (e p)).comp
          ((nativeExteriorForwardL2 K hnu z₀ hr (hrR.trans hRt)).comp V)))) :
    IsCompactOperator ((nativeExteriorForwardL2 K hnu z₀ hR hRt).comp V) := by
  let Y := (nativeExteriorForwardL2 K hnu z₀ hR hRt).comp V
  let Z := (nativeExteriorForwardL2 K hnu z₀ hr (hrR.trans hRt)).comp V
  let I := nativeExteriorSpatialIndicator K z₀ hR hRt
  have hIZ : I.comp Z = Y := by
    dsimp only [I, Z, Y]
    rw [← ContinuousLinearMap.comp_assoc,
      nativeExteriorSpatialIndicator_forward K hnu z₀ hr hR hrR hRt]
  apply spatialCompact_of_local_cutoffs Y (nativeExteriorSpatialSet K z₀ R)
    (nativeExteriorSpatialSet_isCompact K z₀ hR hRt)
    (fun u => nativeExteriorForwardL2_fixed_support K hnu z₀ hR hRt (V u))
    (fun p => spatialLinearReturnedCutoff (e p) (phi p))
  · intro p
    exact ((e p).symm.continuous.tendsto (p : Spatial)).eventually (hcone p)
  · intro p
    have hc := spatialLinearReturnedCutoff_isCompact Z (e p) (phi p) (hlocal p)
    have hcomp : IsCompactOperator (I.comp
        ((spatialRealBoundedScalar (spatialLinearReturnedCutoff (e p) (phi p))).comp Z)) :=
      hc.clm_comp I
    have hid : I.comp
        ((spatialRealBoundedScalar (spatialLinearReturnedCutoff (e p) (phi p))).comp Z) =
        (spatialRealBoundedScalar (spatialLinearReturnedCutoff (e p) (phi p))).comp Y := by
      rw [← hIZ, ← ContinuousLinearMap.comp_assoc,
        nativeExteriorSpatialIndicator_scalar, ContinuousLinearMap.comp_assoc]
    rwa [hid] at hcomp

end KnotHolonomy.Dots.Development.FixedConeFamilyBridge
