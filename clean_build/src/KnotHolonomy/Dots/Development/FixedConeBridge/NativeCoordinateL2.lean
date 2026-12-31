import KnotHolonomy.Dots.Development.FixedConeBridge.NativeExteriorCoefficientExtension
import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeVolumeCoordinates
import KnotHolonomy.Dots.Development.SphereIntegration.ConeDivergenceGeometry

/-! The genuine global-coordinate L2 identification and compact density
comparisons for the unchanged patched cone measure. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
open Set Function Filter Topology Manifold MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open SingularAnalysis SingularAnalysis.FixedCone SU2OneForm SpatialHessian
open SphereIntegration ReferenceConnection

/-- Actual coordinate measure, with the proved sqrt(det g) density. -/
def nativeCoordinateMeasure (K : Representative) (nu : ℝ) (z₀ : Circle) : Measure R3 :=
  volume.withDensity (patchedConeCoordinateVolumeDensity K nu z₀)

abbrev NativeCoordinateL2 (K : Representative) (nu : ℝ) (z₀ : Circle) :=
  Lp RealForm 2 (nativeCoordinateMeasure K nu z₀)

theorem nativeCoordinates_measurePreserving (K : Representative) (nu : ℝ) (z₀ : Circle) :
    MeasurePreserving (complementCoordinates K z₀) (patchedConeMeasure K nu)
      (nativeCoordinateMeasure K nu z₀) :=
  ⟨(complementCoordinates_contMDiff K z₀).continuous.measurable,
    patchedConeMeasure_map_coordinates K nu z₀⟩

theorem nativeCoordinateExtension_memLp (K : Representative) (nu : ℝ) (z₀ : Circle)
    (f : Complement K → RealForm) (hf : MemLp f 2 (patchedConeMeasure K nu)) :
    MemLp (complementCoordinateExtension K z₀ f) 2 (nativeCoordinateMeasure K nu z₀) := by
  rw [← (nativeCoordinates_measurePreserving K nu z₀).map_eq]
  apply (complementCoordinates_measurableEmbedding K z₀).memLp_map_measure_iff.mpr
  simpa only [Function.comp_def,complementCoordinateExtension_apply] using hf

private def nativeCoordinatePullL2 (K : Representative) (nu : ℝ) (z₀ : Circle) :
    NativeCoordinateL2 K nu z₀ →ₗᵢ[ℝ] H K nu :=
  Lp.compMeasurePreservingₗᵢ ℝ (complementCoordinates K z₀) (nativeCoordinates_measurePreserving K nu z₀)

private theorem nativeCoordinatePullL2_extension (K : Representative) (nu : ℝ) (z₀ : Circle)
    (u : H K nu) :
    nativeCoordinatePullL2 K nu z₀
      ((nativeCoordinateExtension_memLp K nu z₀ u (Lp.memLp u)).toLp
        (complementCoordinateExtension K z₀ u)) = u := by
  apply Lp.ext
  have h := (nativeCoordinates_measurePreserving K nu z₀).quasiMeasurePreserving.ae_eq_comp
    (nativeCoordinateExtension_memLp K nu z₀ u (Lp.memLp u)).coeFn_toLp
  filter_upwards [Lp.coeFn_compMeasurePreserving
    ((nativeCoordinateExtension_memLp K nu z₀ u (Lp.memLp u)).toLp
      (complementCoordinateExtension K z₀ u)) (nativeCoordinates_measurePreserving K nu z₀),h]
      with p hp hq
  exact hp.trans (hq.trans (complementCoordinateExtension_apply K z₀ u p))

/-- The literal native H space is isometric to its actual density-weighted
coordinate L2 space, with genuine zero extension as the forward representative. -/
def nativeCoordinateL2Equiv (K : Representative) (nu : ℝ) (z₀ : Circle) :
    H K nu ≃ₗᵢ[ℝ] NativeCoordinateL2 K nu z₀ :=
  (LinearIsometryEquiv.ofSurjective (nativeCoordinatePullL2 K nu z₀)
    (fun u => ⟨_,nativeCoordinatePullL2_extension K nu z₀ u⟩)).symm

theorem nativeCoordinateL2Equiv_symm_ae (K : Representative) (nu : ℝ) (z₀ : Circle)
    (U : NativeCoordinateL2 K nu z₀) :
    (nativeCoordinateL2Equiv K nu z₀).symm U =ᵐ[patchedConeMeasure K nu]
      (fun p => U (complementCoordinates K z₀ p)) :=
  Lp.coeFn_compMeasurePreserving U (nativeCoordinates_measurePreserving K nu z₀)

theorem nativeCoordinateL2Equiv_ae (K : Representative) (nu : ℝ) (z₀ : Circle)
    (u : H K nu) :
    nativeCoordinateL2Equiv K nu z₀ u =ᵐ[nativeCoordinateMeasure K nu z₀]
      complementCoordinateExtension K z₀ u := by
  have he : nativeCoordinateL2Equiv K nu z₀ u =
      (nativeCoordinateExtension_memLp K nu z₀ u (Lp.memLp u)).toLp
        (complementCoordinateExtension K z₀ u) := by
    apply (nativeCoordinateL2Equiv K nu z₀).symm.injective
    rw [LinearIsometryEquiv.symm_apply_apply]
    exact (nativeCoordinatePullL2_extension K nu z₀ u).symm
  rw [he]
  exact MemLp.coeFn_toLp _

/-- At each genuine coordinate, the pushforward density is exactly the original
smooth positive native coordinate density. -/
theorem nativeCoordinateDensity_apply (K : Representative) (nu : ℝ) (z₀ : Circle)
    (p : Complement K) :
    patchedConeCoordinateVolumeDensity K nu z₀ (complementCoordinates K z₀ p) =
      ENNReal.ofReal (nativeConeCoordinateDensity K nu z₀ p) := by
  rw [patchedConeCoordinateVolumeDensity_eq,complementCoordinateExtension_apply,
    ← ENNReal.ofReal_mul (chartDensity_pos _).le]
  rfl

/-- Compact subsets of the actual chart have a finite, positive density bound
in both directions. The constant is obtained from the original smooth density
and its reciprocal, not supplied as an analytic hypothesis. -/
theorem nativeCoordinateDensity_compact_bounds_exists (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle) {S : Set R3} (hS : IsCompact S)
    (hSo : S ⊆ complementCoordinateOpen K z₀) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ S,
      patchedConeCoordinateVolumeDensity K nu z₀ x ≤ ENNReal.ofReal C ∧
      1 ≤ ENNReal.ofReal C * patchedConeCoordinateVolumeDensity K nu z₀ x := by
  have he : Topology.IsEmbedding (complementCoordinates K z₀) :=
    Topology.IsEmbedding.subtypeVal.comp (complementCoordinateDiffeomorph K z₀).toHomeomorph.isEmbedding
  have hSr : S ⊆ range (complementCoordinates K z₀) := by
    intro x hx
    exact ⟨(complementCoordinateDiffeomorph K z₀).symm ⟨x,hSo hx⟩,
      complementCoordinates_parametrization K z₀ ⟨x,hSo hx⟩⟩
  have hc := (he.isInducing.isCompact_preimage_iff hSr).mpr hS
  have hd := (nativeConeCoordinateDensity_contMDiff K hnu z₀).continuous
  have hi := (nativeConeCoordinateDensity_inv_contMDiff K hnu z₀).continuous
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn (hd.max hi).continuousOn
  refine ⟨max 1 C,le_max_left _ _,?_⟩
  intro x hx
  let p := (complementCoordinateDiffeomorph K z₀).symm ⟨x,hSo hx⟩
  have hp : complementCoordinates K z₀ p = x := complementCoordinates_parametrization K z₀ ⟨x,hSo hx⟩
  have hpx : p ∈ (complementCoordinates K z₀) ⁻¹' S := by simpa only [mem_preimage,hp] using hx
  have hb := (hC p hpx).trans (le_max_right 1 C)
  have hmax : max (nativeConeCoordinateDensity K nu z₀ p)
      ((nativeConeCoordinateDensity K nu z₀ p)⁻¹) ≤ max 1 C := (le_abs_self _).trans hb
  have hlow := (le_max_right (nativeConeCoordinateDensity K nu z₀ p)
    ((nativeConeCoordinateDensity K nu z₀ p)⁻¹)).trans hmax
  have hupp := (le_max_left (nativeConeCoordinateDensity K nu z₀ p)
    ((nativeConeCoordinateDensity K nu z₀ p)⁻¹)).trans hmax
  rw [← hp,nativeCoordinateDensity_apply]
  constructor
  · exact ENNReal.ofReal_le_ofReal hupp
  · have hmul : (1 : ℝ) ≤ max 1 C * nativeConeCoordinateDensity K nu z₀ p := by
      simpa only [inv_mul_cancel₀ (nativeConeCoordinateDensity_pos K hnu z₀ p).ne'] using
        mul_le_mul_of_nonneg_right hlow (nativeConeCoordinateDensity_pos K hnu z₀ p).le
    rw [← ENNReal.ofReal_mul (show 0 ≤ max 1 C by positivity)]
    exact_mod_cast ENNReal.ofReal_le_ofReal hmul

/-- Both restricted measure comparisons needed for unweighted exterior L2
transport, with one actually derived finite geometry constant. -/
theorem nativeCoordinateMeasure_compact_bounds_exists (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle) {S : Set R3} (hS : IsCompact S)
    (hSo : S ⊆ complementCoordinateOpen K z₀) :
    ∃ C : ℝ, 1 ≤ C ∧
      (volume : Measure R3).restrict S ≤ ENNReal.ofReal C • nativeCoordinateMeasure K nu z₀ ∧
      (nativeCoordinateMeasure K nu z₀).restrict S ≤ ENNReal.ofReal C • (volume : Measure R3) := by
  obtain ⟨C,hC,hbounds⟩ := nativeCoordinateDensity_compact_bounds_exists K hnu z₀ hS hSo
  refine ⟨C,hC,?_,?_⟩
  · have h := withDensity_mono (μ := (volume : Measure R3)) (Eventually.of_forall
      (show ∀ x, S.indicator (fun _ => (1 : ℝ≥0∞)) x ≤
        (ENNReal.ofReal C • patchedConeCoordinateVolumeDensity K nu z₀) x from by
        intro x
        by_cases hx : x ∈ S
        · simpa only [indicator_of_mem hx,Pi.smul_apply,smul_eq_mul] using (hbounds x hx).2
        · simp only [indicator_of_notMem hx]; positivity))
    change volume.withDensity (S.indicator (1 : R3 → ℝ≥0∞)) ≤ _ at h
    rw [withDensity_indicator_one hS.measurableSet,
      withDensity_smul _ (patchedConeCoordinateVolumeDensity_measurable K nu z₀)] at h
    exact h
  · have h := withDensity_mono (μ := (volume : Measure R3)) (Eventually.of_forall
      (show ∀ x, S.indicator (patchedConeCoordinateVolumeDensity K nu z₀) x ≤ ENNReal.ofReal C from by
        intro x
        by_cases hx : x ∈ S
        · simpa only [indicator_of_mem hx] using (hbounds x hx).1
        · simp only [indicator_of_notMem hx]; positivity))
    rw [withDensity_indicator hS.measurableSet,← restrict_withDensity hS.measurableSet,
      withDensity_const] at h
    exact h

end KnotHolonomy.Dots.Development.FixedConeBridge
