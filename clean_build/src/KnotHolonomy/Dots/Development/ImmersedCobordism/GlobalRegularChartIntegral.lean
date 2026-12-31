import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalRegularChartMeasure

/-! # Both actual native coordinate integrals for the regular physical measure -/
noncomputable section
open Set Function Filter MeasureTheory Manifold
open scoped Topology ContDiff Manifold ENNReal
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

theorem globalNativePhysicalJacobian_measurable (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool) :
    Measurable (fun v => ENNReal.ofReal
      |LinearMap.det (fderiv ℝ (siteNativePhysicalBlowdown (disjointDoublePointSites d y) b) v).toLinearMap|) := by
  have hf : ContDiff ℝ ∞ (fderiv ℝ (siteNativePhysicalBlowdown (disjointDoublePointSites d y) b)) :=
    (siteNativePhysicalBlowdown_smooth _ _).fderiv_right (by simp)
  exact (physicalFourVolume_determinant_smooth.comp hf).continuous.abs.measurable.ennreal_ofReal

theorem globalRegularBlowdownMeasure_native_lintegral_physical (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (b : Bool) (f : GlobalBlowup d → ℝ≥0∞) :
    (∫⁻ q in (globalCompactFormNativeChart d y b).source, f q ∂globalRegularBlowdownMeasure d) =
      ∫⁻ v in globalNativeRegularPhysicalDomain d y b, ENNReal.ofReal
        |LinearMap.det (fderiv ℝ (siteNativePhysicalBlowdown (disjointDoublePointSites d y) b) v).toLinearMap| *
          f ((globalCompactFormNativeChart d y b).symm (complexCoordinates v)) := by
  rw [globalRegularBlowdownMeasure_native_physical,
    (globalNativeRegularParameter_measurableEmbedding d y b).lintegral_map]
  let w : E4 → ℝ≥0∞ := fun v => ENNReal.ofReal
    |LinearMap.det (fderiv ℝ (siteNativePhysicalBlowdown (disjointDoublePointSites d y) b) v).toLinearMap|
  let g : E4 → ℝ≥0∞ := fun v => f ((globalCompactFormNativeChart d y b).symm (complexCoordinates v))
  change (∫⁻ v : globalNativeRegularPhysicalDomain d y b, g v.val
    ∂((volume.withDensity w).comap Subtype.val)) = ∫⁻ v in globalNativeRegularPhysicalDomain d y b, w v * g v
  calc
    _ = ∫⁻ v in globalNativeRegularPhysicalDomain d y b, g v ∂volume.withDensity w :=
      lintegral_subtype_comap (μ := volume.withDensity w)
        (globalNativeRegularPhysicalDomain_isOpen d y b).measurableSet g
    _ = _ := setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable volume
      (globalNativePhysicalJacobian_measurable d y b) g
      (globalNativeRegularPhysicalDomain_isOpen d y b).measurableSet
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))

theorem complexFiberNonzero_ae : ∀ᵐ v : ℂ × ℂ ∂volume, v.2 ≠ 0 := by
  rw [ae_iff]
  simpa only [not_not] using complexFiberZero_volume

/-- Both north and south chart formulas use the actual physical Jacobian. The excluded zero fiber is explicitly null. -/
theorem globalRegularBlowdownMeasure_native_lintegral (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (b : Bool) (f : GlobalBlowup d → ℝ≥0∞) :
    (∫⁻ q in (globalCompactFormNativeChart d y b).source, f q ∂globalRegularBlowdownMeasure d) =
      ∫⁻ v in (globalCompactFormNativeChart d y b).target,
        ENNReal.ofReal (globalNativeAttachmentJacobian d y b v * Complex.normSq v.2) *
          f ((globalCompactFormNativeChart d y b).symm v) := by
  rw [globalRegularBlowdownMeasure_native_lintegral_physical]
  have he : (∫⁻ v in globalNativeRegularPhysicalDomain d y b, ENNReal.ofReal
        |LinearMap.det (fderiv ℝ (siteNativePhysicalBlowdown (disjointDoublePointSites d y) b) v).toLinearMap| *
          f ((globalCompactFormNativeChart d y b).symm (complexCoordinates v))) =
      ∫⁻ v in globalNativeRegularPhysicalDomain d y b,
        (fun w : ℂ × ℂ => ENNReal.ofReal (globalNativeAttachmentJacobian d y b w * Complex.normSq w.2) *
          f ((globalCompactFormNativeChart d y b).symm w)) (complexCoordinates v) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (globalNativeRegularPhysicalDomain_isOpen d y b).measurableSet] with v hv
    have hj := siteNativePhysicalBlowdown_jacobian (disjointDoublePointSites d y) b (complexCoordinates v)
    rw [complexFour_complexCoordinates] at hj
    change LinearMap.det (fderiv ℝ (siteNativePhysicalBlowdown (disjointDoublePointSites d y) b) v).toLinearMap =
      globalNativeAttachmentJacobian d y b (complexCoordinates v) * Complex.normSq (complexCoordinates v).2 at hj
    rw [hj, abs_of_pos (mul_pos (globalNativeAttachmentJacobian_pos d y b _ hv.1) (Complex.normSq_pos.mpr hv.2))]
  rw [he]
  change (∫⁻ v in complexCoordinates ⁻¹' globalNativeRegularDomain d y b,
    (fun w : ℂ × ℂ => ENNReal.ofReal (globalNativeAttachmentJacobian d y b w * Complex.normSq w.2) *
      f ((globalCompactFormNativeChart d y b).symm w)) (complexCoordinates v)) = _
  have hchange := complexCoordinates_measurePreserving.setLIntegral_comp_preimage_emb
    complexCoordinates.toHomeomorph.measurableEmbedding
    (fun w : ℂ × ℂ => ENNReal.ofReal (globalNativeAttachmentJacobian d y b w * Complex.normSq w.2) *
      f ((globalCompactFormNativeChart d y b).symm w)) (globalNativeRegularDomain d y b)
  apply hchange.trans
  have hae : globalNativeRegularDomain d y b =ᵐ[volume] (globalCompactFormNativeChart d y b).target := by
    filter_upwards [complexFiberNonzero_ae] with v hv
    change (v ∈ (globalCompactFormNativeChart d y b).target ∧ v.2 ≠ 0) =
      (v ∈ (globalCompactFormNativeChart d y b).target)
    exact propext ⟨And.left, fun ht => ⟨ht,hv⟩⟩
  rw [Measure.restrict_congr_set hae]

end KnotHolonomy.Dots.Development.ImmersedCobordism
