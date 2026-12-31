import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalNativeNullFiber

/-! # Genuine global compact-square integral minus one -/
noncomputable section
open Set Function Filter MeasureTheory Manifold
open scoped Topology ContDiff Manifold ENNReal
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

theorem blowupCompactSquareCoefficient_outside (b : ℝ) (hb : 0 < b) (v : ℂ × ℂ)
    (hv : b ≤ blowupChartRadiusSq v) : blowupCompactSquareCoefficient b v = 0 := by
  unfold blowupCompactSquareCoefficient
  rw [blowupRadialCutoff_outside b _ hb hv]
  ring

theorem globalFormCutoffParameter_lt_site_radius_sq (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    globalFormCutoffParameter d y < (disjointDoublePointSites d y).radius ^ 2 := by
  have h := globalFormSupportRadius_properties d y
  have hr := (disjointDoublePointSites d y).radius_pos
  unfold globalFormCutoffParameter
  nlinarith [h.1,h.2.2]

theorem globalSquareCoefficient_off_native_target (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool)
    (v : ℂ × ℂ) (hv : v ∉ (globalCompactFormNativeChart d y b).target) :
    blowupCompactSquareCoefficient (globalFormCutoffParameter d y) v = 0 := by
  have hn : (disjointDoublePointSites d y).radius ≤ ‖realBlowdown ((compactFormLocalChart b).symm v)‖ := by
    apply le_of_not_gt
    intro hn
    apply hv
    apply (globalNativeChart_target_iff d y b v).mpr
    exact hn
  have hp := compactFormLocalChart_physical_radius b v
  rw [blowupPhysicalRadiusSq_eq] at hp
  have hb := globalFormCutoffParameter_lt_site_radius_sq d y
  have hr := (disjointDoublePointSites d y).radius_pos
  apply blowupCompactSquareCoefficient_outside _ (globalFormCutoffParameter_pos d y)
  unfold blowupChartRadiusSq
  nlinarith

theorem globalSquareCoefficient_native_integral (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool) :
    (∫ v in (globalCompactFormNativeChart d y b).target,
      blowupCompactSquareCoefficient (globalFormCutoffParameter d y) v) = -1 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (globalSquareCoefficient_off_native_target d y b)]
  exact blowupCompactSquareCoefficient_integral _ (globalFormCutoffParameter_pos d y)

/-- The integral is over the actual unchanged global quotient, and the square is proved integrable. -/
theorem globalSiteCompactSquare_integral (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    GlobalFourFormIntegrable d (globalSiteCompactSquare d y) ∧
      globalBlowupIntrinsicIntegral d (globalSiteCompactSquare d y) = -1 := by
  refine ⟨globalSiteCompactSquare_integrable d y,?_⟩
  have hn := globalFourFormIntegralOn_native d (globalSiteCompactSquare d y)
    (globalSiteCompactSquare_integrable d y) y false
  have he : (∫ q in (globalCompactFormNativeChart d y false).source,
      globalBlowupFourFormRatio d q (globalSiteCompactSquare d y q) ∂globalReferenceMeasure d) =
      globalBlowupIntrinsicIntegral d (globalSiteCompactSquare d y) :=
    setIntegral_eq_integral_of_ae_compl_eq_zero (globalSiteCompactSquare_north_ae_supported d y)
  rw [← he, hn.2]
  calc
    _ = ∫ v in (globalCompactFormNativeChart d y false).target,
        blowupCompactSquareCoefficient (globalFormCutoffParameter d y) v := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (globalCompactFormNativeChart d y false).open_target.measurableSet] with v hv
      exact globalSiteCompactSquare_native_coefficient d y false v hv
    _ = -1 := globalSquareCoefficient_native_integral d y false

/-- The actual intrinsic form pairing is negative diagonal, with no homological interpretation asserted. -/
theorem globalSiteCompactProduct_integral (d : ImmersedDisk K) (i j : ActualDoublePoint d) :
    GlobalFourFormIntegrable d (globalSiteCompactProduct d i j) ∧
      globalBlowupIntrinsicIntegral d (globalSiteCompactProduct d i j) = if i = j then -1 else 0 := by
  classical
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl]
    exact globalSiteCompactSquare_integral d i
  · rw [ite_eq_right hij]
    exact globalSiteCompactProduct_distinct_integral d i j hij

end KnotHolonomy.Dots.Development.ImmersedCobordism
