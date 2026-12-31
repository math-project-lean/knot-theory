import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupSquareIntrinsicIntegral
import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalDistinctSiteIntegral

/-! # Genuine actual global compact-square integrability from both native charts -/
noncomputable section
open Set Function Filter MeasureTheory Manifold
open scoped Topology ContDiff Manifold ENNReal
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

theorem globalSiteCompactSquare_native_coefficient (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool)
    (v : ℂ × ℂ) (hv : v ∈ (globalCompactFormNativeChart d y b).target) :
    globalFourFormNativeCoefficient d (globalSiteCompactSquare d y) (globalCompactFormNativeChart d y b) v =
      blowupCompactSquareCoefficient (globalFormCutoffParameter d y) v := by
  rw [globalFourFormNativeCoefficient, globalSiteCompactSquare_native_chart d y b v hv]
  cases b
  · exact localBlowupCompactSquare_north_coefficient _ (globalFormCutoffParameter_pos d y) v
  · exact localBlowupCompactSquare_south_coefficient _ (globalFormCutoffParameter_pos d y) v

theorem globalSiteCompactSquare_native_integrable (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool) :
    IntegrableOn (fun q => globalBlowupFourFormRatio d q (globalSiteCompactSquare d y q))
      (globalCompactFormNativeChart d y b).source (globalReferenceMeasure d) := by
  apply (globalFourForm_native_integrable_iff d _ y b).mpr
  have h : IntegrableOn (blowupCompactSquareCoefficient (globalFormCutoffParameter d y))
      (globalCompactFormNativeChart d y b).target volume :=
    (blowupCompactSquareCoefficient_integrable _ (globalFormCutoffParameter_pos d y)).integrableOn
  apply h.congr
  filter_upwards [ae_restrict_mem (globalCompactFormNativeChart d y b).open_target.measurableSet] with v hv
  exact (globalSiteCompactSquare_native_coefficient d y b v hv).symm

theorem globalSiteCompactSquare_off_image (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (q : GlobalBlowup d) (hq : q ∉ globalLocalSiteImage d y) : globalSiteCompactSquare d y q = 0 := by
  rw [globalSiteCompactSquare, globalSiteCompactTwoForm_off_image d y q hq, realTwoFormWedge_zero_left]

theorem globalSiteCompactSquare_integrable (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    GlobalFourFormIntegrable d (globalSiteCompactSquare d y) := by
  let U := (globalCompactFormNativeChart d y false).source ∪ (globalCompactFormNativeChart d y true).source
  let g : GlobalBlowup d → ℝ := fun q => globalBlowupFourFormRatio d q (globalSiteCompactSquare d y q)
  have hU : MeasurableSet U := (globalCompactFormNativeChart d y false).open_source.measurableSet.union
    (globalCompactFormNativeChart d y true).open_source.measurableSet
  have h : IntegrableOn g U (globalReferenceMeasure d) :=
    (globalSiteCompactSquare_native_integrable d y false).union (globalSiteCompactSquare_native_integrable d y true)
  have he : U.indicator g = g := by
    funext q
    by_cases hq : q ∈ U
    · exact indicator_of_mem hq g
    · rw [indicator_of_notMem hq]
      have hi : q ∉ globalLocalSiteImage d y := by
        intro hi
        exact hq (globalCompactFormNativeCharts_cover_image d y q hi)
      change 0 = globalBlowupFourFormRatio d q (globalSiteCompactSquare d y q)
      rw [globalSiteCompactSquare_off_image d y q hi, globalBlowupFourFormRatio_zero]
  have hh := h.integrable_indicator hU
  rwa [he] at hh

end KnotHolonomy.Dots.Development.ImmersedCobordism
