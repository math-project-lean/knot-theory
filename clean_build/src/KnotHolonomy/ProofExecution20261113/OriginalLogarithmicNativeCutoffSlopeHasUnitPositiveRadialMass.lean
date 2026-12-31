import KnotHolonomy.Dots.Development.SingularAnalysis.NativeCutoffEnergy
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Function Filter MeasureTheory
open scoped ENNReal Interval _root_.Topology
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Dots.Development
open ReferenceConnection SingularAnalysis SingularAnalysis.DiagonalCutoff SphereIntegration
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12200000
set_option maxRecDepth 10000

namespace KnotHolonomy.ProofExecution20261113.OriginalLogarithmicNativeCutoffSlopeHasUnitPositiveRadialMass

theorem the_actual_logarithmic_cutoff_slope_is_nonnegative_and_has_unit_mass_for_the_original_radial_measure :
  ∀ L : ℝ, 0 < L →
    (∀ r : ℝ, 0 < r → 0 ≤ cutoffSlope L r) ∧
    ∀ (K : Representative) (R : ℝ), Real.exp (-L) ≤ R → R ≤ tubeRadius K →
      (∫⁻ r : TubeRadial K in {r : TubeRadial K | (r : ℝ) < R},
        ENNReal.ofReal (cutoffSlope L r) ∂tubeRadialMeasure K) = 1 := by
  intro L hL
  have hnonneg (r : ℝ) (hr : 0 < r) : 0 ≤ cutoffSlope L r :=
    div_nonneg Real.smoothTransition.monotone.deriv_nonneg (mul_pos hL hr).le
  refine ⟨hnonneg, ?_⟩
  intro K R hR ht
  let a := Real.exp (-2 * L)
  have ha : 0 < a := Real.exp_pos _
  have haR : a ≤ R := (Real.exp_le_exp.mpr (by linarith : -2 * L ≤ -L)).trans hR
  have hpos : Icc a R ⊆ Ioi (0 : ℝ) := fun _ hx => ha.trans_le hx.1
  have hc : ContinuousOn (cutoffSlope L) (Icc a R) :=
    (cutoffSlope_continuousOn_positive hL).mono hpos
  have hd (r : ℝ) (hr : r ∈ uIcc a R) :
      HasDerivAt (radialCutoff L) (cutoffSlope L r) r := by
    rw [uIcc_of_le haR] at hr
    have hs : HasDerivAt Real.smoothTransition (transitionDerivative (logScale L r)) (logScale L r) :=
      ((Real.smoothTransition.contDiff : ContDiff ℝ 1 Real.smoothTransition).differentiable
        (by simp) _).hasDerivAt
    have hcomp := hs.comp r (logScale_hasDerivAt L (hpos hr))
    rw [mul_one_div] at hcomp
    exact hcomp
  have hlo : radialCutoff L a = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    unfold logScale a
    rw [Real.log_exp]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hL.le
  have hhi : radialCutoff L R = 1 := by
    apply Real.smoothTransition.one_of_one_le
    have hl := (Real.le_log_iff_exp_le (ha.trans_le haR)).mpr hR
    unfold logScale
    exact (le_div_iff₀ hL).mpr (by linarith)
  have hint : (∫ r in Ioo a R, cutoffSlope L r) = 1 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le haR,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable_of_Icc haR),
      hlo, hhi, sub_zero]
  let g := fun r => ENNReal.ofReal (cutoffSlope L r)
  have he : (Ioo 0 R).indicator g = (Ioo a R).indicator g := by
    funext r
    by_cases hr : r ∈ Ioo 0 R
    · by_cases h : a < r
      · rw [indicator_of_mem hr, indicator_of_mem (show r ∈ Ioo a R from ⟨h,hr.2⟩)]
      · have hn : r ∉ Ioo a R := fun h' => h h'.1
        rw [indicator_of_mem hr, indicator_of_notMem hn]
        simp only [g, cutoffSlope_eq_zero_below hL hr.1 (le_of_not_gt h), ENNReal.ofReal_zero]
    · have hn : r ∉ Ioo a R := fun h' => hr ⟨ha.trans h'.1,h'.2⟩
      rw [indicator_of_notMem hr, indicator_of_notMem hn]
  refine (tubeRadial_lintegral_restrict K ht g).trans ?_
  rw [← lintegral_indicator measurableSet_Ioo, he, lintegral_indicator measurableSet_Ioo]
  have hi : IntegrableOn (cutoffSlope L) (Ioo a R) := hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hn : ∀ᵐ r ∂volume.restrict (Ioo a R), 0 ≤ cutoffSlope L r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact hnonneg r (ha.trans hr.1)
  unfold g
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn, hint, ENNReal.ofReal_one]

end KnotHolonomy.ProofExecution20261113.OriginalLogarithmicNativeCutoffSlopeHasUnitPositiveRadialMass
