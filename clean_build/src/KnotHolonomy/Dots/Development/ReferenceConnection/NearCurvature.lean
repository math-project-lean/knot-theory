import KnotHolonomy.Dots.Development.ReferenceConnection.ChartNormal

/-!
# Genuine near-knot local exactness and zero curvature

The actual reference coefficients agree as a germ with the differential of a
rotated complex logarithm times the fixed su(2) generator. Thus their actual
curvature vanishes by the proved calculus pullback theorem, independently of
any statement about loop holonomy.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Function Filter Set Topology Manifold

namespace KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.ManifoldConnections

/-- Actual near-knot chart coefficients are locally an exact scalar differential.
The strict inner-radius condition supplies a whole neighborhood with cutoff 1. -/
theorem referenceChart_eventually_exact_near (K : Representative) (omega : ℝ) (a : Complement K)
    {x : ComplementCoordinates} (hx : x ∈ (extChartAt (𝓡 3) a).target)
    (hp : (extChartAt (𝓡 3) a).symm x ∈ puncturedTube K)
    (hr : ‖(tubeInverse K ((extChartAt (𝓡 3) a).symm x)).2‖ < innerRadius K) :
    complementChartForm K (referenceConnection K omega) a =ᶠ[𝓝 x]
      (fun y => (fderiv ℝ (rotatedArgument (chartNormal K a x) ∘ chartNormal K a) y).smulRight
        (-omega • H)) := by
  have hi := (complementChartInverse_contMDiffAt K a hx).continuousAt
  have ht := (tubeInverse_contMDiffAt K hp).continuousAt.comp hi
  have hz := (chartNormal_contDiffAt K a hx hp).continuousAt
  have h₀ : chartNormal K a x ≠ 0 :=
    normalComplex_ne_zero (tubeInverse_normal_ne_zero K hp)
  have hs : (chartNormal K a x)⁻¹ * chartNormal K a x ∈ Complex.slitPlane := by
    simpa only [inv_mul_cancel₀ h₀] using Complex.one_mem_slitPlane
  have htube := hi.preimage_mem_nhds ((puncturedTube_isOpen K).mem_nhds hp)
  have hrad := (continuous_snd.continuousAt.comp ht).norm.preimage_mem_nhds
    (isOpen_Iio.mem_nhds hr)
  have hslit := (continuousAt_const.mul hz).preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds hs)
  filter_upwards [(isOpen_extChartAt_target a).mem_nhds hx, htube, hrad, hslit] with y hy hyt hyr hys
  apply ContinuousLinearMap.ext
  intro u
  rw [referenceChart_angular K omega a hy hyt (le_of_lt hyr) u]
  rw [ContinuousLinearMap.smulRight_apply,
    rotatedArgument_comp_fderiv (chartNormal K a) (chartNormal K a x) h₀
      ((chartNormal_contDiffAt K a hy hyt).differentiableAt (by simp)) hys]
  rfl

/-- The actual rotated-log potential is genuinely smooth at the chosen point. -/
theorem referenceChart_potential_contDiffAt (K : Representative) (a : Complement K)
    {x : ComplementCoordinates} (hx : x ∈ (extChartAt (𝓡 3) a).target)
    (hp : (extChartAt (𝓡 3) a).symm x ∈ puncturedTube K) :
    ContDiffAt ℝ ∞ (rotatedArgument (chartNormal K a x) ∘ chartNormal K a) x :=
  (rotatedArgument_contDiffAt_center _ (normalComplex_ne_zero (tubeInverse_normal_ne_zero K hp))).comp
    x (chartNormal_contDiffAt K a hx hp)

/-- Existing chart curvature vanishes in the actual strict near-knot region. -/
theorem referenceChart_curvature_zero_near (K : Representative) (omega : ℝ) (a : Complement K)
    {x : ComplementCoordinates} (hx : x ∈ (extChartAt (𝓡 3) a).target)
    (hp : (extChartAt (𝓡 3) a).symm x ∈ puncturedTube K)
    (hr : ‖(tubeInverse K ((extChartAt (𝓡 3) a).symm x)).2‖ < innerRadius K)
    (u w : ComplementCoordinates) :
    matrixFormCurvature (complementChartForm K (referenceConnection K omega) a) x u w = 0 := by
  rw [matrixFormCurvature_congr_of_eventuallyEq
    (referenceChart_eventually_exact_near K omega a hx hp hr) u w]
  exact matrixFormCurvature_exact_scalar _ _ x u w
    ((referenceChart_potential_contDiffAt K a hx hp).of_le (by simp))

end KnotHolonomy.Dots.Development.ReferenceConnection
