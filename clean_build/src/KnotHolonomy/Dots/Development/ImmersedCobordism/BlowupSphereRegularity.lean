import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupSphereCharts

/-! # Regularity and actual open partial homeomorphisms of the sphere charts -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

theorem complex_normSq_smooth : ContDiff ℝ ∞ Complex.normSq := by
  change ContDiff ℝ ∞ (fun z : ℂ => z.re * z.re + z.im * z.im)
  exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
    (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)

theorem northSphereVector_smooth : ContDiff ℝ ∞ northSphereVector := by
  apply (contDiff_piLp 2).mpr
  intro i
  fin_cases i
  · exact (contDiff_const.mul Complex.reCLM.contDiff).div
      (contDiff_const.add complex_normSq_smooth) (fun z => (sphere_chart_denominator_pos z).ne')
  · exact (contDiff_const.mul Complex.imCLM.contDiff).div
      (contDiff_const.add complex_normSq_smooth) (fun z => (sphere_chart_denominator_pos z).ne')
  · exact (contDiff_const.sub complex_normSq_smooth).div
      (contDiff_const.add complex_normSq_smooth) (fun z => (sphere_chart_denominator_pos z).ne')

theorem northSphere_continuous : Continuous northSphere :=
  northSphereVector_smooth.continuous.subtype_mk _

theorem blowupHeight_continuous : Continuous blowupHeight :=
  (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 2 : BlowupE3 →L[ℝ] ℝ).continuous.comp continuous_subtype_val

theorem blowupComplex_continuous : Continuous blowupComplex := by
  exact (Complex.ofRealCLM.continuous.comp
    ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : BlowupE3 →L[ℝ] ℝ).continuous.comp continuous_subtype_val)).add
      ((Complex.ofRealCLM.continuous.comp
        ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : BlowupE3 →L[ℝ] ℝ).continuous.comp continuous_subtype_val)).mul continuous_const)

theorem northSlope_continuousOn : ContinuousOn northSlope {s : BlowupSphere | blowupHeight s ≠ -1} := by
  apply blowupComplex_continuous.continuousOn.div
    (Complex.ofRealCLM.continuous.comp (continuous_const.add blowupHeight_continuous)).continuousOn
  intro s hs
  change ((1 + blowupHeight s : ℝ) : ℂ) ≠ 0
  exact_mod_cast (show (1 : ℝ) + blowupHeight s ≠ 0 by intro h; apply hs; linarith)

/-- This chart is built on the pre-existing subtype topology of the actual round S². -/
def northSphereChart : OpenPartialHomeomorph BlowupSphere ℂ where
  toFun := northSlope
  invFun := northSphere
  source := {s | blowupHeight s ≠ -1}
  target := univ
  map_source' _ _ := mem_univ _
  map_target' z _ := northSphere_height_ne_neg_one z
  left_inv' s hs := northSphere_northSlope s hs
  right_inv' z _ := northSlope_northSphere z
  open_source := isOpen_ne.preimage blowupHeight_continuous
  open_target := isOpen_univ
  continuousOn_toFun := northSlope_continuousOn
  continuousOn_invFun := northSphere_continuous.continuousOn

theorem sphereFlipVector_smooth : ContDiff ℝ ∞ sphereFlipVector := by
  apply (contDiff_piLp 2).mpr
  intro i
  fin_cases i
  · exact (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : BlowupE3 →L[ℝ] ℝ).contDiff
  · exact (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : BlowupE3 →L[ℝ] ℝ).contDiff.neg
  · exact (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 2 : BlowupE3 →L[ℝ] ℝ).contDiff.neg

theorem sphereFlip_continuous : Continuous sphereFlip :=
  (sphereFlipVector_smooth.continuous.comp continuous_subtype_val).subtype_mk _

theorem southSphere_continuous : Continuous southSphere :=
  sphereFlip_continuous.comp northSphere_continuous

theorem southSlope_continuousOn : ContinuousOn southSlope {s : BlowupSphere | blowupHeight s ≠ 1} := by
  apply northSlope_continuousOn.comp sphereFlip_continuous.continuousOn
  intro s hs
  change -blowupHeight s ≠ -1
  intro h
  apply hs
  linarith

/-- The second actual chart includes the checked negative imaginary sphere coordinate. -/
def southSphereChart : OpenPartialHomeomorph BlowupSphere ℂ where
  toFun := southSlope
  invFun := southSphere
  source := {s | blowupHeight s ≠ 1}
  target := univ
  map_source' _ _ := mem_univ _
  map_target' z _ := southSphere_height_ne_one z
  left_inv' s hs := southSphere_southSlope s hs
  right_inv' z _ := southSlope_southSphere z
  open_source := isOpen_ne.preimage blowupHeight_continuous
  open_target := isOpen_univ
  continuousOn_toFun := southSlope_continuousOn
  continuousOn_invFun := southSphere_continuous.continuousOn

theorem blowupSphereCharts_cover (s : BlowupSphere) :
    s ∈ northSphereChart.source ∨ s ∈ southSphereChart.source := by
  change blowupHeight s ≠ -1 ∨ blowupHeight s ≠ 1
  by_cases h : blowupHeight s = -1
  · right
    rw [h]
    norm_num
  · exact Or.inl h

end KnotHolonomy.Dots.Development.ImmersedCobordism
