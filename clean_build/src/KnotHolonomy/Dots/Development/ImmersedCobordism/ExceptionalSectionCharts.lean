import KnotHolonomy.Dots.Development.ImmersedCobordism.ExceptionalProjectorSection
import KnotHolonomy.Dots.Development.ImmersedCobordism.ExceptionalSphereAtlas

/-! # Explicit smooth fiber coordinates of P(s)(1,0)

North coordinates have fiber ε/(1+|λ|²). South coordinates have fiber
ε conjugate(μ)/(1+|μ|²). The latter is the actual negative transverse zero.
-/
noncomputable section
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold NNReal ComplexConjugate
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

def northSectionFiber (ε : ℝ) (z : ℂ) : ℂ := (ε : ℂ) / ((1 + Complex.normSq z : ℝ) : ℂ)
def southSectionFiber (ε : ℝ) (z : ℂ) : ℂ := (ε : ℂ) * conj z / ((1 + Complex.normSq z : ℝ) : ℂ)

theorem section_denominator_ne_zero (z : ℂ) : ((1 + Complex.normSq z : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (sphere_chart_denominator_pos z).ne'

theorem northSectionFiber_smooth (ε : ℝ) : ContDiff ℝ ∞ (northSectionFiber ε) := by
  change ContDiff ℝ ∞ (fun z : ℂ => (ε : ℂ) / ((1 + Complex.normSq z : ℝ) : ℂ))
  simpa only [div_eq_mul_inv] using! contDiff_const.mul
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.add complex_normSq_smooth)).inv section_denominator_ne_zero)

theorem southSectionFiber_smooth (ε : ℝ) : ContDiff ℝ ∞ (southSectionFiber ε) := by
  change ContDiff ℝ ∞ (fun z : ℂ => (ε : ℂ) * conj z / ((1 + Complex.normSq z : ℝ) : ℂ))
  simpa only [div_eq_mul_inv] using! (contDiff_const.mul Complex.conjCLE.contDiff).mul
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.add complex_normSq_smooth)).inv section_denominator_ne_zero)

theorem exceptionalPerturbation_north_coordinates (ε : ℝ) (z : ℂ) :
    northBlowupTo (exceptionalPerturbation ε (northSphere z)) = (z, northSectionFiber ε z) := by
  apply Prod.ext
  · exact northSlope_northSphere z
  · change (ε : ℂ) * ((1 + (blowupHeight (northSphere z) : ℂ)) / 2) = _
    have hh : 1 + (blowupHeight (northSphere z) : ℂ) = ((2 / (1 + Complex.normSq z) : ℝ) : ℂ) := by
      exact_mod_cast northSphere_one_add_height z
    rw [hh]
    simp only [northSectionFiber, Complex.ofReal_div, Complex.ofReal_ofNat]
    field_simp

theorem exceptionalPerturbation_south_coordinates (ε : ℝ) (z : ℂ) :
    southBlowupTo (exceptionalPerturbation ε (southSphere z)) = (z, southSectionFiber ε z) := by
  apply Prod.ext
  · exact southSlope_southSphere z
  · change (ε : ℂ) * (blowupComplex (southSphere z) / 2) = _
    rw [southSphere, sphereFlip_complex, northSphere_complex, star_mul]
    simp [southSectionFiber]
    ring

theorem exceptionalPerturbation_north (ε : ℝ) (z : ℂ) :
    exceptionalPerturbation ε (northSphere z) = northBlowupFrom (z, northSectionFiber ε z) := by
  have h := northBlowupFrom_to (exceptionalPerturbation ε (northSphere z)) (northSphere_height_ne_neg_one z)
  rw [exceptionalPerturbation_north_coordinates] at h
  exact h.symm

theorem exceptionalPerturbation_south (ε : ℝ) (z : ℂ) :
    exceptionalPerturbation ε (southSphere z) = southBlowupFrom (z, southSectionFiber ε z) := by
  have h := southBlowupFrom_to (exceptionalPerturbation ε (southSphere z)) (southSphere_height_ne_one z)
  rw [exceptionalPerturbation_south_coordinates] at h
  exact h.symm

/-- Smoothness of the actual global graph in the inherited manifold, proved locally in both charts. -/
theorem exceptionalPerturbation_smooth (ε : ℝ) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (exceptionalPerturbation ε) := by
  intro s
  rcases blowupSphereCharts_cover s with hs | hs
  · have hc := contMDiffAt_of_mem_maximalAtlas northSphereChart_mem_maximalAtlas hs
    have hp : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) ∞
        (fun z : ℂ => northBlowupFrom (z, northSectionFiber ε z)) :=
      northBlowupFrom_smooth.comp (contDiff_id.prodMk (northSectionFiber_smooth ε)).contMDiff
    apply ((hp (northSlope s)).comp s hc).congr_of_eventuallyEq
    filter_upwards [northSphereChart.open_source.mem_nhds hs] with t ht
    exact (congrArg (exceptionalPerturbation ε) (northSphere_northSlope t ht)).symm.trans
      (exceptionalPerturbation_north ε (northSlope t))
  · have hc := contMDiffAt_of_mem_maximalAtlas southSphereChart_mem_maximalAtlas hs
    have hp : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) ∞
        (fun z : ℂ => southBlowupFrom (z, southSectionFiber ε z)) :=
      southBlowupFrom_smooth.comp (contDiff_id.prodMk (southSectionFiber_smooth ε)).contMDiff
    apply ((hp (southSlope s)).comp s hc).congr_of_eventuallyEq
    filter_upwards [southSphereChart.open_source.mem_nhds hs] with t ht
    exact (congrArg (exceptionalPerturbation ε) (southSphere_southSlope t ht)).symm.trans
      (exceptionalPerturbation_south ε (southSlope t))

end KnotHolonomy.Dots.Development.ImmersedCobordism
