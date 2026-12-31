import KnotHolonomy.Dots.Development.SingularAnalysis.NativeCutoffDifferential
import KnotHolonomy.Dots.Development.SingularAnalysis.DiagonalPlaneEnergy
import KnotHolonomy.Dots.Development.SphereIntegration.ConeNormalPlaneIntegral

/-! Exact native cone-volume energy of the genuine global scalar cutoff.
Both the actual cometric and actual volume are used, with one inverse-nu factor. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Metric Manifold MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace KnotHolonomy.Dots.Development.SingularAnalysis.DiagonalCutoff
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotNormalTwoFrame
open ReferenceConnection SphereIntegration

/-- The literal native cometric squared norm of the global cutoff differential. -/
def nativeEnergy (K : Representative) (nu : ℝ) (z₀ : Circle) (L : ℝ) (p : Complement K) : ℝ :=
  patchedConeCometric K nu z₀ p (mvfderiv (𝓡 3) (nativeCutoff K L) p)
    (mvfderiv (𝓡 3) (nativeCutoff K L) p)

/-- Exact measurable coefficient formula, with the inverse restricted to its actual domain. -/
theorem nativeEnergy_eq_indicator (K : Representative) {L nu : ℝ} (hL : 0 < L)
    (hnu : nu ≠ 0) (z₀ : Circle) (hsmall : Real.exp (-L) < innerRadius K) :
    nativeEnergy K nu z₀ L = (complementTubeBall K (innerRadius K)).indicator
      (fun p => planeEnergy L (nativeTubeNormal K p)) := by
  have hRt : innerRadius K ≤ tubeRadius K :=
    ((innerRadius_lt_outerRadius K).trans (outerRadius_lt_tubeRadius K)).le
  funext p
  by_cases hp : p ∈ complementTubeBall K (innerRadius K)
  · rw [Set.indicator_of_mem hp]
    obtain ⟨ht, hr⟩ := (mem_complementTubeBall_iff K hRt p).mp hp
    rw [nativeTubeNormal_eq K ht]
    exact nativeCutoff_cometric_inner K hL hnu z₀ ht hr.le
  · rw [Set.indicator_of_notMem hp]
    unfold nativeEnergy
    rw [nativeCutoff_mvfderiv_zero_outside K hL
      (hsmall.trans (innerRadius_lt_outerRadius K)).le hRt hsmall hp,
      patchedConeCometric_eq_apply_sharp, zero_apply]

theorem nativeEnergy_measurable (K : Representative) {L nu : ℝ} (hL : 0 < L)
    (hnu : nu ≠ 0) (z₀ : Circle) (hsmall : Real.exp (-L) < innerRadius K) :
    Measurable (nativeEnergy K nu z₀ L) := by
  rw [nativeEnergy_eq_indicator K hL hnu z₀ hsmall]
  exact ((planeEnergy_measurable L).comp (nativeTubeNormal_measurable K)).indicator
    (complementTubeBall_isOpen K ((innerRadius_lt_outerRadius K).trans (outerRadius_lt_tubeRadius K)).le).measurableSet

theorem nativeEnergy_nonneg (K : Representative) {L nu : ℝ} (hL : 0 < L)
    (hnu : nu ≠ 0) (z₀ : Circle) (hsmall : Real.exp (-L) < innerRadius K) (p : Complement K) :
    0 ≤ nativeEnergy K nu z₀ L p := by
  rw [nativeEnergy_eq_indicator K hL hnu z₀ hsmall]
  exact Set.indicator_nonneg (fun p _ => planeEnergy_nonneg L (nativeTubeNormal K p)) p

/-- Genuine global native energy, with actual knot length and one inverse cone parameter. -/
theorem nativeEnergy_lintegral (K : Representative) {L nu : ℝ} (hL : 0 < L)
    (hnu : 0 < nu) (z₀ : Circle) (hsmall : Real.exp (-L) < innerRadius K) :
    (∫⁻ p, ENNReal.ofReal (nativeEnergy K nu z₀ L p) ∂patchedConeMeasure K nu) =
      ENNReal.ofReal ((actualLongitudeLength K / nu) * (2 * Real.pi * transitionEnergy / L)) := by
  have hRt : innerRadius K ≤ tubeRadius K :=
    ((innerRadius_lt_outerRadius K).trans (outerRadius_lt_tubeRadius K)).le
  have hs := (complementTubeBall_isOpen K hRt).measurableSet
  have he : (fun p => ENNReal.ofReal (nativeEnergy K nu z₀ L p)) =
      (complementTubeBall K (innerRadius K)).indicator
        (fun p => ENNReal.ofReal (planeEnergy L (nativeTubeNormal K p))) := by
    rw [nativeEnergy_eq_indicator K hL hnu.ne' z₀ hsmall]
    funext p
    by_cases hp : p ∈ complementTubeBall K (innerRadius K) <;> simp [hp]
  rw [he, lintegral_indicator hs]
  have he' : (∫⁻ p in complementTubeBall K (innerRadius K),
      ENNReal.ofReal (planeEnergy L (nativeTubeNormal K p)) ∂patchedConeMeasure K nu) =
      ∫⁻ p in complementTubeBall K (innerRadius K),
        ENNReal.ofReal (planeEnergy L (tubeInverse K p).2) ∂patchedConeMeasure K nu := by
    apply setLIntegral_congr_fun hs
    intro p hp
    dsimp only
    rw [nativeTubeNormal_eq K (complementTubeBall_subset K hRt hp)]
  rw [he', patchedConeMeasure_lintegral_normal K hnu le_rfl _ (planeEnergy_measurable L).ennreal_ofReal]
  have hball : (∫⁻ z in Metric.ball (0 : E2) (innerRadius K), ENNReal.ofReal (planeEnergy L z)) =
      ∫⁻ z : E2, ENNReal.ofReal (planeEnergy L z) := by
    rw [← lintegral_indicator measurableSet_ball]
    congr 1
    funext z
    by_cases hz : z ∈ Metric.ball (0 : E2) (innerRadius K)
    · simp [hz]
    · have hez : planeEnergy L z = 0 := by
        by_contra h
        exact hz (Metric.ball_subset_ball hsmall.le (planeEnergy_support hL h))
      simp [hz, hez]
  rw [hball, planeEnergy_lintegral hL, ← ENNReal.ofReal_mul
    (div_nonneg (actualLongitudeLength_pos K).le hnu.le)]

theorem nativeEnergy_integrable (K : Representative) {L nu : ℝ} (hL : 0 < L)
    (hnu : 0 < nu) (z₀ : Circle) (hsmall : Real.exp (-L) < innerRadius K) :
    Integrable (nativeEnergy K nu z₀ L) (patchedConeMeasure K nu) := by
  refine ⟨(nativeEnergy_measurable K hL hnu.ne' z₀ hsmall).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (nativeEnergy_nonneg K hL hnu.ne' z₀ hsmall)),
    nativeEnergy_lintegral K hL hnu z₀ hsmall]
  exact ENNReal.ofReal_lt_top

theorem nativeEnergy_integral (K : Representative) {L nu : ℝ} (hL : 0 < L)
    (hnu : 0 < nu) (z₀ : Circle) (hsmall : Real.exp (-L) < innerRadius K) :
    (∫ p, nativeEnergy K nu z₀ L p ∂patchedConeMeasure K nu) =
      (actualLongitudeLength K / nu) * (2 * Real.pi * transitionEnergy / L) := by
  have he := nativeEnergy_lintegral K hL hnu z₀ hsmall
  rw [← ofReal_integral_eq_lintegral_ofReal (nativeEnergy_integrable K hL hnu z₀ hsmall)
    (Eventually.of_forall (nativeEnergy_nonneg K hL hnu.ne' z₀ hsmall))] at he
  have hn : 0 ≤ (actualLongitudeLength K / nu) * (2 * Real.pi * transitionEnergy / L) :=
    mul_nonneg (div_nonneg (actualLongitudeLength_pos K).le hnu.le)
      (div_nonneg (mul_nonneg (by positivity) transitionEnergy_nonneg) hL.le)
  simpa only [ENNReal.toReal_ofReal (integral_nonneg (nativeEnergy_nonneg K hL hnu.ne' z₀ hsmall)),
    ENNReal.toReal_ofReal hn] using congrArg ENNReal.toReal he

end KnotHolonomy.Dots.Development.SingularAnalysis.DiagonalCutoff
