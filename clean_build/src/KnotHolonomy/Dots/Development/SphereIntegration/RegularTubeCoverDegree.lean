import KnotHolonomy.Dots.Development.SphereIntegration.RegularTubeSourceMeasure
import KnotHolonomy.Dots.Development.SphereIntegration.TubeSourceCover
import KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCoverMeasure
import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeFiniteVolume

/-! Exact source-cover measure preservation, native covering degree, and genuine inner finite volume. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Metric MeasureTheory
open scoped ENNReal
namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotBoundaryTorus KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.SingularAnalysis
attribute [local instance] nativeTubeSourceBorel nativeTubeSourceBorelSpace
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Continuity at the normal origin is used only for measurability, not claimed smoothness there. -/
theorem tubeSourceCover_continuous (n : ℕ) : Continuous (tubeSourceCover n) :=
  continuous_fst.prodMk ((CompatibleCover.coverMap_continuous n).comp continuous_snd)

/-- The unchanged ordinary normal measure and fixed longitude density give exact source integral preservation. -/
theorem regularTubeSourceMeasure_lintegral_cover (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (R : ℝ) (G : Source → ENNReal) (hG : Measurable G) :
    (∫⁻ x, G (tubeSourceCover n x) ∂regularTubeSourceMeasure K R) =
      ∫⁻ x, G x ∂regularTubeSourceMeasure K R := by
  have hg : Measurable (fun x : Source => G (tubeSourceCover n x)) :=
    hG.comp (tubeSourceCover_continuous n).measurable
  rw [regularTubeSourceMeasure_lintegral_speed K R _ hg,
    regularTubeSourceMeasure_lintegral_speed K R G hG]
  congr 1
  apply lintegral_congr
  intro s
  congr 1
  exact CompatibleCover.coverMap_ball_lintegral hn R
    (fun z => G (AddCircle.homeomorphCircle' s, z))
    (hG.comp (continuous_const.prodMk continuous_id).measurable)

/-- Actual map equality of measures on the unchanged Source, with its canonical Borel structure. -/
theorem regularTubeSourceMeasure_map_cover (K : Representative) {n : ℕ} (hn : n ≠ 0) (R : ℝ) :
    Measure.map (tubeSourceCover n) (regularTubeSourceMeasure K R) = regularTubeSourceMeasure K R := by
  apply Measure.ext_of_lintegral
  intro G hG
  rw [lintegral_map hG (tubeSourceCover_continuous n).measurable]
  exact regularTubeSourceMeasure_lintegral_cover K hn R G hG

/-- Genuine degree factor relative to the actual native base-cone measure; the normal Haar factor is already in E2 volume. -/
theorem regularTubeSourceMeasure_lintegral_cover_degree (K : Representative) {n : ℕ} (hn : n ≠ 0)
    {R : ℝ} (hR : R ≤ innerRadius K) (G : Source → ENNReal) (hG : Measurable G) :
    (∫⁻ x, G (tubeSourceCover n x) ∂regularTubeSourceMeasure K R) = (n : ENNReal) *
      (∫⁻ p in complementTubeBall K R, G (tubeInverse K p) ∂patchedConeMeasure K (n : ℝ)) := by
  rw [regularTubeSourceMeasure_lintegral_cover K hn R G hG]
  have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  simpa only [ENNReal.ofReal_natCast] using
    regularTubeSourceMeasure_lintegral_eq_scaled_native K hn' hR G hG

/-- Finite regular volume is derived from the actual finite native cone volume, not from sigma-finiteness. -/
theorem regularTubeSourceMeasure_isFinite (K : Representative) {R : ℝ} (hR : R ≤ innerRadius K) :
    IsFiniteMeasure (regularTubeSourceMeasure K R) := by
  let : IsFiniteMeasure (patchedConeMeasure K 1) := patchedConeMeasure_isFinite K (by norm_num : 0 < (1 : ℝ))
  have h := regularTubeSourceMeasure_lintegral_eq_scaled_native K (by norm_num : 0 < (1 : ℝ)) hR
    (fun _ : Source => (1 : ENNReal)) measurable_const
  have hm : regularTubeSourceMeasure K R univ = patchedConeMeasure K 1 (complementTubeBall K R) := by
    simpa using h
  constructor
  rw [hm]
  exact measure_lt_top _ _

end KnotHolonomy.Dots.Development.SphereIntegration
