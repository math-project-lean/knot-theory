import KnotHolonomy.Dots.Development.SingularAnalysis.RegularSourceMeasureTransport
import KnotHolonomy.Dots.Development.SingularAnalysis.NativeDeckRotation

/-! Actual invariance of the true-speed regular source volume under the literal
normal deck rotations, including the genuine punctured source measure. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Dots.SharedGeometry
open SphereIntegration ReferenceConnection CompatibleCover
attribute [local instance] nativeTubeSourceBorel nativeTubeSourceBorelSpace
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Literal normal rotations preserve the actual ordinary E2 ball measure. -/
theorem normalRotation_ball_measurePreserving (c : Circle) (R : ℝ) :
    MeasurePreserving (normalRotation c)
      ((volume : Measure E2).restrict (Metric.ball 0 R))
      ((volume : Measure E2).restrict (Metric.ball 0 R)) := by
  refine ⟨(normalRotation c).continuous.measurable, ?_⟩
  have h := (normalRotation c).toHomeomorph.measurableEmbedding.restrict_map
    (volume : Measure E2) (Metric.ball 0 R)
  change (Measure.map (normalRotation c) volume).restrict (Metric.ball 0 R) =
    Measure.map (normalRotation c) (volume.restrict (normalRotation c ⁻¹' Metric.ball 0 R)) at h
  rw [(normalRotation c).measurePreserving.map_eq] at h
  have he : normalRotation c ⁻¹' Metric.ball (0 : E2) R = Metric.ball 0 R := by
    ext z
    simp [Metric.mem_ball,dist_zero_right]
  rw [he] at h
  exact h.symm

/-- The true-speed longitude factor is unchanged, and the literal normal
rotation preserves each ordinary normal ball integral. -/
theorem regularSourceMeasure_lintegral_deck (K : Representative) (c : Circle) (R : ℝ)
    (G : Source → ENNReal) (hG : Measurable G) :
    (∫⁻ x, G (sourceDeckRotation c x) ∂regularTubeSourceMeasure K R) =
      ∫⁻ x, G x ∂regularTubeSourceMeasure K R := by
  have hg : Measurable (fun x : Source => G (sourceDeckRotation c x)) :=
    hG.comp (sourceDeckRotation_contMDiff c).continuous.measurable
  rw [regularTubeSourceMeasure_lintegral K R _ hg,regularTubeSourceMeasure_lintegral K R G hG]
  apply lintegral_congr
  intro s
  congr 1
  exact (normalRotation_ball_measurePreserving c R).lintegral_comp
    (hG.comp (continuous_const.prodMk continuous_id).measurable)

/-- Exact whole-source measure invariance, derived from the native regular density. -/
theorem regularSourceMeasure_map_deck (K : Representative) (c : Circle) (R : ℝ) :
    Measure.map (sourceDeckRotation c) (regularTubeSourceMeasure K R) = regularTubeSourceMeasure K R := by
  apply Measure.ext_of_lintegral
  intro G hG
  rw [lintegral_map hG (sourceDeckRotation_contMDiff c).continuous.measurable,
    regularSourceMeasure_lintegral_deck K c R G hG]

/-- The actual punctured deck map preserves the inherited regular source measure. -/
theorem regularOpenSourceMeasure_map_deck (K : Representative) (c : Circle)
    {R : ℝ} (hR : R ≤ innerRadius K) :
    Measure.map (nativeDeckRotation K c) (regularOpenSourceMeasure K R) = regularOpenSourceMeasure K R := by
  let inc : nativeTubeSourceOpen K → Source := Subtype.val
  have hm : Measure.map inc (Measure.map (nativeDeckRotation K c) (regularOpenSourceMeasure K R)) =
      Measure.map inc (regularOpenSourceMeasure K R) := by
    rw [Measure.map_map measurable_subtype_coe (nativeDeckRotation_contMDiff K c).continuous.measurable]
    change Measure.map (sourceDeckRotation c ∘ inc) (regularOpenSourceMeasure K R) = _
    rw [← Measure.map_map (sourceDeckRotation_contMDiff c).continuous.measurable measurable_subtype_coe,
      regularOpenSourceMeasure_map_inclusion K hR,regularSourceMeasure_map_deck K c R]
  have hi := congrArg (Measure.comap inc) hm
  have hEmb := MeasurableEmbedding.subtype_coe (nativeTubeSourceOpen K).isOpen.measurableSet
  exact (hEmb.comap_map (Measure.map (nativeDeckRotation K c) (regularOpenSourceMeasure K R))).symm.trans
    (hi.trans (hEmb.comap_map (regularOpenSourceMeasure K R)))

/-- Genuine measure preservation on the original punctured native-source carrier. -/
theorem nativeDeckRotation_measurePreserving (K : Representative) (c : Circle)
    {R : ℝ} (hR : R ≤ innerRadius K) :
    MeasurePreserving (nativeDeckRotation K c) (regularOpenSourceMeasure K R) (regularOpenSourceMeasure K R) :=
  ⟨(nativeDeckRotation_contMDiff K c).continuous.measurable,regularOpenSourceMeasure_map_deck K c hR⟩

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
