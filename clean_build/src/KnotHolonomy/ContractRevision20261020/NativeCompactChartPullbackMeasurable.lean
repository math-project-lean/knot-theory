import KnotHolonomy.ContractRevision20261020.NativeChartRestrictedLp

/-! The original metric volume law transports actual strong measurability
to compact inverse charts. The chart-image restriction is also identified
literally, for local Sobolev inequalities on the original physical set. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold ENNReal
namespace KnotHolonomy.ContractRevision20261020.NativeMetricVolume
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
  (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
local instance nativeCompactPullbackMeasurable : MeasurableSpace (ASDGeometry.Complement G) :=
  borel (ASDGeometry.Complement G)
local instance nativeCompactPullbackBorel : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩

theorem actualCompactChart_pullback_aestronglyMeasurable
    (hμ : ASDGeometry.MetricVolumeCondition G g μ) (q : ASDGeometry.Complement G)
    (C : Set (Model 4)) (hC : IsCompact C) (hsub : C ⊆ (extChartAt (𝓡 4) q).target)
    {B : Type*} [NormedAddCommGroup B]
    (f : ASDGeometry.Complement G → B) (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun z => f ((extChartAt (𝓡 4) q).symm z)) (volume.restrict C) := by
  obtain ⟨R,_hR,hmeasure⟩ := actualCompactChart_measure_bound G g μ hμ q C hC hsub
  have hfmap : AEStronglyMeasurable f
      (Measure.map (extChartAt (𝓡 4) q).symm
        (Measure.map (extChartAt (𝓡 4) q) (μ.restrict (extChartAt (𝓡 4) q).source))) := by
    rw [actualInverseChart_pushforward G g μ hμ q]
    exact hf.restrict
  exact ((hfmap.comp_aemeasurable (actualInverseChart_aemeasurable G g μ hμ q)).smul_measure R).mono_measure hmeasure

theorem actualInverseChart_image_eq_source_inter
    (q : ASDGeometry.Complement G) (C : Set (Model 4))
    (hsub : C ⊆ (extChartAt (𝓡 4) q).target) :
    (extChartAt (𝓡 4) q).symm '' C =
      (extChartAt (𝓡 4) q) ⁻¹' C ∩ (extChartAt (𝓡 4) q).source := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨by
      change (extChartAt (𝓡 4) q) ((extChartAt (𝓡 4) q).symm z) ∈ C
      rw [(extChartAt (𝓡 4) q).right_inv (hsub hz)]
      exact hz,
      (extChartAt (𝓡 4) q).map_target (hsub hz)⟩
  · rintro ⟨hx,hxs⟩
    exact ⟨(extChartAt (𝓡 4) q) x,hx,(extChartAt (𝓡 4) q).left_inv hxs⟩

theorem actualInverseChart_image_restrict_eq
    (q : ASDGeometry.Complement G) (C : Set (Model 4))
    (hsub : C ⊆ (extChartAt (𝓡 4) q).target) :
    (μ.restrict (extChartAt (𝓡 4) q).source).restrict ((extChartAt (𝓡 4) q) ⁻¹' C) =
      μ.restrict ((extChartAt (𝓡 4) q).symm '' C) := by
  rw [Measure.restrict_restrict' (isOpen_extChartAt_source q).measurableSet,
    actualInverseChart_image_eq_source_inter G q C hsub]

end KnotHolonomy.ContractRevision20261020.NativeMetricVolume
