import KnotHolonomy.ContractRevision20261020.PositiveWeightCompactChartLp
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! Localize the already verified actual inverse-chart L2 comparison to
the literal inverse image of its compact coordinate set.  The coefficient
function itself is unchanged on that set. -/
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
local instance nativeLocalizedChartLpMeasurable : MeasurableSpace (ASDGeometry.Complement G) :=
  borel (ASDGeometry.Complement G)
local instance nativeLocalizedChartLpBorel : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩

theorem actualCompactChart_eLpNorm_pullback_le_local
    (hμ : ASDGeometry.MetricVolumeCondition G g μ) (q : ASDGeometry.Complement G)
    (C : Set (Model 4)) (hC : IsCompact C) (hsub : C ⊆ (extChartAt (𝓡 4) q).target)
    {B : Type*} [NormedAddCommGroup B] :
    ∃ L : ℝ≥0∞, L ≠ ⊤ ∧ ∀ f : ASDGeometry.Complement G → B,
      AEStronglyMeasurable f μ →
      eLpNorm (fun z => f ((extChartAt (𝓡 4) q).symm z)) 2 (volume.restrict C) ≤
        L * eLpNorm f 2 (μ.restrict ((extChartAt (𝓡 4) q).symm '' C)) := by
  obtain ⟨L,hL,hbound⟩ := actualCompactChart_eLpNorm_pullback_le G g μ hμ q C hC hsub
    (B := B)
  have hS : MeasurableSet ((extChartAt (𝓡 4) q).symm '' C) :=
    (hC.image_of_continuousOn ((continuousOn_extChartAt_symm (I := 𝓡 4) q).mono hsub)).measurableSet
  refine ⟨L,hL,?_⟩
  intro f hf
  have heq : (fun z => f ((extChartAt (𝓡 4) q).symm z)) =ᵐ[volume.restrict C]
      (fun z => ((extChartAt (𝓡 4) q).symm '' C).indicator f
        ((extChartAt (𝓡 4) q).symm z)) := by
    filter_upwards [ae_restrict_mem hC.measurableSet] with z hz
    exact (indicator_of_mem (mem_image_of_mem _ hz) f).symm
  calc
    _ = eLpNorm (fun z => ((extChartAt (𝓡 4) q).symm '' C).indicator f
        ((extChartAt (𝓡 4) q).symm z)) 2 (volume.restrict C) := eLpNorm_congr_ae heq
    _ ≤ L * eLpNorm (((extChartAt (𝓡 4) q).symm '' C).indicator f) 2 μ :=
      hbound _ (hf.indicator hS)
    _ = _ := by rw [eLpNorm_indicator_eq_eLpNorm_restrict hS]

end KnotHolonomy.ContractRevision20261020.NativeMetricVolume
