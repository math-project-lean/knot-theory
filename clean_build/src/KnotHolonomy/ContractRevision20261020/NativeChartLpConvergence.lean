import KnotHolonomy.ContractRevision20261020.PositiveWeightCompactChartLp
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Transfer of an actual original global L2 limit to the SAME coefficient
function on a compact part of the literal inverse chart. The original metric
volume condition supplies the finite measure comparison constant. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Filter
open scoped Topology ENNReal Manifold

namespace KnotHolonomy.ContractRevision20261020.NativeMetricVolume
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
  (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
local instance nativeChartConvergenceMeasurable : MeasurableSpace (ASDGeometry.Complement G) :=
  borel (ASDGeometry.Complement G)

theorem actualCompactChart_eLpNorm_pullback_tendsto
    (hμ : ASDGeometry.MetricVolumeCondition G g μ) (q : ASDGeometry.Complement G)
    (C : Set (Model 4)) (hC : IsCompact C) (hsub : C ⊆ (extChartAt (𝓡 4) q).target)
    {B : Type*} [NormedAddCommGroup B]
    (f : ℕ → ASDGeometry.Complement G → B) (a : ASDGeometry.Complement G → B)
    (hf : ∀ N, AEStronglyMeasurable (f N) μ) (ha : AEStronglyMeasurable a μ)
    (hconv : Tendsto (fun N => eLpNorm (f N - a) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun N => eLpNorm
      (fun z => (f N - a) ((extChartAt (𝓡 4) q).symm z)) 2 (volume.restrict C))
      atTop (𝓝 0) := by
  obtain ⟨L, hL, hbound⟩ := actualCompactChart_eLpNorm_pullback_le G g μ hμ q C hC hsub
    (B := B)
  have hright : Tendsto (fun N => L * eLpNorm (f N - a) 2 μ) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hconv (Or.inr hL)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hright
    (fun _ => bot_le) (fun N => hbound (f N - a) ((hf N).sub ha))

theorem actualCompactChart_pullback_tendstoInMeasure
    (hμ : ASDGeometry.MetricVolumeCondition G g μ) (q : ASDGeometry.Complement G)
    (C : Set (Model 4)) (hC : IsCompact C) (hsub : C ⊆ (extChartAt (𝓡 4) q).target)
    {B : Type*} [NormedAddCommGroup B]
    (f : ℕ → ASDGeometry.Complement G → B) (a : ASDGeometry.Complement G → B)
    (hf : ∀ N, AEStronglyMeasurable (f N) μ) (ha : AEStronglyMeasurable a μ)
    (hconv : Tendsto (fun N => eLpNorm (f N - a) 2 μ) atTop (𝓝 0)) :
    TendstoInMeasure (volume.restrict C)
      (fun N z => f N ((extChartAt (𝓡 4) q).symm z)) atTop
      (fun z => a ((extChartAt (𝓡 4) q).symm z)) :=
  tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (actualCompactChart_eLpNorm_pullback_tendsto G g μ hμ q C hC hsub f a hf ha hconv)

end KnotHolonomy.ContractRevision20261020.NativeMetricVolume
