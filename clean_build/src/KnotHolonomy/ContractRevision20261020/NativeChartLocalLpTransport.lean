import KnotHolonomy.ContractRevision20261020.NativeChartRestrictedLp

/-! Local Lp in a fixed chart implies local Lp of the SAME function on the
literal original double restriction. The actual chart and its left inverse
also derive the needed local measurability; no global measurability is assumed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal
namespace KnotHolonomy.ContractRevision20261020.NativeMetricVolume
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
  (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
local instance nativeChartLocalLpTransportMeasurable :
    MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
local instance nativeChartLocalLpTransportBorel :
    BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩

theorem actualCompactChart_local_native_memLp
    (hμ : ASDGeometry.MetricVolumeCondition G g μ) (q : ASDGeometry.Complement G)
    (C : Set (Model 4)) (hC : IsCompact C) (hsub : C ⊆ (extChartAt (𝓡 4) q).target)
    (p : ℝ≥0∞) {B : Type*} [NormedAddCommGroup B]
    (f : ASDGeometry.Complement G → B)
    (hlocal : MemLp (fun z => f ((extChartAt (𝓡 4) q).symm z)) p (volume.restrict C)) :
    MemLp f p ((μ.restrict (extChartAt (𝓡 4) q).source).restrict
      ((extChartAt (𝓡 4) q) ⁻¹' C)) := by
  obtain ⟨L,hL,hbound⟩ := actualCompactChart_eLpNorm_upper_bound
    G g μ hμ q C hC hsub p (B := B)
  have hlp : MemLp (fun z => f ((extChartAt (𝓡 4) q).symm z)) p
      ((Measure.map (extChartAt (𝓡 4) q) (μ.restrict (extChartAt (𝓡 4) q).source)).restrict C) :=
    (hbound _).trans_lt (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hL) hlocal)
  have hchart := actualChart_aemeasurable G μ q
  rw [Measure.restrict_map_of_aemeasurable hchart hC.measurableSet] at hlp
  have hcomp := hlp.comp_of_map (hchart.restrict (s := (extChartAt (𝓡 4) q) ⁻¹' C))
  have heq : (fun z => f ((extChartAt (𝓡 4) q).symm z)) ∘ (extChartAt (𝓡 4) q) =ᵐ[
      (μ.restrict (extChartAt (𝓡 4) q).source).restrict ((extChartAt (𝓡 4) q) ⁻¹' C)] f := by
    apply ae_restrict_of_ae
    filter_upwards [ae_restrict_mem (isOpen_extChartAt_source q).measurableSet] with x hx
    exact congrArg f ((extChartAt (𝓡 4) q).left_inv hx)
  exact (memLp_congr_ae heq).mp hcomp

theorem actualCompactChart_local_native_integrable
    (hμ : ASDGeometry.MetricVolumeCondition G g μ) (q : ASDGeometry.Complement G)
    (C : Set (Model 4)) (hC : IsCompact C) (hsub : C ⊆ (extChartAt (𝓡 4) q).target)
    {B : Type*} [NormedAddCommGroup B] (f : ASDGeometry.Complement G → B)
    (hlocal : Integrable (fun z => f ((extChartAt (𝓡 4) q).symm z)) (volume.restrict C)) :
    Integrable f ((μ.restrict (extChartAt (𝓡 4) q).source).restrict
      ((extChartAt (𝓡 4) q) ⁻¹' C)) := by
  rw [← memLp_one_iff_integrable] at hlocal ⊢
  exact actualCompactChart_local_native_memLp G g μ hμ q C hC hsub 1 f hlocal

end KnotHolonomy.ContractRevision20261020.NativeMetricVolume
