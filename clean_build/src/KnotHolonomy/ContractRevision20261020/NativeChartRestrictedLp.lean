import KnotHolonomy.ContractRevision20261020.NativeChartLpUpper

/-! Exact original-measure form of a compact chart Lp estimate. The measure
on the manifold is literally the restriction of the ORIGINAL mu to the chart
source and chart preimage of C. The inverse-chart pushforward is proved equal
to that restriction before any norm or convergence transfer. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeMetricVolume
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
  (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
local instance nativeRestrictedChartMeasurable : MeasurableSpace (ASDGeometry.Complement G) :=
  borel (ASDGeometry.Complement G)
local instance nativeRestrictedChartBorel : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩

theorem actualInverseChart_restricted_pushforward
    (hμ : ASDGeometry.MetricVolumeCondition G g μ) (q : ASDGeometry.Complement G)
    (C : Set (Model 4)) (hC : MeasurableSet C) :
    Measure.map (extChartAt (𝓡 4) q).symm
      ((Measure.map (extChartAt (𝓡 4) q) (μ.restrict (extChartAt (𝓡 4) q).source)).restrict C) =
      (μ.restrict (extChartAt (𝓡 4) q).source).restrict ((extChartAt (𝓡 4) q) ⁻¹' C) := by
  have hf := actualChart_aemeasurable G μ q
  have hi := (actualInverseChart_aemeasurable G g μ hμ q).restrict (s := C)
  rw [Measure.restrict_map_of_aemeasurable hf hC] at hi ⊢
  rw [hi.map_map_of_aemeasurable (hf.restrict (s := (extChartAt (𝓡 4) q) ⁻¹' C))]
  have hleft : (extChartAt (𝓡 4) q).symm ∘ extChartAt (𝓡 4) q =ᵐ[
      (μ.restrict (extChartAt (𝓡 4) q).source).restrict ((extChartAt (𝓡 4) q) ⁻¹' C)] id := by
    apply ae_restrict_of_ae
    filter_upwards [ae_restrict_mem (isOpen_extChartAt_source q).measurableSet] with x hx
    exact (extChartAt (𝓡 4) q).left_inv hx
  rw [Measure.map_congr hleft, Measure.map_id]

theorem actualCompactChart_eLpNorm_native_restrict_bound
    (hμ : ASDGeometry.MetricVolumeCondition G g μ) (q : ASDGeometry.Complement G)
    (C : Set (Model 4)) (hC : IsCompact C) (hsub : C ⊆ (extChartAt (𝓡 4) q).target)
    (p : ℝ≥0∞) {B : Type*} [NormedAddCommGroup B] :
    ∃ L : ℝ≥0∞, L ≠ ⊤ ∧ ∀ f : ASDGeometry.Complement G → B,
      AEStronglyMeasurable f μ →
      eLpNorm f p ((μ.restrict (extChartAt (𝓡 4) q).source).restrict
        ((extChartAt (𝓡 4) q) ⁻¹' C)) ≤
      L * eLpNorm (fun z => f ((extChartAt (𝓡 4) q).symm z)) p (volume.restrict C) := by
  obtain ⟨L, hL, hbound⟩ := actualCompactChart_eLpNorm_upper_bound G g μ hμ q C hC hsub p (B := B)
  refine ⟨L,hL,?_⟩
  intro f hf
  have hfm : AEStronglyMeasurable f
      (Measure.map (extChartAt (𝓡 4) q).symm
        ((Measure.map (extChartAt (𝓡 4) q) (μ.restrict (extChartAt (𝓡 4) q).source)).restrict C)) := by
    rw [actualInverseChart_restricted_pushforward G g μ hμ q C hC.measurableSet]
    exact hf.restrict.restrict
  have heq := eLpNorm_map_measure (p := p) hfm
    ((actualInverseChart_aemeasurable G g μ hμ q).restrict (s := C))
  rw [actualInverseChart_restricted_pushforward G g μ hμ q C hC.measurableSet] at heq
  rw [heq]
  exact hbound _

theorem actualCompactChart_native_restrict_tendsto
    (hμ : ASDGeometry.MetricVolumeCondition G g μ) (q : ASDGeometry.Complement G)
    (C : Set (Model 4)) (hC : IsCompact C) (hsub : C ⊆ (extChartAt (𝓡 4) q).target)
    (p : ℝ≥0∞) {B : Type*} [NormedAddCommGroup B]
    (f : ℕ → ASDGeometry.Complement G → B) (a : ASDGeometry.Complement G → B)
    (hf : ∀ N, AEStronglyMeasurable (f N) μ) (ha : AEStronglyMeasurable a μ)
    (hconv : Tendsto (fun N => eLpNorm
      (fun z => (f N - a) ((extChartAt (𝓡 4) q).symm z)) p (volume.restrict C))
      atTop (𝓝 0)) :
    Tendsto (fun N => eLpNorm (f N - a) p
      ((μ.restrict (extChartAt (𝓡 4) q).source).restrict ((extChartAt (𝓡 4) q) ⁻¹' C)))
      atTop (𝓝 0) := by
  obtain ⟨L,hL,hbound⟩ := actualCompactChart_eLpNorm_native_restrict_bound G g μ hμ q C hC hsub p
    (B := B)
  have hright : Tendsto (fun N => L * eLpNorm
      (fun z => (f N - a) ((extChartAt (𝓡 4) q).symm z)) p (volume.restrict C))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hconv (Or.inr hL)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hright
    (fun _ => bot_le) (fun N => hbound (f N - a) ((hf N).sub ha))

theorem actualCompactChart_native_restrict_memLp
    (hμ : ASDGeometry.MetricVolumeCondition G g μ) (q : ASDGeometry.Complement G)
    (C : Set (Model 4)) (hC : IsCompact C) (hsub : C ⊆ (extChartAt (𝓡 4) q).target)
    (p : ℝ≥0∞) {B : Type*} [NormedAddCommGroup B]
    (f : ASDGeometry.Complement G → B) (hf : AEStronglyMeasurable f μ)
    (hlocal : MemLp (fun z => f ((extChartAt (𝓡 4) q).symm z)) p (volume.restrict C)) :
    MemLp f p ((μ.restrict (extChartAt (𝓡 4) q).source).restrict
      ((extChartAt (𝓡 4) q) ⁻¹' C)) := by
  obtain ⟨L,hL,hbound⟩ := actualCompactChart_eLpNorm_native_restrict_bound G g μ hμ q C hC hsub p
    (B := B)
  exact (hbound f hf).trans_lt (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hL) hlocal)

end KnotHolonomy.ContractRevision20261020.NativeMetricVolume
