import KnotHolonomy.ContractRevision20261020.NativeChartLocalLpTransport
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! The ORIGINAL metric measure is locally finite on the actual ordinary
complement. Its local finiteness is derived from the actual chart volume
law, rather than supplied as another hypothesis. -/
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
local instance nativeMetricLocalFinitenessMeasurable :
    MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
local instance nativeMetricLocalFinitenessBorel :
    BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩

theorem actualMetricVolume_isLocallyFiniteMeasure
    (hμ : ASDGeometry.MetricVolumeCondition G g μ) : IsLocallyFiniteMeasure μ := by
  constructor
  intro q
  obtain ⟨C,hC,hcenter,hCU⟩ := exists_compact_subset
    (isOpen_extChartAt_target (I := 𝓡 4) q) (mem_extChartAt_target (I := 𝓡 4) q)
  let Q : Set (ASDGeometry.Complement G) :=
    (extChartAt (𝓡 4) q) ⁻¹' C ∩ (extChartAt (𝓡 4) q).source
  have hQ : Q ∈ 𝓝 q := inter_mem
    ((continuousAt_extChartAt (I := 𝓡 4) q).preimage_mem_nhds
      (mem_interior_iff_mem_nhds.mp hcenter))
    ((isOpen_extChartAt_source q).mem_nhds (mem_extChartAt_source q))
  have h1 : Integrable (fun _ : Model 4 => (1 : ℝ)) (volume.restrict C) :=
    integrableOn_const hC.measure_lt_top.ne
  have hlocal := actualCompactChart_local_native_integrable G g μ hμ q C hC hCU
    (fun _ => (1 : ℝ)) h1
  have hi : IntegrableOn (fun _ : ASDGeometry.Complement G => (1 : ℝ)) Q μ := by
    simpa only [IntegrableOn,Q,
      Measure.restrict_restrict' (isOpen_extChartAt_source q).measurableSet] using hlocal
  refine ⟨Q,hQ,?_⟩
  simpa using (integrableOn_const_iff).mp hi

theorem actualMetricVolume_compact_lt_top
    (hμ : ASDGeometry.MetricVolumeCondition G g μ)
    (Q : Set (ASDGeometry.Complement G)) (hQ : IsCompact Q) : μ Q < ⊤ := by
  letI := actualMetricVolume_isLocallyFiniteMeasure G g μ hμ
  exact hQ.measure_lt_top

theorem actualMetricVolume_continuous_locallyIntegrable
    (hμ : ASDGeometry.MetricVolumeCondition G g μ)
    {B : Type*} [NormedAddCommGroup B]
    (f : ASDGeometry.Complement G → B) (hf : Continuous f) : LocallyIntegrable f μ := by
  letI := actualMetricVolume_isLocallyFiniteMeasure G g μ hμ
  exact hf.locallyIntegrable

end KnotHolonomy.ContractRevision20261020.NativeMetricVolume
