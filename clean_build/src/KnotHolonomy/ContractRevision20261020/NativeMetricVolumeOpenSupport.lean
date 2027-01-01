import KnotHolonomy.ContractRevision20261020.NativeChartMeasureTransfer
import Mathlib.MeasureTheory.Measure.OpenPos

/-! The ORIGINAL metric-volume law forces positivity on every nonempty
open physical set. Thus a continuous local representative of one original
a.e. class is pointwise unique. No independent support assumption on the
given measure is added. -/
noncomputable section
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeMetricVolume
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
  (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
local instance nativeMetricVolumeOpenSupportMeasurable : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
local instance nativeMetricVolumeOpenSupportBorel : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩

theorem actualMetricVolume_isOpenPosMeasure
    (hμ : ASDGeometry.MetricVolumeCondition G g μ) : Measure.IsOpenPosMeasure μ := by
  constructor
  intro U hU hne hzero
  obtain ⟨q,hq⟩ := hne
  have hnot : ∀ᵐ x ∂μ, x ∉ U := by
    simpa only [ae_iff,not_not,Set.setOf_mem_eq] using hzero
  have hchart := (actualChart_predicate_ae_iff G g μ hμ q (fun x => x ∉ U)).mp
    (ae_restrict_of_ae hnot)
  rw [ae_restrict_iff' (isOpen_extChartAt_target q).measurableSet] at hchart
  let V := (extChartAt (𝓡 4) q).target ∩ (extChartAt (𝓡 4) q).symm ⁻¹' U
  have hV : IsOpen V :=
    (continuousOn_extChartAt_symm q).isOpen_inter_preimage (isOpen_extChartAt_target q) hU
  have hqV : extChartAt (𝓡 4) q q ∈ V := by
    refine ⟨mem_extChartAt_target q,?_⟩
    simpa only [Set.mem_preimage,(extChartAt (𝓡 4) q).left_inv (mem_extChartAt_source q)] using hq
  have hnotV : ∀ᵐ z ∂(volume : Measure (Model 4)), z ∉ V := by
    filter_upwards [hchart] with z hz
    intro hzV
    exact hz hzV.1 hzV.2
  have hnull : (volume : Measure (Model 4)) V = 0 := by
    simpa only [ae_iff,not_not,Set.setOf_mem_eq] using hnotV
  exact hV.measure_ne_zero volume ⟨_,hqV⟩ hnull

#print axioms actualMetricVolume_isOpenPosMeasure

end KnotHolonomy.ContractRevision20261020.NativeMetricVolume
