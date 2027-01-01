import ExactR013Attachment733FullSupport
import OriginalR013FullAttachmentPointTrace
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology MeasureTheory UniformSpace
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
universe u
variable {R:Type u} [EMetricSpace R] [MeasurableSpace R] [BorelSpace R]
local instance : MeasurableSpace (Completion R):=borel _
local instance : BorelSpace (Completion R):=⟨rfl⟩
/-- The measured metric completion uses exactly the original measure, not a new volume form. -/
def completionPhysicalMeasure (m:Measure R) : Measure (Completion R):=
  Measure.map (fun a:R=>(a:Completion R)) m

theorem completionPhysicalMeasure_apply (m:Measure R) (U:Set (Completion R)) (hU:MeasurableSet U) :
    completionPhysicalMeasure m U = m ((fun a:R=>(a:Completion R)) ⁻¹' U) :=
  Measure.map_apply (Completion.continuous_coe R).measurable hU

omit [BorelSpace R] in
theorem completionPhysicalMeasure_finite (m:Measure R) [IsFiniteMeasure m] :
    IsFiniteMeasure (completionPhysicalMeasure m) := by unfold completionPhysicalMeasure; infer_instance

theorem completionPhysicalMeasure_fullSupport (m:Measure R) [Measure.IsOpenPosMeasure m] :
    Measure.IsOpenPosMeasure (completionPhysicalMeasure m) := by
  constructor
  intro U ho hu
  rw [completionPhysicalMeasure_apply m U ho.measurableSet]
  apply (ho.preimage (Completion.continuous_coe R)).measure_ne_zero m
  exact Completion.denseRange_coe.exists_mem_open ho hu

#print axioms completionPhysicalMeasure_apply
#print axioms completionPhysicalMeasure_finite
#print axioms completionPhysicalMeasure_fullSupport
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
