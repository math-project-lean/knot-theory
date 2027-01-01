import CompletionPhysicalBoundary
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
open Set Function Filter Topology MeasureTheory UniformSpace
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
universe u
variable {R:Type u} [MeasurableSpace R]

def PhysicalCompletedMeasure (A:EMetricSpace R) (m:Measure R):Prop:=
  letI:=A
  letI : MeasurableSpace (Completion R):=borel _
  ∃ z:Measure (Completion R), IsFiniteMeasure z ∧ Measure.IsOpenPosMeasure z ∧
    IsOpenEmbedding (fun a:R=>(a:Completion R)) ∧
    MeasurePreserving (fun a:R=>(a:Completion R)) m z ∧
    Measure.comap (fun a:R=>(a:Completion R)) z=m ∧
    z (range (fun a:R=>(a:Completion R)))ᶜ=0 ∧
    ∀ U:Set (Completion R), MeasurableSet U → z U=m ((fun a:R=>(a:Completion R)) ⁻¹' U)

theorem physicalCompletedMeasure_basic [A:EMetricSpace R] [BorelSpace R] [LocallyCompactSpace R]
    (m:Measure R) [IsFiniteMeasure m] [Measure.IsOpenPosMeasure m] : PhysicalCompletedMeasure A m := by
  letI : MeasurableSpace (Completion R):=borel _
  letI : BorelSpace (Completion R):=⟨rfl⟩
  exact ⟨completionPhysicalMeasure m,completionPhysicalMeasure_finite m,completionPhysicalMeasure_fullSupport m,
    completionPhysical_openEmbedding,⟨(Completion.continuous_coe R).measurable,rfl⟩,
    completionPhysicalMeasure_comap m,completionPhysicalMeasure_boundary_null m,completionPhysicalMeasure_apply m⟩
theorem physicalCompletedMeasure_of_compatible [T:TopologicalSpace R] [b:BorelSpace R]
    [lc:LocallyCompactSpace R] (A:EMetricSpace R)
    (atop:A.toPseudoEMetricSpace.toUniformSpace.toTopologicalSpace=T) (m:Measure R)
    (fr:IsFiniteMeasure m) (pf:Measure.IsOpenPosMeasure m): PhysicalCompletedMeasure A m :=
  @physicalCompletedMeasure_basic R _ A (atop.symm ▸ b) (atop.symm ▸ lc) m fr (atop.symm ▸ pf)
#print axioms physicalCompletedMeasure_of_compatible
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
