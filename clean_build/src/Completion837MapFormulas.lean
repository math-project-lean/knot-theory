import Completion837ActualEquiv
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
open Set Filter Function UniformSpace Topology
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
universe u v
variable {A : Type u} {B : Type v} [AA : EMetricSpace A] [BB : EMetricSpace B]
theorem completion837_actual_maps (e:A≃ᵢB) :
    letI := canonicalCompletedIntrinsicEMetric AA
    letI := canonicalCompletedIntrinsicEMetric BB
    (fun z=>completion837IsometryEquiv e z)=Completion.map e ∧
    (fun z=>(completion837IsometryEquiv e).symm z)=Completion.map e.symm := ⟨rfl,rfl⟩
#print axioms completion837_actual_maps
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
