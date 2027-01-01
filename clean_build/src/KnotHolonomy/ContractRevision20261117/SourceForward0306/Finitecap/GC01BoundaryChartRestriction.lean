import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01NativeBoundaryEncode
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

/-- Restrict an actual chart to its boundary locus, keeping its actual map and
actual inverse. Only the two locus readbacks are used, not a new chart axiom. -/
def boundaryChartRestriction {M H : Type*} [TopologicalSpace M] [TopologicalSpace H]
    (B : Set M) (C : Set H) (e : OpenPartialHomeomorph M H)
    (hf : ∀ b ∈ e.source, b ∈ B → e b ∈ C)
    (hg : ∀ z ∈ e.target, z ∈ C → e.symm z ∈ B) :
    ↥{b : B | b.val ∈ e.source} ≃ₜ ↥{z : C | z.val ∈ e.target} where
  toFun b := ⟨⟨e b.val.val,hf _ b.property b.val.property⟩,e.map_source b.property⟩
  invFun z := ⟨⟨e.symm z.val.val,hg _ z.property z.val.property⟩,e.map_target z.property⟩
  left_inv b := by
    apply Subtype.ext
    apply Subtype.ext
    exact e.left_inv b.property
  right_inv z := by
    apply Subtype.ext
    apply Subtype.ext
    exact e.right_inv z.property
  continuous_toFun := by
    have hb : Continuous (fun b : ↥{b : B | b.val ∈ e.source} => b.val.val) :=
      continuous_subtype_val.comp continuous_subtype_val
    have hc : Continuous (fun b : ↥{b : B | b.val ∈ e.source} => e b.val.val) :=
      e.continuousOn.comp_continuous hb (fun b => b.property)
    exact (hc.subtype_mk _).subtype_mk _
  continuous_invFun := by
    have hz : Continuous (fun z : ↥{z : C | z.val ∈ e.target} => z.val.val) :=
      continuous_subtype_val.comp continuous_subtype_val
    have hc : Continuous (fun z : ↥{z : C | z.val ∈ e.target} => e.symm z.val.val) :=
      e.symm.continuousOn.comp_continuous hz (fun z => z.property)
    exact (hc.subtype_mk _).subtype_mk _

theorem boundaryChartRestriction_source_open {M H : Type*}
    [TopologicalSpace M] [TopologicalSpace H]
    (B : Set M) (e : OpenPartialHomeomorph M H) :
    IsOpen {b : B | b.val ∈ e.source} := e.open_source.preimage continuous_subtype_val

theorem boundaryChartRestriction_target_open {M H : Type*}
    [TopologicalSpace M] [TopologicalSpace H]
    (C : Set H) (e : OpenPartialHomeomorph M H) :
    IsOpen {z : C | z.val ∈ e.target} := e.open_target.preimage continuous_subtype_val

#print axioms boundaryChartRestriction
#print axioms boundaryChartRestriction_source_open
#print axioms boundaryChartRestriction_target_open
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
