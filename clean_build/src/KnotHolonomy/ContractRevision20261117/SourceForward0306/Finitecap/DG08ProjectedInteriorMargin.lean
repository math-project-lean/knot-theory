import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08InteriorByProjection
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function Metric CategoryTheory AlgebraicTopology
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceCapBranchedCarrier SourceCapBranchedTopology SourceActualCapInteriorModel GC01

variable {M : Type} [TopologicalSpace M] [CompactSpace M]

/-- A compact map into the strict physical interior has one positive
physical radius margin, not a variable margin at each point. This works
for a whole compact prism as well as for either membrane sheet. -/
theorem uniformPhysicalInteriorMargin
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
    (f : C(M,CapFilledCarrier x d n))
    (hf : ∀ z, ‖(capBranchedProjection x d n (f z)).val‖ < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z,
      ‖(capBranchedProjection x d n (f z)).val‖ ≤ 1-ε := by
  by_cases h : Nonempty M
  · let r : M → ℝ := fun z => ‖(capBranchedProjection x d n (f z)).val‖
    have hr : Continuous r :=
      ((continuous_subtype_val.comp (capBranchedProjection_continuous x d n)).comp f.continuous).norm
    have hn : (Set.univ : Set M).Nonempty := h.elim (fun a => ⟨a,Set.mem_univ _⟩)
    obtain ⟨a,_,ha⟩ := isCompact_univ.exists_isMaxOn hn hr.continuousOn
    refine ⟨1-r a,sub_pos.mpr (hf a),fun z => ?_⟩
    rw [sub_sub_cancel]
    exact ha (Set.mem_univ z)
  · exact ⟨1,zero_lt_one,fun z => False.elim (h ⟨z⟩)⟩

#print axioms uniformPhysicalInteriorMargin
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
