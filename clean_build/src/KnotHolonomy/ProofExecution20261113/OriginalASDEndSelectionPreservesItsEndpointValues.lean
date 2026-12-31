import KnotHolonomy.ProofExecution20261113.Original0306Assumption

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDEndSelectionPreservesItsEndpointValues

open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013

universe u

/-- Selecting the end geometry and the corresponding native end connection preserves
geometry admission and the weighted endpoint relations on the very same solution. -/
theorem the_same_original_endpoint_values_survive_an_end_only_selection
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (H : ASDWeightedGauge.EndGeometry S.bundle)
    (D : ASDWeightedGauge.NativeEndConnection S.bundle H S.reference.val.val)
    (δ : Bool → ℝ) (φ : ASDGeometry.Complement S.completion → ℝ) :
    let R : ASDSetup.Raw.{u} disk ν omega := { S with endGeometry := H, nativeEnd := D }
    let Sw := EndpointIndexContracts.withWeight S δ φ
    let Rw := EndpointIndexContracts.withWeight R δ φ
    (R.GeometryConditions ↔ S.GeometryConditions) ∧
    (ASDNormalConventions.PositiveNormalConvention R ↔
      ASDNormalConventions.PositiveNormalConvention S) ∧
    (EndpointIndexContracts.AbelianBoundary R ↔ EndpointIndexContracts.AbelianBoundary S) ∧
    (KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions Rw
        (fun _ => True) ↔
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions Sw
        (fun _ => True)) ∧
    ∀ (T : EndpointIndexContracts.TopologyData disk) (a : Sw.Solution) (i : ℤ) (κ l r : ℝ),
      (Rw.IndexRelation a.val i ↔ Sw.IndexRelation a.val i) ∧
      (T.PhysicalNumbersRelation Rw a.val κ l ↔ T.PhysicalNumbersRelation Sw a.val κ l) ∧
      (T.DefectRelation Rw a.val r ↔ T.DefectRelation Sw a.val r) := by
  dsimp only
  refine ⟨?_, Iff.rfl, Iff.rfl, Iff.rfl, ?_⟩
  · constructor <;> intro h <;>
      exact ⟨h.order_admissible, h.metric, h.volume, h.ambient_smooth, h.ambient_su2,
        h.parallelReduction, h.angular, h.normalReference, h.ends, h.atlasReduction,
        h.coverConnection⟩
  · intro T a i κ l r
    exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

#print axioms the_same_original_endpoint_values_survive_an_end_only_selection

end KnotHolonomy.ProofExecution20261113.OriginalASDEndSelectionPreservesItsEndpointValues
