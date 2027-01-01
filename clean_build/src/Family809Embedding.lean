import Registry809ActualFieldsV2
noncomputable section
set_option autoImplicit false
open Set Function
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Registry809
universe u
/-- The order-one chart registration for an actual partial homeomorphism.
The physical callers must still supply the actual regular chart and projection. -/
def native949EmbeddingChart {M:Type u} [TopologicalSpace M]
 (j:OpenPartialHomeomorph (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) M) : Native949ChartData M where
 domain:=j.source
 domain_open:=j.open_source
 projection:=j
 projection_continuous:=j.continuousOn
 projection_open:=fun U hU hsub=>j.isOpen_image_of_subset_source hU hsub
 order:=1
 order_pos:=by decide
 deck:=fun _=>id
 deck_mem:=fun _ _ h=>h
 deck_zero:=fun _ _=>rfl
 deck_add:=fun _ _ _ _=>rfl
 deck_projection:=fun _ _ _=>rfl
 projection_fibres:=by
  intro x y hx hy
  constructor
  · intro h
    exact ⟨0,j.injOn hx hy h⟩
  · rintro ⟨g,hg⟩
    exact congrArg j hg
 deck_smooth:=fun _=>contDiffOn_id
 deckDerivative:=fun _ _=>ContinuousLinearEquiv.refl ℝ (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)
 deckDerivative_eq:=by
  intro g x hx
  exact ((hasFDerivAt_id x).hasFDerivWithinAt.fderivWithin (j.open_source.uniqueDiffOn x hx)).symm
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Registry809
