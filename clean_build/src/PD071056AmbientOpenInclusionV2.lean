import PD071056ActualAmbientReindexV2
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056

def ambientSupportWeaken {Y : TopCat.{0}} {U W : Set Y} (h : U ⊆ W) :
    AmbientSupportIndex Y U →o AmbientSupportIndex Y W where
  toFun K := ⟨K.val,K.property.trans h⟩
  monotone' _ _ hKL := hKL

/-- On original relative cohomology this simply regards the same compact support in the larger open. -/
def ambientOpenInclusion (Y : TopCat.{0}) {U W : Set Y} (h : U ⊆ W) (q : ℕ) :
    ambientDiagramLimit Y U q →ₗ[ℚ] ambientDiagramLimit Y W q := by
  let : DecidableEq (AmbientSupportIndex Y U) := ambientDiagramIndexDecidableEq Y U
  let : DecidableEq (AmbientSupportIndex Y W) := ambientDiagramIndexDecidableEq Y W
  refine Module.DirectLimit.lift ℚ (AmbientSupportIndex Y U) (AmbientDiagramStage Y U q)
    (ambientDiagramTransition Y U q)
    (fun K => Module.DirectLimit.of ℚ (AmbientSupportIndex Y W) (AmbientDiagramStage Y W q)
      (ambientDiagramTransition Y W q) (ambientSupportWeaken h K)) ?_
  intro K L hKL x
  exact Module.DirectLimit.of_f (hij:=show ambientSupportWeaken h K ≤ ambientSupportWeaken h L from hKL)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
