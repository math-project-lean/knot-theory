import PD071056AmbientDiagram
import PD071056CofinalReindexEquivV4
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
open DG01

/-- The earlier intrinsic-indexed ambient diagram is reindexed by the proved actual compact-support order isomorphism. -/
def ambientOpenDiagramEquiv (Y : TopCat.{0}) (U : Set Y) (q : ℕ) :
    ambientOpenCohomology Y U q ≃ₗ[ℚ] ambientDiagramLimit Y U q := by
  let : DecidableEq (AmbientSupportIndex Y U) := ambientDiagramIndexDecidableEq Y U
  let : DecidableEq (CompactSupportIndex (TopCat.of U)) := supportIndexDecidableEq _
  let : Nonempty (CompactSupportIndex (TopCat.of U)) := supportIndexNonempty _
  let : IsDirectedOrder (CompactSupportIndex (TopCat.of U)) := supportIndexDirected _
  let : Nonempty (AmbientSupportIndex Y U) := ambientDiagramIndexNonempty Y U
  let : IsDirectedOrder (AmbientSupportIndex Y U) := ambientDiagramIndexDirected Y U
  let : DirectedSystem (AmbientDiagramStage Y U q) (fun {_ _} h => ambientDiagramTransition Y U q _ _ h) := ambientDiagramDirectedSystem Y U q
  let e := ambientSupportOrderIso Y U
  let φ : CompactSupportIndex (TopCat.of U) →o AmbientSupportIndex Y U :=
    ⟨e, e.monotone⟩
  exact cofinalReindexEquiv (AmbientDiagramStage Y U q) (ambientDiagramTransition Y U q) φ (by
    intro K
    refine ⟨e.symm K,?_⟩
    exact le_of_eq (e.apply_symm_apply K).symm)

def intrinsicAmbientDiagramEquiv (Y : TopCat.{0}) [T2Space Y]
    (U : Set Y) (hU : IsOpen U) (q : ℕ) :
    compactSupportCohomology (TopCat.of U) coeff q ≃ₗ[ℚ] ambientDiagramLimit Y U q :=
  (intrinsicAmbientOpenEquiv Y U hU q).trans (ambientOpenDiagramEquiv Y U q)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
