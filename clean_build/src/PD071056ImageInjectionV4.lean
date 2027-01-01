import PD071056AmbientImageRedex
import PD071056CofinalEquivReadback
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
open DG01

abbrev ambientDiagramOf (Y : TopCat.{0}) (U : Set Y) (q : ℕ) (K : AmbientSupportIndex Y U) :
    AmbientDiagramStage Y U q K →ₗ[ℚ] ambientDiagramLimit Y U q := by
  let : DecidableEq (AmbientSupportIndex Y U) := ambientDiagramIndexDecidableEq Y U
  exact Module.DirectLimit.of ℚ (AmbientSupportIndex Y U) (AmbientDiagramStage Y U q)
    (ambientDiagramTransition Y U q) K

def ambientImageOf (Y : TopCat.{0}) (U : Set Y) (q : ℕ)
    (K : CompactSupportIndex (TopCat.of U)) : AmbientOpenStage Y U q K →ₗ[ℚ] ambientDiagramLimit Y U q :=
  (ambientDiagramOf Y U q (ambientSupportImage Y U K)).comp (ambientImageStageEquiv Y U q K).toLinearMap

/-- The exact canonical reindex map sends an original stage to its literal compact image. -/
theorem ambientOpenDiagramEquiv_stage (Y : TopCat.{0}) (U : Set Y) (q : ℕ)
    (K : CompactSupportIndex (TopCat.of U)) :
    (ambientOpenDiagramEquiv Y U q).toLinearMap.comp (ambientOpenOf Y U q K) = ambientImageOf Y U q K := by
  let : DecidableEq (AmbientSupportIndex Y U) := ambientDiagramIndexDecidableEq Y U
  let : DecidableEq (CompactSupportIndex (TopCat.of U)) := supportIndexDecidableEq _
  let : Nonempty (CompactSupportIndex (TopCat.of U)) := supportIndexNonempty _
  let : IsDirectedOrder (CompactSupportIndex (TopCat.of U)) := supportIndexDirected _
  let : Nonempty (AmbientSupportIndex Y U) := ambientDiagramIndexNonempty Y U
  let : IsDirectedOrder (AmbientSupportIndex Y U) := ambientDiagramIndexDirected Y U
  let : DirectedSystem (AmbientDiagramStage Y U q) (fun {_ _} h => ambientDiagramTransition Y U q _ _ h) := ambientDiagramDirectedSystem Y U q
  apply LinearMap.ext
  intro x
  unfold ambientOpenDiagramEquiv
  exact cofinalReindexEquiv_of (AmbientDiagramStage Y U q) (ambientDiagramTransition Y U q)
    (⟨ambientSupportOrderIso Y U,(ambientSupportOrderIso Y U).monotone⟩)
    (by intro i; exact ⟨(ambientSupportOrderIso Y U).symm i,le_of_eq ((ambientSupportOrderIso Y U).apply_symm_apply i).symm⟩) K
    ((ambientImageStageEquiv Y U q K).toLinearMap x)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
