import PD071056AmbientOpenInclusionV2
import PD071056ImageInjectionV4
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056

theorem ambientOpenInclusion_of (Y : TopCat.{0}) {U W : Set Y} (h : U ⊆ W) (q : ℕ)
    (K : AmbientSupportIndex Y U) (x : AmbientDiagramStage Y U q K) :
    ambientOpenInclusion Y h q (ambientDiagramOf Y U q K x) =
      ambientDiagramOf Y W q (ambientSupportWeaken h K) x := by
  let : DecidableEq (AmbientSupportIndex Y U) := ambientDiagramIndexDecidableEq Y U
  let : DecidableEq (AmbientSupportIndex Y W) := ambientDiagramIndexDecidableEq Y W
  dsimp only [ambientOpenInclusion,ambientDiagramOf]
  exact Module.DirectLimit.lift_of _ _ x

theorem ambientOpenInclusion_id (Y : TopCat.{0}) (U : Set Y) (q : ℕ)
    (z : ambientDiagramLimit Y U q) : ambientOpenInclusion Y (Set.Subset.refl U) q z = z := by
  let : DecidableEq (AmbientSupportIndex Y U) := ambientDiagramIndexDecidableEq Y U
  obtain ⟨K,x,rfl⟩ := Module.DirectLimit.exists_of z
  exact ambientOpenInclusion_of Y (Set.Subset.refl U) q K x

theorem ambientOpenInclusion_comp (Y : TopCat.{0}) {U V W : Set Y}
    (h : U ⊆ V) (j : V ⊆ W) (q : ℕ) (z : ambientDiagramLimit Y U q) :
    ambientOpenInclusion Y j q (ambientOpenInclusion Y h q z) = ambientOpenInclusion Y (h.trans j) q z := by
  let : DecidableEq (AmbientSupportIndex Y U) := ambientDiagramIndexDecidableEq Y U
  obtain ⟨K,x,rfl⟩ := Module.DirectLimit.exists_of z
  change ambientOpenInclusion Y j q (ambientOpenInclusion Y h q (ambientDiagramOf Y U q K x)) = _
  rw [ambientOpenInclusion_of,ambientOpenInclusion_of,ambientOpenInclusion_of]
  rfl
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
