import PD071056AmbientGlobalReadbackV4
import PD071056CompactPairCofinalV2
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
open DG01

instance ambientDiagramIndexNonempty (Y : TopCat.{0}) (U : Set Y) : Nonempty (AmbientSupportIndex Y U) :=
  ⟨⟨⟨∅,isCompact_empty⟩,empty_subset U⟩⟩
instance ambientDiagramIndexDecidableEq (Y : TopCat.{0}) (U : Set Y) : DecidableEq (AmbientSupportIndex Y U) :=
  Classical.decEq _
instance ambientDiagramIndexDirected (Y : TopCat.{0}) (U : Set Y) : IsDirectedOrder (AmbientSupportIndex Y U) :=
  ⟨fun K L => ⟨⟨⟨K.val.val ∪ L.val.val,K.val.property.union L.val.property⟩,
    union_subset K.property L.property⟩,subset_union_left,subset_union_right⟩⟩

abbrev AmbientDiagramStage (Y : TopCat.{0}) (U : Set Y) (q : ℕ) (K : AmbientSupportIndex Y U) : Type :=
  supportCohomology Y coeff K.val.val q

def ambientDiagramTransition (Y : TopCat.{0}) (U : Set Y) (q : ℕ)
    (K L : AmbientSupportIndex Y U) (h : K ≤ L) :
    AmbientDiagramStage Y U q K →ₗ[ℚ] AmbientDiagramStage Y U q L :=
  (supportCohomologyMap coeff q (show K.val.val ⊆ L.val.val from h)).hom

instance ambientDiagramDirectedSystem (Y : TopCat.{0}) (U : Set Y) (q : ℕ) :
    DirectedSystem (AmbientDiagramStage Y U q) (fun {_ _} h => ambientDiagramTransition Y U q _ _ h) where
  map_self := by
    intro K x
    exact congrArg (fun f : supportCohomology Y coeff K.val.val q ⟶
      supportCohomology Y coeff K.val.val q => f.hom x) (supportCohomologyMap_id Y coeff q K.val.val)
  map_map := by
    intro N L K h j x
    exact congrArg (fun f : supportCohomology Y coeff K.val.val q ⟶
      supportCohomology Y coeff N.val.val q => f.hom x)
      (supportCohomologyMap_comp coeff q (show K.val.val ⊆ L.val.val from h)
        (show L.val.val ⊆ N.val.val from j))

abbrev ambientDiagramLimit (Y : TopCat.{0}) (U : Set Y) (q : ℕ) : Type := by
  let : DecidableEq (AmbientSupportIndex Y U) := ambientDiagramIndexDecidableEq Y U
  exact Module.DirectLimit (AmbientDiagramStage Y U q) (ambientDiagramTransition Y U q)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
