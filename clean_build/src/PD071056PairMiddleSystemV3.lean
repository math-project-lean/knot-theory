import PD071056PairSupportIndex
import PD071056BoundaryZeros
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
open DG01

abbrev PairMiddleObject (Y : TopCat.{0}) (U V : Set Y) (q : ℕ)
    (p : SupportPairIndex Y U V) : ModuleCat ℚ :=
  supportCohomology Y coeff p.1.val.val q ⊞ supportCohomology Y coeff p.2.val.val q
abbrev PairMiddleStage (Y : TopCat.{0}) (U V : Set Y) (q : ℕ)
    (p : SupportPairIndex Y U V) : Type := PairMiddleObject Y U V q p

def pairMiddleTransition (Y : TopCat.{0}) (U V : Set Y) (q : ℕ)
    (p r : SupportPairIndex Y U V) (h : p ≤ r) :
    PairMiddleStage Y U V q p →ₗ[ℚ] PairMiddleStage Y U V q r :=
  (biprod.map (supportCohomologyMap coeff q h.1)
    (supportCohomologyMap coeff q h.2)).hom

instance pairMiddleDirectedSystem (Y : TopCat.{0}) (U V : Set Y) (q : ℕ) :
    DirectedSystem (PairMiddleStage Y U V q)
      (fun {_ _} h => pairMiddleTransition Y U V q _ _ h) where
  map_self := by
    intro p z
    have h : biprod.map (supportCohomologyMap coeff q (show p.1.val.val ⊆ p.1.val.val from le_rfl))
        (supportCohomologyMap coeff q (show p.2.val.val ⊆ p.2.val.val from le_rfl)) =
        𝟙 (PairMiddleObject Y U V q p) := by
      rw [supportCohomologyMap_id,supportCohomologyMap_id]
      apply biprod.hom_ext <;> simp only [biprod.map_fst,biprod.map_snd,Category.id_comp,Category.comp_id]
    exact congrArg (fun f => f.hom z) h
  map_map := by
    intro s r p h j z
    have e : biprod.map (supportCohomologyMap coeff q h.1) (supportCohomologyMap coeff q h.2) ≫
        biprod.map (supportCohomologyMap coeff q j.1) (supportCohomologyMap coeff q j.2) =
        biprod.map (supportCohomologyMap coeff q (le_trans h.1 j.1))
          (supportCohomologyMap coeff q (le_trans h.2 j.2)) := by
      apply biprod.hom_ext
      · rw [Category.assoc,biprod.map_fst,← Category.assoc,biprod.map_fst,Category.assoc,supportCohomologyMap_comp,biprod.map_fst]
      · rw [Category.assoc,biprod.map_snd,← Category.assoc,biprod.map_snd,Category.assoc,supportCohomologyMap_comp,biprod.map_snd]
    exact congrArg (fun f => f.hom z) e
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
