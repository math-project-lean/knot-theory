import PD081057LocalSupportClass
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024 PD07Reentry1056

theorem actual_local_cap_add (Y : TopCat.{0}) (K U : Set Y) (p q : ℕ)
    (a b : (relQ (subsetPair Y Kᶜ)).X p ⟶ coeff) :
    actualLocalCapMap Y K U p q (a+b) =
      actualLocalCapMap Y K U p q a + actualLocalCapMap Y K U p q b := by
  have : Mono ((qPush (subsetPair Y U).hom).f q) :=
    (ModuleCat.mono_iff_injective _).mpr (actual_subspace_chain_injective Y U q)
  apply (cancel_mono ((qPush (subsetPair Y U).hom).f q)).mp
  rw [Preadditive.add_comp,actualLocalCapMap_readback,actualLocalCapMap_readback,
    actualLocalCapMap_readback,Preadditive.comp_add,cap_add,Preadditive.comp_add]

theorem actual_local_homology_add (Y : TopCat.{0}) (K U : Set Y)
    (a b : (relQ (subsetPair Y Kᶜ)).X 2 ⟶ coeff)
    (ha : (relQ (subsetPair Y Kᶜ)).d 3 2 ≫ a = 0)
    (hb : (relQ (subsetPair Y Kᶜ)).d 3 2 ≫ b = 0) :
    actualLocalCapHom22 Y K U (a+b) (cocycle_add Y Kᶜ 2 a b ha hb) =
      actualLocalCapHom22 Y K U a ha + actualLocalCapHom22 Y K U b hb := by
  unfold actualLocalCapHom22
  have h : ShortComplex.homologyMap (actualLocalCapShort22 Y K U (a+b)
      (cocycle_add Y Kᶜ 2 a b ha hb)) =
      ShortComplex.homologyMap (actualLocalCapShort22 Y K U a ha) +
      ShortComplex.homologyMap (actualLocalCapShort22 Y K U b hb) := by
    rw [←ShortComplex.homologyMap_add]
    apply homologyMap_eq_of_middle _ _ 0 0
    simp only [comp_zero,zero_comp,zero_add]
    change actualLocalCapMap Y K U 2 2 (a+b) =
      actualLocalCapMap Y K U 2 2 a + actualLocalCapMap Y K U 2 2 b
    exact actual_local_cap_add Y K U 2 2 a b
  rw [h,Preadditive.add_comp,Preadditive.comp_add]
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
