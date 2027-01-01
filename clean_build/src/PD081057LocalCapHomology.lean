import PD081057LocalCapShortV2
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024

def actualLocalCapHom22 (Y : TopCat.{0}) (K U : Set Y)
    (a : (relQ (subsetPair Y Kᶜ)).X 2 ⟶ coeff)
    (ha : (relQ (subsetPair Y Kᶜ)).d 3 2 ≫ a = 0) :
    (actualLocalSmallChains Y K U).homology 4 ⟶
      (awQChains (subsetPair Y U).left).homology 2 :=
  ((actualLocalSmallChains Y K U).homologyIsoSc' 5 4 3
    ((ComplexShape.down ℕ).prev_eq' (by simp)) ((ComplexShape.down ℕ).next_eq' (by simp))).hom ≫
    ShortComplex.homologyMap (actualLocalCapShort22 Y K U a ha) ≫
      ((awQChains (subsetPair Y U).left).homologyIsoSc' 3 2 1
        ((ComplexShape.down ℕ).prev_eq' (by simp)) ((ComplexShape.down ℕ).next_eq' (by simp))).inv

/-- The local target map, after the actual inclusion into Y, is exactly the
original relative cap on the same original relative homology class. -/
theorem actual_local_cap_homology_readback (Y : TopCat.{0}) (K U : Set Y)
    (a : (relQ (subsetPair Y Kᶜ)).X 2 ⟶ coeff)
    (ha : (relQ (subsetPair Y Kᶜ)).d 3 2 ≫ a = 0) :
    HomologicalComplex.homologyMap (actualLocalToRelative Y K U) 4 ≫
      originalRelativeCapHom (subsetPair Y Kᶜ) a ha =
    actualLocalCapHom22 Y K U a ha ≫
      HomologicalComplex.homologyMap (qPush (subsetPair Y U).hom) 2 := by
  exact shortHomology_natural (actualLocalToRelative Y K U) (qPush (subsetPair Y U).hom)
    5 4 3 3 2 1
    ((ComplexShape.down ℕ).prev_eq' (by simp)) ((ComplexShape.down ℕ).next_eq' (by simp))
    ((ComplexShape.down ℕ).prev_eq' (by simp)) ((ComplexShape.down ℕ).next_eq' (by simp))
    (actualLocalCapShort22 Y K U a ha) (originalRelativeCapShort (subsetPair Y Kᶜ) a ha)
    (actual_local_relative_readback Y K U 2 2 a).symm
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
