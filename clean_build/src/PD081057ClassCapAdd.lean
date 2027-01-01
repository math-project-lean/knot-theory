import PD081057ClassCap
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024

theorem actualCoclass_add (Y : TopCat.{0}) (A : Set Y) (p : ℕ)
    (a b : (relativeChains Y A).X p ⟶ coeff)
    (ha : (relativeChains Y A).d (p+1) p ≫ a = 0)
    (hb : (relativeChains Y A).d (p+1) p ≫ b = 0) :
    actualCoclass Y A p (a+b) (cocycle_add Y A p a b ha hb) =
      actualCoclass Y A p a ha + actualCoclass Y A p b hb := by
  let C := relativeCochains Y A
  have hc : C.moduleCatCyclesMk (a+b) (p+1) (by simp) (cocycle_add Y A p a b ha hb) =
      C.moduleCatCyclesMk a (p+1) (by simp) ha + C.moduleCatCyclesMk b (p+1) (by simp) hb := by
    apply (ModuleCat.mono_iff_injective (C.iCycles p)).mp inferInstance
    simp only [map_add,HomologicalComplex.iCycles_moduleCatCyclesMk]
  exact (congrArg (C.homologyπ p).hom hc).trans (map_add (C.homologyπ p).hom _ _)

theorem actualClassCap_add (Y : TopCat.{0}) (A B : Set Y) (hA : IsOpen A) (hB : IsOpen B)
    (p q : ℕ) (z w : (relativeCochains Y A).homology p) :
    actualClassCap Y A B hA hB p q (z+w) =
      actualClassCap Y A B hA hB p q z + actualClassCap Y A B hA hB p q w := by
  obtain ⟨a,ha,rfl⟩ := actualCoclass_representatives Y A p z
  obtain ⟨b,hb,rfl⟩ := actualCoclass_representatives Y A p w
  rw [← actualCoclass_add,actualClassCap_representative,actualClassCap_representative,actualClassCap_representative]
  exact publicHomologyCap_add Y A B SC20.actual PD01Data.actual PD02Data.actual p a b ha hb hA hB q
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
