import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD03
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG04Reentry1024
open DG01 DG01.RationalCap PD03Reentry1024
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapFilledChartedSpace

def SupportCochainTest (Y : TopCat.{0}) (K L : Set Y) (hK : IsClosed K) (hL : IsClosed L) (p q : ℕ) : Prop :=
  ∀ (a : ((qSubsetPair Kᶜ).chainComplex coeff).X (p+1) ⟶ coeff)
    (ha : ((qSubsetPair Kᶜ).chainComplex coeff).d (p+2) (p+1) ≫ a=0)
    (ell : ((qSubsetPair Kᶜ).chainComplex coeff).X p ⟶ coeff),
    publicHomologyCap Y Kᶜ Lᶜ SC20.actual PD01Data.actual PD02Data.actual (p+1) a ha hK.isOpen_compl hL.isOpen_compl q =
    publicHomologyCap Y Kᶜ Lᶜ SC20.actual PD01Data.actual PD02Data.actual (p+1)
      (a+((qSubsetPair Kᶜ).chainComplex coeff).d (p+1) p ≫ ell)
      (cocycle_add Y Kᶜ (p+1) a _ ha (relative_coboundary_closed Y Kᶜ p ell)) hK.isOpen_compl hL.isOpen_compl q

def SupportBoundaryTest (Y : TopCat.{0}) (K L : Set Y) (hK : IsClosed K) (hL : IsClosed L) (p q : ℕ) : Prop :=
  ∀ (a : ((qSubsetPair Kᶜ).chainComplex coeff).X p ⟶ coeff)
    (ha : ((qSubsetPair Kᶜ).chainComplex coeff).d (p+1) p ≫ a=0)
    {T : ModuleCat.{0} ℚ} (x y : T ⟶ (awQChains Y).X (p+q))
    (hx : (x ≫ degreeπ (fullUnionPair Y Kᶜ Lᶜ) (p+q)) ≫ ((fullUnionPair Y Kᶜ Lᶜ).chainComplex coeff).d (p+q) (p+q-1)=0)
    (hy : (y ≫ degreeπ (fullUnionPair Y Kᶜ Lᶜ) (p+q)) ≫ ((fullUnionPair Y Kᶜ Lᶜ).chainComplex coeff).d (p+q) (p+q-1)=0)
    (w : T ⟶ (awQChains Y).X (p+q+1))
    (v : T ⟶ ((fullUnionPair Y Kᶜ Lᶜ).left.chainComplex coeff).X (p+q)),
    x = y + w ≫ (awQChains Y).d (p+q+1) (p+q) +
      v ≫ fullDenominatorInclusion Y Kᶜ Lᶜ (p+q) →
    cycleClass ((fullUnionPair Y Kᶜ Lᶜ).chainComplex coeff) (p+q) (x ≫ degreeπ (fullUnionPair Y Kᶜ Lᶜ) (p+q)) hx ≫
      publicHomologyCap Y Kᶜ Lᶜ SC20.actual PD01Data.actual PD02Data.actual p a ha hK.isOpen_compl hL.isOpen_compl q =
    cycleClass ((fullUnionPair Y Kᶜ Lᶜ).chainComplex coeff) (p+q) (y ≫ degreeπ (fullUnionPair Y Kᶜ Lᶜ) (p+q)) hy ≫
      publicHomologyCap Y Kᶜ Lᶜ SC20.actual PD01Data.actual PD02Data.actual p a ha hK.isOpen_compl hL.isOpen_compl q

theorem original_support_pair (Y : TopCat.{0}) (K L : Set Y) :
    fullUnionPair Y Kᶜ Lᶜ = qSubsetPair (K∩L)ᶜ := by
  change qSubsetPair (Kᶜ∪Lᶜ) = qSubsetPair (K∩L)ᶜ
  rw [compl_inter]

theorem support_cochain_test (Q : PD03Data SC20.actual PD01Data.actual PD02Data.actual)
    (Y : TopCat.{0}) (K L : Set Y) (hK : IsClosed K) (hL : IsClosed L) (p q : ℕ) : SupportCochainTest Y K L hK hL p q := by
  intro a ha ell
  exact (Q.pair Y Kᶜ Lᶜ hK.isOpen_compl hL.isOpen_compl).cochains (p+1) q a _ ha
    (cocycle_add Y Kᶜ (p+1) a _ ha (relative_coboundary_closed Y Kᶜ p ell)) ⟨ell,rfl⟩

theorem support_boundary_test (Q : PD03Data SC20.actual PD01Data.actual PD02Data.actual)
    (Y : TopCat.{0}) (K L : Set Y) (hK : IsClosed K) (hL : IsClosed L) (p q : ℕ) : SupportBoundaryTest Y K L hK hL p q := by
  intro a ha T x y hx hy w v h
  exact (Q.pair Y Kᶜ Lᶜ hK.isOpen_compl hL.isOpen_compl).full_chains p q a ha x y hx hy w v h

#print axioms support_cochain_test
#print axioms support_boundary_test
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG04Reentry1024
