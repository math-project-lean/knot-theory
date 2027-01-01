import PD071056OppositeRowTransportV2
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
open DG01 DG01.RationalCap

def dualSupportRowMap {Y : Type} [TopologicalSpace Y] {K K' L L' : Set Y}
    (hK : K ⊆ K') (hL : L ⊆ L') : dualSupportRow K L ⟶ dualSupportRow K' L' :=
  oppositeRowTransport (TauCeti.ChainComplex.linearYonedaFunctor (α:=ℕ) ℚ coeff)
    (supportRowMap hK hL)

theorem dual_support_boundary_natural {Y : Type} [TopologicalSpace Y] {K K' L L' : Set Y}
    (hK : K ⊆ K') (hL : L ⊆ L') (q : ℕ) :
    (dualSupportRow_shortExact K L).δ q (q+1) rfl ≫
      HomologicalComplex.homologyMap (dualSupportRowMap hK hL).τ₁ (q+1) =
    HomologicalComplex.homologyMap (dualSupportRowMap hK hL).τ₃ q ≫
      (dualSupportRow_shortExact K' L').δ q (q+1) rfl :=
  HomologicalComplex.HomologySequence.δ_naturality (dualSupportRowMap hK hL)
    (dualSupportRow_shortExact K L) (dualSupportRow_shortExact K' L') q (q+1) rfl
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056.dual_support_boundary_natural
