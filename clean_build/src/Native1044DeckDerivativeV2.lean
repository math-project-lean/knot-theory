import Selected1043DerivativeContinuityV2
noncomputable section
set_option autoImplicit false
open Set Filter Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
universe u
theorem native1044_deck_derivative {M : Type u} [TopologicalSpace M]
 (A : NativeAtlasData M) (L : NativeAtlasLaws A) (i : A.Chart)
 (g : ZMod (A.order i)) (z : A.Model) (hz : z ∈ A.domain i) :
 (A.derivative (L.deckArrow i g) z).toContinuousLinearMap =
 (A.deckDerivative i g z).toContinuousLinearMap := by
 have ha : z ∈ A.arrowDomain (L.deckArrow i g) := (L.deckArrow_domain i g).symm ▸ hz
 have germ : A.arrow (L.deckArrow i g) =ᶠ[𝓝 z] A.deck i g := by
  filter_upwards [(A.domain_open i).mem_nhds hz] with y hy
  exact L.deckArrow_apply i g y hy
 rw [A.derivative_eq _ _ ha, A.deckDerivative_eq i g z hz,
  fderivWithin_of_isOpen (A.arrowDomain_open _) ha,
  fderivWithin_of_isOpen (A.domain_open i) hz]
 exact germ.fderiv_eq
#print axioms native1044_deck_derivative
end KnotHolonomy.ContractRevision20261117.SourceForward0306
