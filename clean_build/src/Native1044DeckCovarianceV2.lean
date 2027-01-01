import Native1044DeckDerivativeV2
noncomputable section
set_option autoImplicit false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
universe u
theorem native1044_deck_covariance {M : Type u} [TopologicalSpace M]
 (A : NativeAtlasData M) (L : NativeAtlasLaws A)
 (T : A.Chart → A.Model → A.Model →L[ℝ] A.Model →L[ℝ] ℝ)
 (arrow : ∀ a z, z ∈ A.arrowDomain a → ∀ u v,
  T (A.targetChart a) (A.arrow a z) (A.derivative a z u) (A.derivative a z v) =
  T (A.sourceChart a) z u v)
 (i : A.Chart) (g : ZMod (A.order i)) (z : A.Model) (hz : z ∈ A.domain i) (u v : A.Model) :
 T i (A.deck i g z) (A.deckDerivative i g z u) (A.deckDerivative i g z v) = T i z u v := by
 have ha : z ∈ A.arrowDomain (L.deckArrow i g) := (L.deckArrow_domain i g).symm ▸ hz
 have der := native1044_deck_derivative A L i g z hz
 have du := congrArg (fun f : A.Model →L[ℝ] A.Model => f u) der
 have dv := congrArg (fun f : A.Model →L[ℝ] A.Model => f v) der
 have h := arrow (L.deckArrow i g) z ha u v
 rw [L.deckArrow_target, L.deckArrow_source, L.deckArrow_apply i g z hz] at h
 exact (congrArg₂ (fun (u v : A.Model) => T i (A.deck i g z) u v) du dv).symm.trans h
#print axioms native1044_deck_covariance
end KnotHolonomy.ContractRevision20261117.SourceForward0306
