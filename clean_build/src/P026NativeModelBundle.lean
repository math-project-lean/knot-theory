import P026CoordinateConnectionTransport
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG28Construction
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
universe u v
variable {X : Type u} [TopologicalSpace X]

/-- Internal all-arrow metric Lie model assembly, instantiated only after the
actual original cap/retained/ordinary transitions have been constructed. -/
structure NativeModelBundle (A : NativeAtlasData X) (L : NativeAtlasLaws A)
    (rho : (i : A.Chart) → ZMod (A.order i) → AdjointModel ≃ₗᵢ[ℝ] AdjointModel) where
  transition : A.Arrow → A.Model → AdjointModel ≃ₗᵢ[ℝ] AdjointModel
  smooth : ∀ a, ContDiffOn ℝ ∞
    (fun z => (transition a z).toContinuousLinearEquiv.toContinuousLinearMap) (A.arrowDomain a)
  inverse_smooth : ∀ a, ContDiffOn ℝ ∞
    (fun z => (transition a z).symm.toContinuousLinearEquiv.toContinuousLinearMap) (A.arrowDomain a)
  bracket : ∀ a z, z ∈ A.arrowDomain a → ∀ v w,
    transition a z (nativeBracket v w) = nativeBracket (transition a z v) (transition a z w)
  identity : ∀ i z, z ∈ A.domain i →
    transition (L.identity i) z = LinearIsometryEquiv.refl ℝ AdjointModel
  inverse : ∀ a z, z ∈ A.arrowDomain a →
    transition (L.inverse a) (A.arrow a z) = (transition a z).symm
  compose : ∀ a b h z, z ∈ A.arrowDomain a → A.arrow a z ∈ A.arrowDomain b →
    transition (L.compose a b h) z = (transition a z).trans (transition b (A.arrow a z))
  deck : ∀ i g z, z ∈ A.domain i → transition (L.deckArrow i g) z = rho i g
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG28Construction
