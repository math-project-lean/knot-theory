import PD071056ExtensionEnlargement
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
open DG01

theorem pairEndpoint_nested_square (Y : TopCat.{0}) [T2Space Y]
    (U V W Z : Set Y) (h : W ⊆ Z) (hW : IsOpen W) (hZ : IsOpen Z) (q : ℕ)
    (φ : SupportPairIndex Y U V →o AmbientSupportIndex Y W)
    (ψ : SupportPairIndex Y U V →o AmbientSupportIndex Y Z)
    (cφ : ∀ K, ∃ p, K ≤ φ p) (cψ : ∀ K, ∃ p, K ≤ ψ p)
    (p : SupportPairIndex Y U V) (hp : ambientSupportWeaken h (φ p) ≤ ψ p)
    (x : AmbientDiagramStage Y W q (φ p)) :
    openSupportExtension Y h hW hZ q
      (pairEndpointIntrinsicEquiv Y U V W hW q φ cφ (pairEndpointOf Y U V W q φ p x)) =
    pairEndpointIntrinsicEquiv Y U V Z hZ q ψ cψ
      (pairEndpointOf Y U V Z q ψ p
        (ambientDiagramTransition Y Z q (ambientSupportWeaken h (φ p)) (ψ p) hp x)) := by
  exact (congrArg (openSupportExtension Y h hW hZ q)
    (pairEndpointIntrinsicEquiv_of Y U V W hW q φ cφ p x)).trans
      ((openSupportExtension_enlargement Y h hW hZ q (φ p) (ψ p) hp x).trans
        (pairEndpointIntrinsicEquiv_of Y U V Z hZ q ψ cψ p _).symm)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
