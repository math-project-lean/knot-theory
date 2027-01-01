import PD071056OpenExtensionFunctorV4
import PD071056SignedComponentReadbackV3
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
open DG01

abbrev pairEndpointOf (Y : TopCat.{0}) (U V W : Set Y) (q : ℕ)
    (φ : SupportPairIndex Y U V →o AmbientSupportIndex Y W) (p : SupportPairIndex Y U V) := by
  let : DecidableEq (SupportPairIndex Y U V) := supportPairIndexDecidableEq Y U V
  exact Module.DirectLimit.of ℚ (SupportPairIndex Y U V)
    (fun p => AmbientDiagramStage Y W q (φ p))
    (reindexTransition (AmbientDiagramStage Y W q) (ambientDiagramTransition Y W q) φ) p

theorem pairEndpointIntrinsicEquiv_of (Y : TopCat.{0}) [T2Space Y]
    (U V W : Set Y) (hW : IsOpen W) (q : ℕ)
    (φ : SupportPairIndex Y U V →o AmbientSupportIndex Y W)
    (cofinal : ∀ K, ∃ p, K ≤ φ p) (p : SupportPairIndex Y U V)
    (x : AmbientDiagramStage Y W q (φ p)) :
    pairEndpointIntrinsicEquiv Y U V W hW q φ cofinal (pairEndpointOf Y U V W q φ p x) =
      (intrinsicAmbientDiagramEquiv Y W hW q).symm (ambientDiagramOf Y W q (φ p) x) := by
  let : DecidableEq (SupportPairIndex Y U V) := supportPairIndexDecidableEq Y U V
  let : DecidableEq (AmbientSupportIndex Y W) := ambientDiagramIndexDecidableEq Y W
  change (intrinsicAmbientDiagramEquiv Y W hW q).symm
    (cofinalReindexEquiv (AmbientDiagramStage Y W q) (ambientDiagramTransition Y W q) φ cofinal
      (pairEndpointOf Y U V W q φ p x)) = _
  exact congrArg (intrinsicAmbientDiagramEquiv Y W hW q).symm
    (cofinalReindexEquiv_of (AmbientDiagramStage Y W q) (ambientDiagramTransition Y W q) φ cofinal p x)

theorem ambientDiagramOf_support (Y : TopCat.{0}) (W : Set Y) (q : ℕ)
    (K L : AmbientSupportIndex Y W) (h : K ≤ L) (x : AmbientDiagramStage Y W q K) :
    ambientDiagramOf Y W q L (ambientDiagramTransition Y W q K L h x) =
      ambientDiagramOf Y W q K x := by
  let : DecidableEq (AmbientSupportIndex Y W) := ambientDiagramIndexDecidableEq Y W
  exact Module.DirectLimit.of_f (hij:=h)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
