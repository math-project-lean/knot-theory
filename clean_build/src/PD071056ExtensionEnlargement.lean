import PD071056EndpointRepresentative
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
open DG01

theorem openSupportExtension_enlargement (Y : TopCat.{0}) [T2Space Y]
    {U W : Set Y} (h : U ⊆ W) (hU : IsOpen U) (hW : IsOpen W) (q : ℕ)
    (K : AmbientSupportIndex Y U) (L : AmbientSupportIndex Y W)
    (hKL : ambientSupportWeaken h K ≤ L) (x : AmbientDiagramStage Y U q K) :
    openSupportExtension Y h hU hW q
      ((intrinsicAmbientDiagramEquiv Y U hU q).symm (ambientDiagramOf Y U q K x)) =
    (intrinsicAmbientDiagramEquiv Y W hW q).symm
      (ambientDiagramOf Y W q L
        (ambientDiagramTransition Y W q (ambientSupportWeaken h K) L hKL x)) := by
  change (intrinsicAmbientDiagramEquiv Y W hW q).symm
    (ambientOpenInclusion Y h q ((intrinsicAmbientDiagramEquiv Y U hU q)
      ((intrinsicAmbientDiagramEquiv Y U hU q).symm (ambientDiagramOf Y U q K x)))) = _
  rw [LinearEquiv.apply_symm_apply]
  exact congrArg (intrinsicAmbientDiagramEquiv Y W hW q).symm
    ((ambientOpenInclusion_of Y h q K x).trans
      (ambientDiagramOf_support Y W q (ambientSupportWeaken h K) L hKL x).symm)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
