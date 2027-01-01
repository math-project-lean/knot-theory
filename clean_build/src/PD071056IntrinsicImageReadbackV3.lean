import PD071056ImageInjectionV4
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
open DG01

theorem intrinsicAmbientDiagramEquiv_image (Y : TopCat.{0}) [T2Space Y]
    (U : Set Y) (hU : IsOpen U) (q : ℕ)
    (K : CompactSupportIndex (TopCat.of U)) (x : SupportStage (TopCat.of U) coeff q K) :
    intrinsicAmbientDiagramEquiv Y U hU q (compactSupportOf (TopCat.of U) coeff q K x) =
      ambientImageOf Y U q K ((intrinsicCompactExtension Y U hU K q).hom x) := by
  change ambientOpenDiagramEquiv Y U q
    (intrinsicToAmbientOpen Y U hU q (compactSupportOf (TopCat.of U) coeff q K x)) = _
  rw [intrinsicToAmbientOpen_of]
  exact LinearMap.congr_fun (ambientOpenDiagramEquiv_stage Y U q K) _
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
