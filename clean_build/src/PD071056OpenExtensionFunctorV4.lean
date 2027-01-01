import PD071056AmbientGlobalCoherenceV6
import PD071056NestedFunctor
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
open DG01

/-- Intrinsic extension obtained from the actual same-support pair-excision equivalences. -/
def openSupportExtension (Y : TopCat.{0}) [T2Space Y] {U W : Set Y}
    (h : U ⊆ W) (hU : IsOpen U) (hW : IsOpen W) (q : ℕ) :
    OpenCompactH Y U q →ₗ[ℚ] OpenCompactH Y W q :=
  (intrinsicAmbientDiagramEquiv Y W hW q).symm.toLinearMap.comp
    ((ambientOpenInclusion Y h q).comp (intrinsicAmbientDiagramEquiv Y U hU q).toLinearMap)

theorem openSupportExtension_id (Y : TopCat.{0}) [T2Space Y] (U : Set Y)
    (hU : IsOpen U) (q : ℕ) (z : OpenCompactH Y U q) :
    openSupportExtension Y (Set.Subset.refl U) hU hU q z = z := by
  change (intrinsicAmbientDiagramEquiv Y U hU q).symm
    (ambientOpenInclusion Y (Set.Subset.refl U) q (intrinsicAmbientDiagramEquiv Y U hU q z)) = z
  rw [ambientOpenInclusion_id,LinearEquiv.symm_apply_apply]

theorem openSupportExtension_comp (Y : TopCat.{0}) [T2Space Y] {U V W : Set Y}
    (h : U ⊆ V) (j : V ⊆ W) (hU : IsOpen U) (hV : IsOpen V) (hW : IsOpen W)
    (q : ℕ) (z : OpenCompactH Y U q) :
    openSupportExtension Y j hV hW q (openSupportExtension Y h hU hV q z) =
      openSupportExtension Y (h.trans j) hU hW q z := by
  change (intrinsicAmbientDiagramEquiv Y W hW q).symm
    (ambientOpenInclusion Y j q (intrinsicAmbientDiagramEquiv Y V hV q
      ((intrinsicAmbientDiagramEquiv Y V hV q).symm
        (ambientOpenInclusion Y h q (intrinsicAmbientDiagramEquiv Y U hU q z))))) = _
  rw [LinearEquiv.apply_symm_apply,ambientOpenInclusion_comp]
  rfl

/-- This equality uses the pre-existing original compactSupportExtension, without assuming it injective. -/
theorem originalCompactExtension_nested (Y : TopCat.{0}) [T2Space Y] {U W : Set Y}
    (h : U ⊆ W) (hU : IsOpen U) (hW : IsOpen W) (q : ℕ) (z : OpenCompactH Y U q) :
    compactSupportExtension Y W hW q (openSupportExtension Y h hU hW q z) =
      compactSupportExtension Y U hU q z := by
  rw [← originalCompactExtension_diagram_factor]
  change ambientDiagramToGlobal Y W q (intrinsicAmbientDiagramEquiv Y W hW q
    ((intrinsicAmbientDiagramEquiv Y W hW q).symm
      (ambientOpenInclusion Y h q (intrinsicAmbientDiagramEquiv Y U hU q z)))) = _
  rw [LinearEquiv.apply_symm_apply,ambientDiagramToGlobal_inclusion,originalCompactExtension_diagram_factor]
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
