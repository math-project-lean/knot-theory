import PD071056OpenExtensionFunctorV4
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
open DG01

/-- The representative from the original local relative pair, not a raw extension of cochains. -/
def nestedLocalRepresentative (Y : TopCat.{0}) [T2Space Y] (U : Set Y)
    (hU : IsOpen U) (q : ℕ) (K : AmbientSupportIndex Y U) :
    (TopPair.interPair U K.val.valᶜ).singularCohomology coeff ℚ coeff q →ₗ[ℚ] OpenCompactH Y U q :=
  (intrinsicAmbientDiagramEquiv Y U hU q).symm.toLinearMap.comp
    ((ambientDiagramOf Y U q K).comp
      (ambientCompactExtension Y U K.val.val hU K.val.property.isClosed K.property q).hom)

theorem nestedCompactExtension_ambient (Y : TopCat.{0}) [T2Space Y]
    {U W : Set Y} (h : U ⊆ W) (hU : IsOpen U) (hW : IsOpen W)
    (q : ℕ) (K : AmbientSupportIndex Y U) :
    nestedCompactExtension h hU hW K.val.property.isClosed K.property q ≫
      ambientCompactExtension Y W K.val.val hW K.val.property.isClosed (K.property.trans h) q =
        ambientCompactExtension Y U K.val.val hU K.val.property.isClosed K.property q := by
  let : IsIso (ambientSupportRestriction Y W K.val.val q) :=
    rational_support_restriction_isIso hW K.val.property.isClosed (K.property.trans h) q
  rw [nestedCompactExtension_coherence]
  change (_ ≫ ambientSupportRestriction Y W K.val.val q) ≫ inv (ambientSupportRestriction Y W K.val.val q) = _
  rw [Category.assoc,IsIso.hom_inv_id,Category.comp_id]

/-- Actual nested-open extension on every finite original-pair representative. -/
theorem openSupportExtension_local_representative (Y : TopCat.{0}) [T2Space Y]
    {U W : Set Y} (h : U ⊆ W) (hU : IsOpen U) (hW : IsOpen W)
    (q : ℕ) (K : AmbientSupportIndex Y U)
    (x : (TopPair.interPair U K.val.valᶜ).singularCohomology coeff ℚ coeff q) :
    openSupportExtension Y h hU hW q (nestedLocalRepresentative Y U hU q K x) =
      nestedLocalRepresentative Y W hW q (ambientSupportWeaken h K)
        ((nestedCompactExtension h hU hW K.val.property.isClosed K.property q).hom x) := by
  change (intrinsicAmbientDiagramEquiv Y W hW q).symm
    (ambientOpenInclusion Y h q ((intrinsicAmbientDiagramEquiv Y U hU q)
      ((intrinsicAmbientDiagramEquiv Y U hU q).symm (ambientDiagramOf Y U q K
        ((ambientCompactExtension Y U K.val.val hU K.val.property.isClosed K.property q).hom x))))) = _
  rw [LinearEquiv.apply_symm_apply,ambientOpenInclusion_of]
  have hx := congrArg (fun f : (TopPair.interPair U K.val.valᶜ).singularCohomology coeff ℚ coeff q ⟶
    supportCohomology Y coeff K.val.val q => f.hom x) (nestedCompactExtension_ambient Y h hU hW q K)
  exact congrArg (fun v => (intrinsicAmbientDiagramEquiv Y W hW q).symm
    (ambientDiagramOf Y W q (ambientSupportWeaken h K) v)) hx.symm
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
