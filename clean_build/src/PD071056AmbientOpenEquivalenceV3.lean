import PD071056AmbientOpenMapsV3
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
open DG01

theorem intrinsic_ambient_left_inverse (Y : TopCat.{0}) [T2Space Y]
    (U : Set Y) (hU : IsOpen U) (q : ℕ) :
    Function.LeftInverse (ambientOpenRestriction Y U q) (intrinsicToAmbientOpen Y U hU q) := by
  intro z
  obtain ⟨K,x,rfl⟩ := compactSupport_representative (TopCat.of U) coeff q z
  rw [intrinsicToAmbientOpen_of,ambientOpenRestriction_of]
  have e := congrArg (fun f : supportCohomology (TopCat.of U) coeff K.val q ⟶
      supportCohomology (TopCat.of U) coeff K.val q => f.hom x)
    (intrinsic_extension_restrict Y U hU K q)
  change (intrinsicRestriction Y U K q).hom ((intrinsicCompactExtension Y U hU K q).hom x) = x at e
  rw [e]

theorem intrinsic_ambient_right_inverse (Y : TopCat.{0}) [T2Space Y]
    (U : Set Y) (hU : IsOpen U) (q : ℕ) :
    Function.RightInverse (ambientOpenRestriction Y U q) (intrinsicToAmbientOpen Y U hU q) := by
  let : DecidableEq (CompactSupportIndex (TopCat.of U)) := supportIndexDecidableEq _
  let : Nonempty (CompactSupportIndex (TopCat.of U)) := supportIndexNonempty _
  let : IsDirectedOrder (CompactSupportIndex (TopCat.of U)) := supportIndexDirected _
  intro z
  obtain ⟨K,x,rfl⟩ := Module.DirectLimit.exists_of z
  rw [ambientOpenRestriction_of,intrinsicToAmbientOpen_of]
  have e := congrArg (fun f : supportCohomology Y coeff (imageCompactSupport Y U K).val q ⟶
      supportCohomology Y coeff (imageCompactSupport Y U K).val q => f.hom x)
    (intrinsic_restrict_extension Y U hU K q)
  change (intrinsicCompactExtension Y U hU K q).hom ((intrinsicRestriction Y U K q).hom x) = x at e
  rw [e]

/-- Actual inverse pair excision on every compact stage, descended to both colimits.
The ambient target is the restricted-support colimit, not a submodule of global Hc. -/
def intrinsicAmbientOpenEquiv (Y : TopCat.{0}) [T2Space Y]
    (U : Set Y) (hU : IsOpen U) (q : ℕ) :
    compactSupportCohomology (TopCat.of U) coeff q ≃ₗ[ℚ] ambientOpenCohomology Y U q where
  toLinearMap := intrinsicToAmbientOpen Y U hU q
  invFun := ambientOpenRestriction Y U q
  left_inv := intrinsic_ambient_left_inverse Y U hU q
  right_inv := intrinsic_ambient_right_inverse Y U hU q
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
