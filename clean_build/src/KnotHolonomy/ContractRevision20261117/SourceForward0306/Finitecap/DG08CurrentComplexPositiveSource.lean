import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08ComplexOrderedCapConsumer

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory
open scoped TensorProduct
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CurrentCoefficients
open KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
open CurrentSphereGeometry

/-- Actual complex H₂ of the same normalized geometric source. The unit
is sent to the scalar extension of the signed rational sphere class
already computed by the literal positive MV boundary. -/
def currentComplexSpherePositiveIso : complexCoefficient ≅ currentH2CObject Sphere2 :=
  complexUnitIso.symm ≪≫ complexify.mapIso currentSpherePositiveRationalIso ≪≫
    tensorSingularHomologyIso (TopCat.of Sphere2) 2

theorem currentComplexSpherePositiveIso_unit :
    currentComplexSpherePositiveIso.hom (ULift.up (1 : ℂ)) = currentComplexSpherePositive := by
  change (tensorSingularHomologyIso (TopCat.of Sphere2) 2).hom
    (complexify.map currentSpherePositiveRationalIso.hom (complexUnitInverse (ULift.up (1:ℂ)))) = _
  have h : complexUnitInverse (ULift.up (1:ℂ)) =
      (1:ℂ) ⊗ₜ[ℚ] ULift.up (1:ℚ) := by
    change (1:ℂ) • ((1:ℂ) ⊗ₜ[ℚ] ULift.up (1:ℚ)) = _
    rw [one_smul]
  rw [h,complexify_map_tmul]
  rfl

#print axioms currentComplexSpherePositiveIso_unit
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CurrentCoefficients
