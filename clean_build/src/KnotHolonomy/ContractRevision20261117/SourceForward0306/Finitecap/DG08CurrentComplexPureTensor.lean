import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentTensorSingularHomology

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory
open scoped TensorProduct
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CurrentCoefficients

/-- The pure-tensor comparison evaluates naturally on the same original
homology classes, not just on the ambient module objects. -/
theorem tensorSingular_naturality_on_classes {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ)
    (a : ℂ) (z : (rationalH n).obj X) :
    (complexH n).map f ((tensorSingularHomologyIso X n).hom (a ⊗ₜ[ℚ] z)) =
      (tensorSingularHomologyIso Y n).hom (a ⊗ₜ[ℚ] ((rationalH n).map f) z) := by
  have h := congrArg (fun k : complexify.obj ((rationalH n).obj X) ⟶ (complexH n).obj Y =>
    k (a ⊗ₜ[ℚ] z)) (tensorSingularHomologyIso_natural f n).symm
  change (complexH n).map f ((tensorSingularHomologyIso X n).hom (a ⊗ₜ[ℚ] z)) =
    (tensorSingularHomologyIso Y n).hom (complexify.map ((rationalH n).map f) (a ⊗ₜ[ℚ] z)) at h
  simpa only [complexify_map_tmul] using h

#print axioms tensorSingular_naturality_on_classes
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CurrentCoefficients
