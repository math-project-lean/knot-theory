import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentTensorNormalizationUnique

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CurrentCoefficients
open KnotHolonomy.Geometry.SurfaceHomology

theorem tensorSingularHomologyIso_from_normalized_chain (X : TopCat.{0}) (n : ℕ) :
    (tensorSingularHomologyIso X n).hom =
      ((tensorHomologyNat n).app (actualRationalChains.obj X)).inv ≫
        (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.down ℕ) n).map
          (actualTensorChainNatIso.app X).hom := by
  unfold tensorSingularHomologyIso tensorSSetHomologyIso
  simp only [Iso.trans_hom,Iso.symm_hom,Functor.mapIso_hom,Category.assoc]
  change _ = _ ≫
    (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.down ℕ) n).map (_ ≫ _)
  rw [Functor.map_comp]
  rfl

/-- A candidate homology comparison induced by an actual normalized
simplex-chain map and the same exact-homology comparison is unique. This
is a reusable verification criterion; it is not an assertion that a
historical native module has been rebound or typechecked on this model. -/
theorem tensorSingularHomology_normalized_unique (X : TopCat.{0}) (n : ℕ)
    (g : complexifyChain.obj (actualRationalChains.obj X) ⟶ actualComplexChains.obj X)
    (hg : ∀ (k : ℕ) (s : (TopCat.toSSet.obj X) _⦋k⦌),
      g.f k (simplexTensorOne (TopCat.toSSet.obj X) s) =
        (TopCat.toSSet.obj X).ιChainComplex (R:=complexCoefficient) s (ULift.up (1:ℂ)))
    (h : complexify.obj ((rationalH n).obj X) ⟶ (complexH n).obj X)
    (h_induced : h = ((tensorHomologyNat n).app (actualRationalChains.obj X)).inv ≫
      (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.down ℕ) n).map g) :
    h = (tensorSingularHomologyIso X n).hom := by
  rw [h_induced,actualTensorChain_hom_unique X g hg,tensorSingularHomologyIso_from_normalized_chain]

#print axioms tensorSingularHomologyIso_from_normalized_chain
#print axioms tensorSingularHomology_normalized_unique
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CurrentCoefficients
