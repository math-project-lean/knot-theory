import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD12Coefficients

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
open scoped TensorProduct

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD12
open CurrentCoefficients

private theorem canonicalCycles_π (S : ShortComplex (ModuleCat.{0} ℚ)) :
    S.homologyData.left.cyclesIso.inv ≫ S.homologyπ = S.homologyData.left.π := by
  let D := S.homologyData.left
  have hD : D.homologyIso = Iso.refl S.homology := by
    change D.leftHomologyIso.symm ≪≫ D.leftHomologyIso = Iso.refl _
    simp
  have h := D.π_comp_homologyIso_inv S
  rw [hD,Iso.refl_inv] at h
  erw [Category.comp_id] at h
  exact h.symm

/-- Actual cycle transport for the SAME split homology data which
defines tensorHomologyNat, before any further change of chain model. -/
def tensorCyclesMap (S : ShortComplex (ModuleCat.{0} ℚ)) :
    complexify.obj S.cycles ⟶ (S.map complexify).cycles :=
  complexify.map S.homologyData.left.cyclesIso.hom ≫
    (S.homologyData.left.map complexify).cyclesIso.inv

theorem tensorCyclesMap_i (S : ShortComplex (ModuleCat.{0} ℚ)) :
    tensorCyclesMap S ≫ (S.map complexify).iCycles = complexify.map S.iCycles := by
  let D := S.homologyData.left
  let E := D.map complexify
  change (complexify.map D.cyclesIso.hom ≫ E.cyclesIso.inv) ≫ _ = _
  rw [Category.assoc,E.cyclesIso_inv_comp_iCycles]
  change complexify.map D.cyclesIso.hom ≫ complexify.map D.i = _
  rw [← complexify.map_comp,← D.cyclesIso_inv_comp_iCycles]
  simp only [Iso.hom_inv_id_assoc]

theorem tensorCyclesMap_π (S : ShortComplex (ModuleCat.{0} ℚ)) :
    tensorCyclesMap S ≫ (S.map complexify).homologyπ =
      complexify.map S.homologyπ ≫ (S.mapHomologyIso complexify).inv := by
  let D := S.homologyData.left
  let E := D.map complexify
  have hπ : complexify.map D.π ≫ (S.mapHomologyIso complexify).inv =
      E.cyclesIso.inv ≫ (S.map complexify).homologyπ :=
    ShortComplex.LeftHomologyData.π_comp_homologyIso_inv _ E
  change (complexify.map D.cyclesIso.hom ≫ E.cyclesIso.inv) ≫ _ = _
  rw [Category.assoc,← hπ,← Category.assoc,← complexify.map_comp]
  have hD : D.cyclesIso.hom ≫ D.π = S.homologyπ := by
    rw [← canonicalCycles_π S]
    exact D.cyclesIso.hom_inv_id_assoc _
  rw [hD]

variable {K : ChainComplex (ModuleCat.{0} ℚ) ℕ} {J : ChainComplex (ModuleCat.{0} ℂ) ℕ}

/-- The literal representative cycle after tensor extension and the
retained chain comparison e. -/
def tensorCycleAlong (e : complexifyChain.obj K ≅ J) (n : ℕ)
    (c : ℂ) (z : K.cycles n) : J.cycles n :=
  (HomologicalComplex.cyclesMap e.hom n).hom
    ((tensorCyclesMap (K.sc n)).hom (c ⊗ₜ[ℚ] z))

theorem tensorCycleAlong_i (e : complexifyChain.obj K ≅ J) (n : ℕ)
    (c : ℂ) (z : K.cycles n) :
    (J.iCycles n).hom (tensorCycleAlong e n c z) =
      (e.hom.f n).hom (c ⊗ₜ[ℚ] (K.iCycles n).hom z) := by
  have ht := ConcreteCategory.congr_hom (tensorCyclesMap_i (K.sc n)) (c ⊗ₜ[ℚ] z)
  have he := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i e.hom n)
    ((tensorCyclesMap (K.sc n)).hom (c ⊗ₜ[ℚ] z))
  change (J.iCycles n).hom (tensorCycleAlong e n c z) =
    (e.hom.f n).hom (((complexifyChain.obj K).iCycles n).hom
      ((tensorCyclesMap (K.sc n)).hom (c ⊗ₜ[ℚ] z))) at he
  change ((complexifyChain.obj K).iCycles n).hom
    ((tensorCyclesMap (K.sc n)).hom (c ⊗ₜ[ℚ] z)) =
      c ⊗ₜ[ℚ] (K.iCycles n).hom z at ht
  exact he.trans (congrArg (e.hom.f n).hom ht)

theorem tensorCycleAlong_π (e : complexifyChain.obj K ≅ J) (n : ℕ)
    (c : ℂ) (z : K.cycles n) :
    (J.homologyπ n).hom (tensorCycleAlong e n c z) =
      (HomologicalComplex.homologyMap e.hom n).hom
        (((tensorHomologyNat n).app K).inv.hom
          (c ⊗ₜ[ℚ] (K.homologyπ n).hom z)) := by
  have ht := ConcreteCategory.congr_hom (tensorCyclesMap_π (K.sc n)) (c ⊗ₜ[ℚ] z)
  have he := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality e.hom n).symm
    ((tensorCyclesMap (K.sc n)).hom (c ⊗ₜ[ℚ] z))
  change (J.homologyπ n).hom (tensorCycleAlong e n c z) =
    (HomologicalComplex.homologyMap e.hom n).hom
      (((complexifyChain.obj K).homologyπ n).hom
        ((tensorCyclesMap (K.sc n)).hom (c ⊗ₜ[ℚ] z))) at he
  change ((complexifyChain.obj K).homologyπ n).hom
      ((tensorCyclesMap (K.sc n)).hom (c ⊗ₜ[ℚ] z)) =
    (((tensorHomologyNat n).app K).inv.hom (c ⊗ₜ[ℚ] (K.homologyπ n).hom z)) at ht
  exact he.trans (congrArg (HomologicalComplex.homologyMap e.hom n).hom ht)

/-- Representative readback usable with ANY supplied actual target
cycle whose underlying chain is the specified literal tensor image. -/
theorem tensorHomology_representative (e : complexifyChain.obj K ≅ J) (n : ℕ)
    (c : ℂ) (z : K.cycles n) (w : J.cycles n)
    (hw : (J.iCycles n).hom w = (e.hom.f n).hom (c ⊗ₜ[ℚ] (K.iCycles n).hom z)) :
    (HomologicalComplex.homologyMap e.hom n).hom
      (((tensorHomologyNat n).app K).inv.hom (c ⊗ₜ[ℚ] (K.homologyπ n).hom z)) =
      (J.homologyπ n).hom w := by
  have h : w = tensorCycleAlong e n c z := by
    apply (ModuleCat.mono_iff_injective (J.iCycles n)).mp inferInstance
    exact hw.trans (tensorCycleAlong_i e n c z).symm
  rw [h]
  exact (tensorCycleAlong_π e n c z).symm

/-- The chain-level and the original ordinary homology coefficient
comparisons use exactly the same simplex and coefficient-unit isomorphisms. -/
theorem actualTensorChain_homology (X : TopCat.{0}) (q : ℕ) :
    ((tensorHomologyNat q).app (DG01.RationalCap.awQChains X)).inv ≫
      HomologicalComplex.homologyMap (actualTensorChainNatIso.app X).hom q =
    (tensorSingularHomologyIso X q).hom := by
  change ((tensorHomologyNat q).app (DG01.RationalCap.awQChains X)).inv ≫
      HomologicalComplex.homologyMap
        ((tensorSimplexChainIso (TopCat.toSSet.obj X)
          KnotHolonomy.Geometry.SurfaceHomology.rationalCoefficient).inv ≫ _) q =
    (((tensorHomologyNat q).app (DG01.RationalCap.awQChains X)).inv ≫
      HomologicalComplex.homologyMap
        (tensorSimplexChainIso (TopCat.toSSet.obj X)
          KnotHolonomy.Geometry.SurfaceHomology.rationalCoefficient).inv q) ≫ _
  rw [HomologicalComplex.homologyMap_comp,Category.assoc]
  rfl

#print axioms tensorCyclesMap_π
#print axioms tensorCycleAlong_i
#print axioms tensorHomology_representative
#print axioms actualTensorChain_homology
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD12
