import P040IntegralRationalCochains
import P040DG11Kronecker

/-! The actual chain Kronecker functional commutes with the literal
integer-to-rational maps, before any signed count is inserted. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option maxRecDepth 4000
open Set Function CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalX
open DG01 DG01.RationalCap P040DG05 P040DG11

lemma rationalizeCochain_closed (Y : TopCat.{0}) (k : ℕ)
    (a : (intChains Y).X k ⟶ intCoef) (ha : (intChains Y).d (k+1) k ≫ a = 0) :
    (awQChains Y).d (k+1) k ≫ rationalizeCochain Y k a = 0 := by
  apply qChain_hom_ext
  intro σ
  change (rationalizeCochain Y k a).hom
    (((awQChains Y).d (k+1) k).hom (unitQ (k+1) σ)) = 0
  rw [←fromIntegerBasis_simplex,fromIntegerBasis_boundary,rationalizeCochain_readback]
  have he := ConcreteCategory.congr_hom ha (integralSimplexChain (k+1) σ)
  change a.hom (((intChains Y).d (k+1) k).hom (integralSimplexChain (k+1) σ)) = 0 at he
  rw [he,map_zero]

def homologyCoefficientMap (Y : TopCat.{0}) (k : ℕ) :
    (intChains Y).homology k ⟶ asIntegerModule.obj ((awQChains Y).homology k) :=
  PD06.ct08ActualAbsoluteZQ (X:=Y) k

lemma homologyCoefficientMap_cycle (Y : TopCat.{0}) (k : ℕ) (v : (intChains Y).cycles k) :
    (homologyCoefficientMap Y k).hom (((intChains Y).homologyπ k).hom v) =
      ((awQChains Y).homologyπ k).hom (PD06.rationalCycleFromIntegral (basisCoefficientChain Y) k v) :=
  (PD06.rationalCycleFromIntegral_π (basisCoefficientChain Y) k v).symm

lemma cocycleEvaluation_integer_rational (Y : TopCat.{0}) (k : ℕ)
    (a : (intChains Y).X k ⟶ intCoef) (ha : (intChains Y).d (k+1) k ≫ a = 0)
    (c : (intChains Y).homology k) :
    (cocycleEvaluation k (rationalizeCochain Y k a) (rationalizeCochain_closed Y k a ha)).hom
      ((homologyCoefficientMap Y k).hom c) =
        coefficientCast ((cocycleEvaluation k a ha).hom c) := by
  obtain ⟨v,rfl⟩ := ((ModuleCat.epi_iff_surjective ((intChains Y).homologyπ k)).mp inferInstance) c
  rw [homologyCoefficientMap_cycle,cocycleEvaluation_π,cocycleEvaluation_π,
    PD06.rationalCycleFromIntegral_i]
  exact rationalizeCochain_readback Y k a (((intChains Y).iCycles k).hom v)

lemma cocycleEvaluation_moduleClass {R : Type} [Ring R]
    (C : ChainComplex (ModuleCat.{0} R) ℕ) (k : ℕ) {M : ModuleCat.{0} R}
    (a : C.X k ⟶ M) (ha : C.d (k+1) k ≫ a = 0)
    (v : (C.sc k).g.hom.ker) :
    (cocycleEvaluation k a ha).hom (moduleHomologyClass (C.sc k) v) = a.hom v.val := by
  change (cocycleEvaluation k a ha).hom
    ((C.homologyπ k).hom ((C.sc k).moduleCatCyclesIso.inv.hom v)) = _
  rw [cocycleEvaluation_π]
  exact congrArg a.hom (ConcreteCategory.congr_hom (C.sc k).moduleCatCyclesIso_inv_iCycles v)

#print axioms cohomologyCoefficientMap
#print axioms cocycleEvaluation_integer_rational
#print axioms cocycleEvaluation_moduleClass
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalX
