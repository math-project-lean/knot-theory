import P040ClosedXReceiver
import P040DG05BasisExt
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06PhysicalRationalCoefficientCycles

/-! Literal integer-to-rational cochain extension on the same native
singular generators. It commutes with the actual differential. -/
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
open DG01 DG01.RationalCap P040DG05

abbrev intCoef : ModuleCat.{0} ℤ := CT06OriginalFrontCap24.coef ℤ
abbrev intChains (Y : TopCat.{0}) := integralSingularChains Y
abbrev intDual (Y : TopCat.{0}) :=
  (CT06NativeCapHomology.nativeCochains ℤ).obj (Opposite.op (intChains Y))
abbrev qDual (Y : TopCat.{0}) :=
  (CT06NativeCapHomology.nativeCochains ℚ).obj (Opposite.op (awQChains Y))

def coefficientCast : intCoef →+ coeff where
  toFun v := ULift.up (v.down : ℚ)
  map_zero' := rfl
  map_add' a b := by change ULift.up ((a.down+b.down:ℤ):ℚ) = _; rw [Int.cast_add]; rfl

def rationalizeCochain (Y : TopCat.{0}) (k : ℕ) (a : (intChains Y).X k ⟶ intCoef) :
    (awQChains Y).X k ⟶ coeff :=
  rationalCochainOnIntegral k (coefficientCast.comp a.hom.toAddMonoidHom)

theorem rationalizeCochain_readback (Y : TopCat.{0}) (k : ℕ)
    (a : (intChains Y).X k ⟶ intCoef) (c : Chain k Y) :
    (rationalizeCochain Y k a).hom (fromIntegerBasis k c) = coefficientCast (a.hom c) :=
  rationalCochainOnIntegral_readback k _ c

theorem rationalizeCochain_unit (Y : TopCat.{0}) (k : ℕ)
    (a : (intChains Y).X k ⟶ intCoef) (σ : integralSingularSimplex k Y) :
    (rationalizeCochain Y k a).hom (unitQ k σ) = coefficientCast (a.hom (integralSimplexChain k σ)) :=
  rationalCochainOnIntegral_unit k _ σ

def cochainDegree (Y : TopCat.{0}) (k : ℕ) :
    (intDual Y).X k ⟶ asIntegerModule.obj ((qDual Y).X k) :=
  ModuleCat.ofHom ({
    toFun := rationalizeCochain Y k
    map_zero' := by
      apply qChain_hom_ext
      intro σ
      rw [rationalizeCochain_unit]
      exact map_zero coefficientCast
    map_add' := by
      intro a b
      apply qChain_hom_ext
      intro σ
      change (rationalizeCochain Y k (a+b)).hom (unitQ k σ) =
        (rationalizeCochain Y k a).hom (unitQ k σ) + (rationalizeCochain Y k b).hom (unitQ k σ)
      rw [rationalizeCochain_unit,rationalizeCochain_unit,rationalizeCochain_unit]
      exact map_add coefficientCast _ _
  } : (intDual Y).X k →+ (qDual Y).X k).toIntLinearMap

theorem cochainDegree_comm (Y : TopCat.{0}) (k : ℕ) :
    cochainDegree Y k ≫ asIntegerModule.map ((qDual Y).d k (k+1)) =
      (intDual Y).d k (k+1) ≫ cochainDegree Y (k+1) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  apply qChain_hom_ext
  intro σ
  change (rationalizeCochain Y k a).hom
    (((awQChains Y).d (k+1) k).hom (unitQ (k+1) σ)) =
      (rationalizeCochain Y (k+1) ((intChains Y).d (k+1) k ≫ a)).hom (unitQ (k+1) σ)
  rw [←fromIntegerBasis_simplex,fromIntegerBasis_boundary,rationalizeCochain_readback,
    rationalizeCochain_readback]
  rfl

def cochainCoefficientMap (Y : TopCat.{0}) :
    intDual Y ⟶ (asIntegerModule.mapHomologicalComplex (ComplexShape.up ℕ)).obj (qDual Y) where
  f := cochainDegree Y
  comm' i j hij := by
    change i+1=j at hij
    subst j
    exact cochainDegree_comm Y i

def asIntegerCohomologyNat (k : ℕ) :
    asIntegerModule.mapHomologicalComplex (ComplexShape.up ℕ) ⋙
      HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) k ≅
    HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) k ⋙ asIntegerModule :=
  asIntegerModule.mapHomologicalComplexCompHomologyFunctorIso _ _

def cohomologyCoefficientMap (Y : TopCat.{0}) (k : ℕ) :
    (intDual Y).homology k ⟶ asIntegerModule.obj ((qDual Y).homology k) :=
  HomologicalComplex.homologyMap (cochainCoefficientMap Y) k ≫
    ((asIntegerCohomologyNat k).app (qDual Y)).hom

#print axioms rationalizeCochain_readback
#print axioms cochainCoefficientMap
#print axioms cohomologyCoefficientMap
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalX
