import P040ReuseSphere759FinalEquality
import P040OriginalXPositiveCoefficient
import DG11R1025CanonicalFirstCopy
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option maxRecDepth 5000
open CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040Sphere
open DG01 DG01.RationalCap
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.Handoff20261011.IntegralHurewiczSphereEquator
open KnotHolonomy.Handoff20261011.TargetLinkingGaussMap
variable (Y : TopCat.{0}) (k : ℕ)

lemma gaussChain_readback (c : (integralSingularChains Y).X k) :
    ((Gauss730Coefficient.integerRationalChainMap (TopCat.toSSet.obj Y)).f k).hom c =
      fromIntegerBasis k c := by
  have h := fromIntegerBasis_unique k
    (((Gauss730Coefficient.integerRationalChainMap (TopCat.toSSet.obj Y)).f k).hom.toAddMonoidHom)
    (fun σ => Gauss730Coefficient.integerRationalChainMap_simplex_one (TopCat.toSSet.obj Y) σ)
  exact DFunLike.congr_fun h c

def gaussRationalCycle (z : (integralSingularChains Y).cycles k) : (awQChains Y).cycles k :=
  (((awQChains Y).sc k).mapCyclesIso Gauss730Coefficient.rationalRestriction).hom.hom
    ((HomologicalComplex.cyclesMap
      (Gauss730Coefficient.integerRationalChainMap (TopCat.toSSet.obj Y)) k).hom z)

lemma gaussRationalCycle_i (z : (integralSingularChains Y).cycles k) :
    ((awQChains Y).iCycles k).hom (gaussRationalCycle Y k z) =
      fromIntegerBasis k (((integralSingularChains Y).iCycles k).hom z) := by
  have h := ConcreteCategory.congr_hom (Gauss730Coefficient.rationalCycleImage_i ((awQChains Y).sc k))
    ((HomologicalComplex.cyclesMap
      (Gauss730Coefficient.integerRationalChainMap (TopCat.toSSet.obj Y)) k).hom z)
  exact h.trans ((ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i
    (Gauss730Coefficient.integerRationalChainMap (TopCat.toSSet.obj Y)) k) z).trans
      (gaussChain_readback Y k _))

lemma gaussRationalCycle_π (z : (integralSingularChains Y).cycles k) :
    ((awQChains Y).homologyπ k).hom (gaussRationalCycle Y k z) =
      (Gauss730Coefficient.integerRationalHomologyMap (TopCat.toSSet.obj Y) k).hom
        (((integralSingularChains Y).homologyπ k).hom z) := by
  let f := Gauss730Coefficient.integerRationalChainMap (TopCat.toSSet.obj Y)
  have h := ConcreteCategory.congr_hom (Gauss730Coefficient.rationalCycleImage_π ((awQChains Y).sc k))
    ((HomologicalComplex.cyclesMap f k).hom z)
  have h' := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality f k) z
  exact h.trans (congrArg
    (((awQChains Y).sc k).mapHomologyIso Gauss730Coefficient.rationalRestriction).hom.hom h'.symm)

/-- Both original coefficient maps send the same integral singular cycles
to the same rational cycles. No rank-one or scalar comparison is used. -/
theorem gauss_homology_coefficient (c : (integralSingularChains Y).homology k) :
    (Gauss730Coefficient.integerRationalHomologyMap (TopCat.toSSet.obj Y) k).hom c =
      (P040OriginalX.homologyCoefficientMap Y k).hom c := by
  obtain ⟨z,rfl⟩ := (ModuleCat.epi_iff_surjective ((integralSingularChains Y).homologyπ k)).mp inferInstance c
  rw [←gaussRationalCycle_π,P040OriginalX.homologyCoefficientMap_cycle]
  apply congrArg ((awQChains Y).homologyπ k).hom
  apply (awQChains Y).moduleCat_iCycles_injective k
  rw [gaussRationalCycle_i,PD06.rationalCycleFromIntegral_i]
  rfl

/-- The exact original DG08 positive sphere class is the coefficient image
of the unchanged outward integral sphere generator. -/
theorem sphere_positive_coefficient :
    (P040OriginalX.homologyCoefficientMap (TopCat.of Sphere2) 2).hom sphere2EquatorGeneratorZ =
      DG08.currentPositiveSphereGenerator := by
  rw [←gauss_homology_coefficient]
  exact Sphere759.originalOutwardCoefficient_eq_historicalUnit

#print axioms gauss_homology_coefficient
#print axioms sphere_positive_coefficient
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040Sphere
