import P040ReuseCoefficient730Homology
import P040ReuseGauss728UniqueScalar
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000
set_option maxRecDepth 1024
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Gauss730Actual
open KnotHolonomy.Handoff20261011
open IntegralSingularLoopClass IntegralTorusGaussCycle IntegralHurewiczSphereEquator
open TargetLinkingGaussMap TargetPushOffSeparation
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass
open Gauss730Coefficient TargetGauss728

def originalTorusCoefficientQ : (chainComplexQ Torus).homology 2 :=
  integerRationalHomologyMap (singularSet Torus) 2 torus2ClassZ

def originalOutwardSphereCoefficientQ : (chainComplexQ Sphere2).homology 2 :=
  integerRationalHomologyMap (singularSet Sphere2) 2 sphere2EquatorGeneratorZ

theorem actual_reflected_gauss_rational_coefficient (m : ℕ) (hm : 0<m) (ε : ℝ)
    (hε : ε ∈ Set.Ioo 0 (separationWidth m hm)) (i j : Fin 2) :
    SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (actualTargetGaussMap m hm ε hε i j)))
      rationalCoefficient 2 originalTorusCoefficientQ =
      (targetEquatorGaussZ m hm i j : ℚ) • originalOutwardSphereCoefficientQ := by
  have h := congrArg (fun f => f torus2ClassZ)
    (integerRationalHomologyMap_naturality
      (TopCat.toSSet.map (TopCat.ofHom (actualTargetGaussMap m hm ε hε i j))) 2)
  change integerRationalHomologyMap (singularSet Sphere2) 2
    (((HnFunctorZ 2).map (TopCat.ofHom (actualTargetGaussMap m hm ε hε i j))).hom torus2ClassZ) = _ at h
  rw [target_original_integral_class m hm ε hε i j,map_zsmul] at h
  exact h.symm.trans (Int.cast_smul_eq_zsmul ℚ (targetEquatorGaussZ m hm i j)
    originalOutwardSphereCoefficientQ).symm
#print axioms actual_reflected_gauss_rational_coefficient
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Gauss730Actual
