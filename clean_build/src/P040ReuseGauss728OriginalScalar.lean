import KnotHolonomy.ProofContracts20261013.ClassicalPairing
import KnotHolonomy.Handoff20261011.IntegralHurewiczGaussParameter
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option maxRecDepth 1024
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TargetGauss728
open KnotHolonomy.Handoff20261011
open IntegralSingularLoopClass IntegralTorusGaussCycle IntegralHurewiczSphereEquator
open TargetLinkingGaussMap TargetPushOffSeparation IntegralHurewiczGaussParameter
open KnotHolonomy.ProofContracts20261013.Classical
/-- Actual target Gauss scalar in the original equator-generator convention.
This definition neither identifies it with a Seifert matrix nor computes entries. -/
def targetEquatorGaussZ (m : ℕ) (hm : 0<m) (i j : Fin 2) : ℤ :=
  gaussCoordinate (canonicalActualTargetGaussMaps m hm i j)

theorem originalGaussCoordinate_mappedClass (G : C(Torus,Sphere2)) :
    gaussCoordinate G = sphere2EquatorCoordinatesZ (mappedTorus2ClassZ G) := by
  unfold gaussCoordinate
  rw [torus2ClassZ_naturality]

theorem target_original_scalar_independent (m : ℕ) (hm : 0<m) (ε : ℝ)
    (hε : ε ∈ Set.Ioo 0 (separationWidth m hm)) (i j : Fin 2) :
    gaussCoordinate (actualTargetGaussMap m hm ε hε i j) = targetEquatorGaussZ m hm i j := by
  rw [originalGaussCoordinate_mappedClass,actualTargetGaussMap_class_eq_canonical]
  rw [targetEquatorGaussZ,originalGaussCoordinate_mappedClass]
  rfl

theorem target_original_integral_class (m : ℕ) (hm : 0<m) (ε : ℝ)
    (hε : ε ∈ Set.Ioo 0 (separationWidth m hm)) (i j : Fin 2) :
    ((HnFunctorZ 2).map (TopCat.ofHom (actualTargetGaussMap m hm ε hε i j))).hom torus2ClassZ =
      targetEquatorGaussZ m hm i j • sphere2EquatorGeneratorZ := by
  have h := sphere2EquatorGeneratorZ_spans
    (((HnFunctorZ 2).map (TopCat.ofHom (actualTargetGaussMap m hm ε hε i j))).hom torus2ClassZ)
  change gaussCoordinate (actualTargetGaussMap m hm ε hε i j) • sphere2EquatorGeneratorZ = _ at h
  rw [target_original_scalar_independent m hm ε hε i j] at h
  exact h.symm
#print axioms target_original_scalar_independent
#print axioms target_original_integral_class
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TargetGauss728
