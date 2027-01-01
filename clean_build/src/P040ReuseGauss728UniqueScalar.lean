import P040ReuseGauss728OriginalScalar
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option maxRecDepth 1024
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TargetGauss728
open KnotHolonomy.Handoff20261011
open IntegralSingularLoopClass IntegralTorusGaussCycle IntegralHurewiczSphereEquator
open TargetLinkingGaussMap TargetPushOffSeparation

theorem original_equator_generator_coordinate :
    sphere2EquatorCoordinatesZ sphere2EquatorGeneratorZ = 1 := by
  have h := sphere2EquatorGeneratorZ_spans (sphere2EquatorCoordinatesZ.symm 1)
  have e := congrArg sphere2EquatorCoordinatesZ h
  simpa only [LinearEquiv.apply_symm_apply,one_smul] using e

theorem target_original_integral_scalar_unique (m : ℕ) (hm : 0<m) (ε : ℝ)
    (hε : ε ∈ Set.Ioo 0 (separationWidth m hm)) (i j : Fin 2) (z : ℤ) :
    ((HnFunctorZ 2).map (TopCat.ofHom (actualTargetGaussMap m hm ε hε i j))).hom torus2ClassZ =
      z • sphere2EquatorGeneratorZ ↔ z = targetEquatorGaussZ m hm i j := by
  rw [target_original_integral_class m hm ε hε i j]
  constructor
  · intro h
    have e := congrArg sphere2EquatorCoordinatesZ h
    simpa only [map_zsmul,original_equator_generator_coordinate,zsmul_eq_mul,mul_one,Int.cast_id] using e.symm
  · rintro rfl
    rfl
#print axioms target_original_integral_scalar_unique
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TargetGauss728
