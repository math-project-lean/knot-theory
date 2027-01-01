import P040ReuseRotation734Actual
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000
set_option maxRecDepth 1024
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Rotation734
open KnotHolonomy.Handoff20261011
open IntegralSingularLoopClass IntegralHurewiczSphereEquator IntegralHurewiczSphereSigns

theorem cyclicLinear_det : LinearMap.det cyclicLinear = 1 := by
  have hm : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis cyclicLinear =
      !![0,1,0;0,0,1;1,0,0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, hm]
  norm_num [Matrix.det_fin_three]

theorem cyclicSphere_integral_H2 (h : HnZ 2 TauCeti.Sphere2) :
    ((HnFunctorZ 2).map (TopCat.ofHom cyclicSphere)).hom h = h := by
  have hs := unitSphereMap_homology_sign 2 (by decide)
    (by simp [E]) cyclicIsometry h
  change _ = (SignType.sign (LinearMap.det cyclicLinear) : ℤ) • h at hs
  simp only [cyclicLinear_det] at hs
  convert hs using 1 <;> simp [cyclicSphere]

theorem cyclicSphere_original_equator_generator :
    ((HnFunctorZ 2).map (TopCat.ofHom cyclicSphere)).hom sphere2EquatorGeneratorZ =
      sphere2EquatorGeneratorZ := cyclicSphere_integral_H2 _
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Rotation734
