import KnotHolonomy.ContractRevision20261109.SourceOriginalCubeRayChains001
import KnotHolonomy.ContractRevision20261109.SourceOriginalCubeRelativeEvaluation001
import KnotHolonomy.ContractRevision20261109.SourcePinchedMayerNaturality001

/-! Evaluate the SAME original relative four-cube under the ACTUAL
opposite-ray Mayer boundary. The output is the literal spatial cube
boundary under the already fixed reflected sphere projection. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory AlgebraicTopology
namespace KnotHolonomy.ContractRevision20261109.SourceOriginalCubeRayEvaluation001
open DifferentialGeometry.Topology
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Topology.SingularLoopNaturality
open SourceIntegralCarrierBoundary001 SourceIntegralChainQInterface001
open SourceOriginalCubeRayChains001 SourceAmbientFourCover001 SourceCapSmallConePair
open SourceOriginalCubePunctureChains001 SourceOriginalCubeMayerEvaluation001
open SourceOriginalCubeFourClass001 SourceOriginalCubeRelativeEvaluation001
open SourceRationalMayerVietorisCycle SourceRationalMayerVietorisSplit
open SourceRationalMayerVietorisAmbient SourceRationalMayerVietorisThree001
open SourcePinchedMayerNaturality001

def originalRayUChainQ : rationalCoefficient ⟶ (chainComplexQ RU).X 3 :=
  integralElementQ 3 originalRayUChain
def originalRayVChainQ : rationalCoefficient ⟶ (chainComplexQ RV).X 3 :=
  integralElementQ 3 originalRayVChain
def originalRayUVChainQ : rationalCoefficient ⟶ (chainComplexQ ambientEquatorOpen).X 2 :=
  integralElementQ 2 originalRayUVChain

theorem originalRayUVChainQ_closed :
    originalRayUVChainQ ≫ (chainComplexQ ambientEquatorOpen).d 2 1=0 := by
  rw [originalRayUVChainQ,integralElementQ_boundary,originalRayUVChain_cycle,integralElementQ_zero]

def originalRaySpatialCycleQ : rationalCoefficient ⟶ (chainComplexQ ambientEquatorOpen).cycles 2 :=
  (chainComplexQ ambientEquatorOpen).liftCycles originalRayUVChainQ 1 (by simp)
    originalRayUVChainQ_closed

theorem originalRaySpatialCycleQ_i :
    originalRaySpatialCycleQ ≫ (chainComplexQ ambientEquatorOpen).iCycles 2=originalRayUVChainQ :=
  HomologicalComplex.liftCycles_i _ _ _ _ _

theorem originalRayUChainQ_boundary :
    originalRayUChainQ ≫ (chainComplexQ RU).d 3 2=
      originalRaySpatialCycleQ ≫ (chainComplexQ ambientEquatorOpen).iCycles 2 ≫
        (intersectionLeft RU RV).f 2 := by
  rw [originalRayUChainQ,integralElementQ_boundary,originalRayUChain_boundary,
    ←Category.assoc,originalRaySpatialCycleQ_i]
  exact (integralElementQ_naturality
    (ContinuousMap.inclusion inter_subset_left) 2 originalRayUVChain).symm

theorem originalRayVChainQ_boundary :
    originalRayVChainQ ≫ (chainComplexQ RV).d 3 2=
      -(originalRaySpatialCycleQ ≫ (chainComplexQ ambientEquatorOpen).iCycles 2 ≫
        (intersectionRight RU RV).f 2) := by
  rw [originalRayVChainQ,integralElementQ_boundary,originalRayVChain_boundary,
    ←Category.assoc,originalRaySpatialCycleQ_i,integralElementQ_neg]
  rw [←integralElementQ_naturality]
  rfl

def originalRaySmallCycleQ : rationalCoefficient ⟶ (actualSmallComplex RU RV).cycles 3 :=
  mvThreeSmallCycle RU RV originalRayUChainQ originalRayVChainQ
    originalRaySpatialCycleQ originalRayUChainQ_boundary originalRayVChainQ_boundary

theorem originalRaySmallCycleQ_original :
    originalRaySmallCycleQ ≫ HomologicalComplex.cyclesMap
      (actualSmallInclusionChain RU RV) 3=originalCubePunctureCycleQ := by
  have hr : originalCubePunctureCycleQ ≫ (chainComplexQ AmbientFourPuncture).iCycles 3=
      integralElementQ 3 originalCubePunctureBoundary := originalCubePunctureCycleQ_i
  apply (cancel_mono ((chainComplexQ AmbientFourPuncture).iCycles 3)).1
  rw [Category.assoc,originalRaySmallCycleQ,mvThreeSmallCycle_ambient,
    hr]
  change integralElementQ 3 originalRayUChain ≫
      (chainMap (singularSubspaceInclusion RU)).f 3+
    integralElementQ 3 originalRayVChain ≫
      (chainMap (singularSubspaceInclusion RV)).f 3=_
  rw [integralElementQ_naturality,integralElementQ_naturality,
    originalRayUChain,originalRayVChain,carrierChain_inclusion,carrierChain_inclusion,
    ←integralElementQ_add,rayPunctureSum_original]

theorem originalCubePunctureCycleQ_ray_Mayer :
    originalCubePunctureCycleQ ≫ (chainComplexQ AmbientFourPuncture).homologyπ 3 ≫
      ambientMayerBoundary rationalCoefficient=
    originalRaySpatialCycleQ ≫ (chainComplexQ ambientEquatorOpen).homologyπ 2 := by
  rw [←originalRaySmallCycleQ_original,Category.assoc,
    ←HomologicalComplex.homologyπ_naturality_assoc]
  change originalRaySmallCycleQ ≫ (actualSmallComplex RU RV).homologyπ 3 ≫
    SSet.homologyMap (actualSmallSet RU RV).ι rationalCoefficient 3 ≫
      boundaryThree ambientPositiveOpen_isOpen ambientNegativeOpen_isOpen ambientFour_cover=_
  exact mvThreeSmallCycle_boundary RU RV ambientPositiveOpen_isOpen ambientNegativeOpen_isOpen
    ambientFour_cover originalRayUChainQ originalRayVChainQ originalRaySpatialCycleQ
      originalRayUChainQ_boundary originalRayVChainQ_boundary

theorem originalAmbientCubeFourClassQ_ray_value :
    ambientRelativeToSphere rationalCoefficient originalAmbientCubeFourClassQ=
      SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom ambientEquatorProjection)) rationalCoefficient 2
        ((chainComplexQ ambientEquatorOpen).homologyπ 2
          (originalRaySpatialCycleQ (ULift.up (1:ℚ)))) := by
  change SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom ambientEquatorProjection)) rationalCoefficient 2
    (ambientMayerBoundary rationalCoefficient
      (ambientFourPuncturedPair.singularHomologyδ rationalCoefficient 4 3 rfl
        originalAmbientCubeFourClassQ))=_
  rw [originalAmbientCubeFourClassQ_pair_boundary]
  exact congrArg
    (fun z:(chainComplexQ ambientEquatorOpen).homology 2=>
      SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom ambientEquatorProjection)) rationalCoefficient 2 z)
    (congrArg (fun f=>f (ULift.up (1:ℚ))) originalCubePunctureCycleQ_ray_Mayer)

#print axioms originalCubePunctureCycleQ_ray_Mayer
#print axioms originalAmbientCubeFourClassQ_ray_value
end KnotHolonomy.ContractRevision20261109.SourceOriginalCubeRayEvaluation001
