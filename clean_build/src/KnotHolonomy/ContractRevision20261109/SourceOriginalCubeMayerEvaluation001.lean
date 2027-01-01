import KnotHolonomy.ContractRevision20261109.SourceOriginalCubePunctureChains001
import KnotHolonomy.ContractRevision20261109.SourceRationalMayerVietorisThree001
import KnotHolonomy.ContractRevision20261109.SourceIntegralChainQInterface001

/-! Evaluate the actual Mayer boundary on the original cube puncture boundary.
All small chains and their common cycle are supplied by the unchanged cube.
The answer is minus its literal ordered square-product cycle. Its comparison
with the original clock torus remains a separate assertion. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory AlgebraicTopology Module
namespace KnotHolonomy.ContractRevision20261109.SourceOriginalCubeMayerEvaluation001
open DifferentialGeometry.Topology
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Topology.SingularLoopNaturality
open SourceIntegerRationalChain001 SourceRationalChainElement001 SourceIntegralCarrierBoundary001
open SourceOriginalCubePunctureChains001
open SourceIntegralChainQInterface001
open SourceRationalMayerVietorisCycle SourceRationalMayerVietorisSplit
open SourceRationalMayerVietorisAmbient SourceRationalMayerVietorisThree001

abbrev U : Set (TopCat.of OriginalPuncture) := originalPuncturedU
abbrev V : Set (TopCat.of OriginalPuncture) := originalPuncturedV

def originalCubeUChainQ : rationalCoefficient ⟶ (chainComplexQ U).X 3 :=
  integralElementQ 3 originalCubeUChain

def originalCubeVChainQ : rationalCoefficient ⟶ (chainComplexQ V).X 3 :=
  integralElementQ 3 originalCubeVChain

def originalCubeUVChainQ : rationalCoefficient ⟶ (chainComplexQ ↥(U∩V)).X 2 :=
  integralElementQ 2 originalCubeUVChain

theorem originalCubeUVChainQ_closed :
    originalCubeUVChainQ ≫ (chainComplexQ ↥(U∩V)).d 2 1=0 := by
  rw [originalCubeUVChainQ,integralElementQ_boundary,originalCubeUVChain_cycle,
    integralElementQ_zero]

def originalCubeUVPositiveCycleQ : rationalCoefficient ⟶ (chainComplexQ ↥(U∩V)).cycles 2 :=
  (chainComplexQ ↥(U∩V)).liftCycles originalCubeUVChainQ 1 (by simp)
    originalCubeUVChainQ_closed

theorem originalCubeUVPositiveCycleQ_i :
    originalCubeUVPositiveCycleQ ≫ (chainComplexQ ↥(U∩V)).iCycles 2=originalCubeUVChainQ :=
  HomologicalComplex.liftCycles_i _ _ _ _ _

theorem originalCubeUChainQ_boundary :
    originalCubeUChainQ ≫ (chainComplexQ U).d 3 2=
      (-originalCubeUVPositiveCycleQ) ≫ (chainComplexQ ↥(U∩V)).iCycles 2 ≫
        (intersectionLeft U V).f 2 := by
  rw [originalCubeUChainQ,integralElementQ_boundary,originalCubeUChain_boundary]
  rw [←Category.assoc,Preadditive.neg_comp,originalCubeUVPositiveCycleQ_i,
    Preadditive.neg_comp]
  change integralElementQ 2
      (-((integralSingularChainMap (ContinuousMap.inclusion inter_subset_left)).f 2
        originalCubeUVChain)) =
    -(integralElementQ 2 originalCubeUVChain ≫
      (chainMap (ContinuousMap.inclusion inter_subset_left)).f 2)
  rw [integralElementQ_naturality,integralElementQ_neg]

theorem originalCubeVChainQ_boundary :
    originalCubeVChainQ ≫ (chainComplexQ V).d 3 2=
      -((-originalCubeUVPositiveCycleQ) ≫ (chainComplexQ ↥(U∩V)).iCycles 2 ≫
        (intersectionRight U V).f 2) := by
  rw [originalCubeVChainQ,integralElementQ_boundary,originalCubeVChain_boundary]
  rw [←Category.assoc,Preadditive.neg_comp,originalCubeUVPositiveCycleQ_i,
    Preadditive.neg_comp,neg_neg]
  exact (integralElementQ_naturality
    (ContinuousMap.inclusion inter_subset_right) 2 originalCubeUVChain).symm

def originalCubeSmallCycleQ : rationalCoefficient ⟶ (actualSmallComplex U V).cycles 3 :=
  mvThreeSmallCycle U V originalCubeUChainQ originalCubeVChainQ
    (-originalCubeUVPositiveCycleQ) originalCubeUChainQ_boundary originalCubeVChainQ_boundary

def originalCubePunctureCycleQ : rationalCoefficient ⟶ (chainComplexQ OriginalPuncture).cycles 3 :=
  originalCubeSmallCycleQ ≫ HomologicalComplex.cyclesMap (actualSmallInclusionChain U V) 3

theorem originalCubePunctureCycleQ_i :
    originalCubePunctureCycleQ ≫ (chainComplexQ OriginalPuncture).iCycles 3=
      integralElementQ 3 originalCubePunctureBoundary := by
  rw [originalCubePunctureCycleQ,Category.assoc]
  rw [originalCubeSmallCycleQ,mvThreeSmallCycle_ambient (X:=TopCat.of OriginalPuncture)]
  change integralElementQ 3 originalCubeUChain ≫
      (chainMap (singularSubspaceInclusion U)).f 3+
    integralElementQ 3 originalCubeVChain ≫
      (chainMap (singularSubspaceInclusion V)).f 3=_
  rw [integralElementQ_naturality,integralElementQ_naturality,
    originalCubeUChain,originalCubeVChain,carrierChain_inclusion,carrierChain_inclusion]
  simp only [originalCubePunctureBoundary,integralElementQ_add]

theorem originalCubePunctureCycleQ_Mayer :
    originalCubePunctureCycleQ ≫ (chainComplexQ OriginalPuncture).homologyπ 3 ≫
      boundaryThree originalPuncturedU_isOpen originalPuncturedV_isOpen originalPuncturedUV_cover=
    -(originalCubeUVPositiveCycleQ ≫ (chainComplexQ ↥(U∩V)).homologyπ 2) := by
  unfold originalCubePunctureCycleQ
  rw [Category.assoc,←HomologicalComplex.homologyπ_naturality_assoc]
  change originalCubeSmallCycleQ ≫ (actualSmallComplex U V).homologyπ 3 ≫
    SSet.homologyMap (actualSmallSet U V).ι rationalCoefficient 3 ≫
      boundaryThree originalPuncturedU_isOpen originalPuncturedV_isOpen originalPuncturedUV_cover=_
  rw [originalCubeSmallCycleQ,mvThreeSmallCycle_boundary (X:=TopCat.of OriginalPuncture)]
  exact Preadditive.neg_comp _ _

#print axioms originalCubePunctureCycleQ_i
#print axioms originalCubePunctureCycleQ_Mayer
end KnotHolonomy.ContractRevision20261109.SourceOriginalCubeMayerEvaluation001
