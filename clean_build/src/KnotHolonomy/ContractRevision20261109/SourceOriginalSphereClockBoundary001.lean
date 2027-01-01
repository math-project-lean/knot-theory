import KnotHolonomy.ContractRevision20261109.SourceOriginalSphereEquatorReflection001
import KnotHolonomy.ContractRevision20261109.SourceSpatialSphereMayer001
import KnotHolonomy.ContractRevision20261109.SourceOriginalClockProduct001

/-! A literal integral two-boundary compares the actual original cube's
equator clock with MINUS the original positive loop. The chain is the
reflected old square/clock comparison plus the actual path-reversal
boundary. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory AlgebraicTopology
namespace KnotHolonomy.ContractRevision20261109.SourceOriginalSphereClockBoundary001
open DifferentialGeometry.Topology
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Topology.SingularLoopNaturality KnotHolonomy.Topology.CircleFundamentalGroup
open SourceOriginalSphereEquatorReflection001 SourceSpatialSphereMayer001
open SourceOriginalSpatialSphereChains001 SourceOriginalPlaneSquareEmbedding001
open SourceSphereHemisphereCover001 SourceSphereEquatorGeometry001
open SourceIntegralPathBoundaries001 SourceSquarePositiveClockBoundary001 SourceOriginalSquareProductRadial001
open SourceCapNormalClockWinding SourceIntegralChainQInterface001 SourceOriginalClockProduct001

theorem inverseClock_positive_chain :
    (integralSingularChainMap inverseClock).f 1 (pathChainI positiveLoop)=
      pathChainI positiveLoop.symm := by
  rw [pathChainI,integralSimplexChain_map,pathChainI]
  congr 1
  apply (integralSingularSimplexEquiv 1 Circle).injective
  apply ContinuousMap.ext
  intro t
  change inverseClock (positiveLoop (oneSimplexHomeomorph t))=positiveLoop.symm (oneSimplexHomeomorph t)
  exact congrArg (fun p:Path (1:Circle) 1=>p (oneSimplexHomeomorph t)) inverseClock_positive_path

theorem sphereCubeEquator_reflected_square :
    (integralSingularChainMap equatorCircleRetraction).f 1 sphereCubeEquatorChainI=
      (integralSingularChainMap inverseClock).f 1 radialSquareBoundaryChainI := by
  rw [sphereCubeEquator_original_square,integralChainMap_comp_apply,
    originalSphere_equator_plane_comp]
  rw [←integralChainMap_comp_apply]
  rfl

def originalSphereClockComparisonI : (integralSingularChains Circle).X 2 :=
  (integralSingularChainMap inverseClock).f 2 radialSquareClockComparisonI+
    reversalChainI positiveLoop

theorem originalSphereClockComparisonI_boundary :
    (integralSingularChains Circle).d 2 1 originalSphereClockComparisonI=
      (integralSingularChainMap equatorCircleRetraction).f 1 sphereCubeEquatorChainI+
        pathChainI positiveLoop := by
  rw [originalSphereClockComparisonI,map_add,←integralSingularChainMap_boundary,
    radialSquareClockComparisonI_boundary,map_sub,inverseClock_positive_chain,
    reversalChainI_boundary,sphereCubeEquator_reflected_square]
  abel

universe u
theorem rationalCycles_one_eq_of_boundary {X:Type u} [TopologicalSpace X]
    (a b:rationalCoefficient.{u}⟶(chainComplexQ X).cycles 1)
    (B:rationalCoefficient.{u}⟶(chainComplexQ X).X 2)
    (hB:B≫(chainComplexQ X).d 2 1=(a-b)≫(chainComplexQ X).iCycles 1) :
    a≫(chainComplexQ X).homologyπ 1=b≫(chainComplexQ X).homologyπ 1 := by
  apply sub_eq_zero.mp
  rw [←Preadditive.sub_comp]
  let c:=(a-b)≫(chainComplexQ X).iCycles 1
  have hc:c≫(chainComplexQ X).d 1 0=0 := by simp [c,Category.assoc]
  have hl:(chainComplexQ X).liftCycles c 0 (by simp) hc=a-b := by
    apply (cancel_mono ((chainComplexQ X).iCycles 1)).1
    rw [HomologicalComplex.liftCycles_i]
  rw [←hl]
  apply HomologicalComplex.liftCycles_homologyπ_eq_zero_of_boundary
    (chainComplexQ X) c 0 (by simp) B
  exact hB.symm

def sphereCubeClockCycleQ : rationalCoefficient ⟶ (chainComplexQ Circle).cycles 1 :=
  sphereCubeEquatorCycleQ ≫ HomologicalComplex.cyclesMap (chainMap equatorCircleRetraction) 1

theorem sphereCubeClockCycleQ_i :
    sphereCubeClockCycleQ ≫ (chainComplexQ Circle).iCycles 1=
      integralElementQ 1 ((integralSingularChainMap equatorCircleRetraction).f 1
        sphereCubeEquatorChainI) := by
  rw [sphereCubeClockCycleQ,Category.assoc,HomologicalComplex.cyclesMap_i,
    ←Category.assoc,sphereCubeEquatorCycleQ_i,sphereCubeEquatorChainQ,integralElementQ_naturality]

theorem integralElementQ_path {X:Type u} [TopologicalSpace X] {x y:X} (p:Path x y) :
    integralElementQ 1 (pathChainI p)=pathChain p := by
  rw [pathChainI,integralElementQ_simplex]
  rfl

theorem originalSphereClock_literal_rational_boundary :
    integralElementQ 2 originalSphereClockComparisonI ≫ (chainComplexQ Circle).d 2 1=
      (sphereCubeClockCycleQ-(-loopCycle positiveLoop)) ≫ (chainComplexQ Circle).iCycles 1 := by
  rw [integralElementQ_boundary,originalSphereClockComparisonI_boundary,
    integralElementQ_add,integralElementQ_path,sub_neg_eq_add,Preadditive.add_comp,
    sphereCubeClockCycleQ_i,loopCycle_iCycles]

theorem sphereCubeClockCycleQ_negative_positive :
    sphereCubeClockCycleQ ≫ (chainComplexQ Circle).homologyπ 1= -loopClassMap positiveLoop := by
  rw [rationalCycles_one_eq_of_boundary sphereCubeClockCycleQ (-loopCycle positiveLoop)
    (integralElementQ 2 originalSphereClockComparisonI) originalSphereClock_literal_rational_boundary,
    Preadditive.neg_comp]
  rfl

theorem sphereCubeEquator_class_negative_clock :
    sphereCubeEquatorCycleQ ≫ (chainComplexQ sphereEquatorOpen).homologyπ 1 ≫
      H1Functor.map (TopCat.ofHom equatorCircleRetraction)= -loopClassMap positiveLoop := by
  change sphereCubeEquatorCycleQ ≫ (chainComplexQ sphereEquatorOpen).homologyπ 1 ≫
    HomologicalComplex.homologyMap (chainMap equatorCircleRetraction) 1=_
  rw [HomologicalComplex.homologyπ_naturality,←Category.assoc]
  exact sphereCubeClockCycleQ_negative_positive

#print axioms originalSphereClockComparisonI_boundary
#print axioms sphereCubeEquator_class_negative_clock
end KnotHolonomy.ContractRevision20261109.SourceOriginalSphereClockBoundary001
