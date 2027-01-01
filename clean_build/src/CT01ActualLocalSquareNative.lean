import CT01OriginalSignedCT08SameCutCycle
noncomputable section
set_option autoImplicit false
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open CT01OriginalIntegralClockRectangle CT01OriginalIntegralClockRectangleEdges
open KnotHolonomy.ContractRevision20261109.SourceSingularSquareSubdivision
open KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Handoff20261011.IntegralHurewiczTorusLocalCycle
namespace CT01ActualLocalSquareNative
#print square2ChainZ
#print squareSimplexAZ
#print squareSimplexBZ
#print squareInteriorZ
#print KnotHolonomy.Topology.SingularLoopClass.triangleSquareA
#print KnotHolonomy.Topology.SingularLoopClass.triangleSquareB
theorem native_square_posts_as_rectangle {Y : Type} [TopologicalSpace Y]
    (F : C(unitInterval × unitInterval,Y)) :
    (CT01OutgoingSameSeamSupportedChain.push F).f 2 (square2ChainZ (ULift.up (1:ℤ))) = rectangleZ F := by
  have h : square2ChainZ (ULift.up (1:ℤ)) = rectangleZ (ContinuousMap.id _) := by
    unfold rectangleZ rectangleTriangle vertexSimplex
    rw [simplexSquare_A,simplexSquare_B,ContinuousMap.id_comp,ContinuousMap.id_comp]
    rfl
  rw [h,rectangleZ_push,ContinuousMap.comp_id]
#print axioms native_square_posts_as_rectangle
end CT01ActualLocalSquareNative
