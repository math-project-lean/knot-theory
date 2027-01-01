import SC22CochainAlgebra
import SC221030ActualAffineSimplexV2

/-! Original SC22 coefficient integration specialized to the actual boundary model.
The proof follows the adopted P023 local construction with model 𝓘(ℝ, Fin 3 → ℝ);
its coefficient integral, source orientation, and signed faces remain the original ones. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
open Set Function Filter Manifold Convexity CategoryTheory MeasureTheory
open scoped ContDiff Manifold Simplicial Topology BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P029BoundaryAnalytic
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SC22R1 SC22 SC20Actual

section OriginalProof0
theorem actual_local_affine_extension
 (M : Type) [TopologicalSpace M] [ChartedSpace (Fin 3 → ℝ) M] [IsManifold (𝓘(ℝ,Fin 3 → ℝ)) ∞ M] (m : ℕ)
 (s : (TopCat.toSSet.obj (TopCat.of (M))).obj (Opposite.op ⦋m⦌))
 (hs : SC20Actual.hasSmoothNeighborhood (𝓘(ℝ,Fin 3 → ℝ)) (Opposite.op ⦋m⦌) s)
 (z : IF01.Coordinates m) (hz : z ∈ IF01.coordinateSimplex m) :
 ∃ p : M, ∃ V : Set (IF01.Coordinates m), IsOpen V ∧ z ∈ V ∧
 ∃ f : IF01.Coordinates m → (Fin 3 → ℝ),
 (∀ y ∈ V, ContDiffAt ℝ ∞ f y) ∧
 (∀ y (hy : y ∈ IF01.coordinateSimplex m), y ∈ V →
  (TopCat.toSSetObjEquiv (TopCat.of (M)) (Opposite.op ⦋m⦌) s)
    (affineSimplexPoint m y hy) ∈ (extChartAt (𝓘(ℝ,Fin 3 → ℝ)) p).source) ∧
 (∀ y (hy : y ∈ IF01.coordinateSimplex m), y ∈ V →
  f y = extChartAt (𝓘(ℝ,Fin 3 → ℝ)) p
   ((TopCat.toSSetObjEquiv (TopCat.of (M)) (Opposite.op ⦋m⦌) s)
    (affineSimplexPoint m y hy))) := by

 obtain ⟨p,U,hU,hzU,hsrc,F,hF,hFs⟩ := hs (affineSimplexPoint m z hz)
 refine ⟨p,IF03.toBarycentric m ⁻¹' U,hU.preimage (affineBarycentric_smooth m).continuous,
   hzU,F ∘ IF03.toBarycentric m,?_,?_,?_⟩
 · intro y hy
   have hh := (hF (IF03.toBarycentric m y) hy).comp y
     (affineBarycentric_smooth m).contMDiff.contMDiffAt
   exact contMDiffAt_iff_contDiffAt.mp hh
 · intro y hy hV
   exact hsrc (affineSimplexPoint m y hy) hV
 · intro y hy hV
   exact hFs (affineSimplexPoint m y hy) hV
#print axioms affineSimplexPoint
#print axioms actual_local_affine_extension

end OriginalProof0

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029BoundaryAnalytic
