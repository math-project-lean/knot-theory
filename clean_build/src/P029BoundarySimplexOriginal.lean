import P029BoundarySimplex
import P029BoundaryAnalyticFaces

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
open Set Function Manifold CategoryTheory
open scoped ContDiff Manifold Topology Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P029Boundary
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SC01 SC20Actual GC01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
local notation "B" => SC01.Boundary x d n hn
local instance : ChartedSpace (Fin 3 → ℝ) B := actualBoundaryChartedSpace x d n hn
local instance : IsManifold 𝓘(ℝ,Fin 3 → ℝ) ∞ B := actualBoundary_smoothAtlas x d n hn

theorem simplex_original (k : ℕ) (s : (nativeBoundary x d n hn) _⦋k⦌) :
    simplex x d n hn k s = (show (TopCat.toSSet.obj (TopCat.of B)) _⦋k⦌ from s.val) := by
  apply (TopCat.toSSetObjEquiv (TopCat.of B) (Opposite.op ⦋k⦌)).injective
  ext w
  rw [simplex_point]
  rfl

theorem simplex_face (k : ℕ) (i : Fin (k+2)) (s : (nativeBoundary x d n hn) _⦋k+1⦌) :
    P029BoundaryAnalytic.simplexFace B k i (simplex x d n hn (k+1) s) =
      simplex x d n hn k ((nativeBoundary x d n hn).map (SimplexCategory.δ i).op s) := by
  rw [simplex_original,simplex_original]
  rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029Boundary
