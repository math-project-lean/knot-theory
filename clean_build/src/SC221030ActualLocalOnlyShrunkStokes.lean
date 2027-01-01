import SC221030ShrunkCoefficientNaturalityV2
import SC221030OriginalIF03LocalConsumer
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Filter Manifold Convexity CategoryTheory MeasureTheory
open scoped ContDiff Manifold Simplicial Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22R1
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
theorem actual_local_only_shrunk_stokes
 (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n) (k : ℕ)
 (s : (TopCat.toSSet.obj (TopCat.of (SC01.Filled x d n))).obj (Opposite.op ⦋k+1⦌))
 (hs : letI := capFilledChartedSpace x d n hn;
   SC20Actual.hasSmoothNeighborhood (𝓡∂4) (Opposite.op ⦋k+1⦌) s)
 (omega : SC01.OmegaF x d n hn k) :
 letI := capFilledChartedSpace x d n hn;
 letI := capFilledIsManifold x d n hn;
 ∃ (alpha : IF01.Coordinates (k+1) → (IF01.Coordinates (k+1)) [⋀^Fin k]→L[ℝ] ℂ)
   (beta : IF01.Coordinates (k+1) → (IF01.Coordinates (k+1)) [⋀^Fin (k+1)]→L[ℝ] ℂ),
 ContDiffOn ℝ ∞ alpha (IF01.coordinateSimplex (k+1)) ∧
 ContDiffOn ℝ ∞ beta (IF01.coordinateSimplex (k+1)) ∧
 ActualAffineReadback x d n hn (k+1) k s omega alpha ∧
 ActualAffineReadback x d n hn (k+1) (k+1) s (SC01.nativeD (𝓡∂4) k omega) beta ∧
 ∀ (e : ℝ), 0<e → e≤1 →
 (∫ y in IF01.coordinateSimplex (k+1),
   shrunkCoefficient (k+1) (k+1) beta e y (Pi.basisFun ℝ (Fin (k+1)))) =
 IF03.boundaryIntegral k (shrunkCoefficient (k+1) k alpha e) := by
 let := capFilledChartedSpace x d n hn
 let := capFilledIsManifold x d n hn
 obtain ⟨alpha,beta,ha,hb,ra,rb,hD⟩ := actual_glued_pullback_native_D x d n hn (k+1) k s hs omega
 refine ⟨alpha,beta,ha,hb,ra,rb,?_⟩
 intro e he he1
 obtain ⟨hO,hK⟩ := affine_inner_shrink_open_neighborhood (k+1) he he1
 apply original_IF03_local_stokes k _ _ _ hO hK (shrunk_coefficient_smooth (k+1) k alpha ha e)
 intro z hz
 exact shrunk_coefficient_D (k+1) k alpha beta ha hD e z (hK hz)
#print axioms actual_local_only_shrunk_stokes
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22R1
