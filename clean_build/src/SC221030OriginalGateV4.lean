import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC01
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC20
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.IF03
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Manifold
open scoped ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22R1
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
/-- Original pullback-D law on a genuinely smooth source map. The later
closed-simplex local-gluing bridge is NOT claimed by this gate. -/
theorem actual_source_pullback_D (m k : ℕ)
 (s : (Fin m → ℝ) → SC01.Filled x d n)
 (hs : letI := capFilledChartedSpace x d n hn; ContMDiff 𝓘(ℝ, Fin m → ℝ) (𝓡∂4) ∞ s) :
 letI := capFilledChartedSpace x d n hn;
 letI := capFilledIsManifold x d n hn;
 (SC01.nativeD 𝓘(ℝ, Fin m → ℝ) k).comp
   (SC01.nativeSmoothPullback (𝓡∂4) 𝓘(ℝ, Fin m → ℝ) hs k) =
 (SC01.nativeSmoothPullback (𝓡∂4) 𝓘(ℝ, Fin m → ℝ) hs (k+1)).comp
   (SC01.nativeD (𝓡∂4) k) := by
 let := capFilledChartedSpace x d n hn
 let := capFilledIsManifold x d n hn
 exact SC01.nativeD_pullback (𝓡∂4) 𝓘(ℝ, Fin m → ℝ) hs k
#check SC20.actual
#check SC20Actual.hasSmoothNeighborhood
#check actualIF03Data.simplexStokes
#print axioms actual_source_pullback_D
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22R1
