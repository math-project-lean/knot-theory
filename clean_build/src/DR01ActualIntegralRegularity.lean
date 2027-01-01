import DR01LocalIntegralAssembly
import DR01NativeIntegralCoordinates

/-!
The genuine integral regularity record on SC01's original local filled
manifold, derived solely from the actual smoothness of the homotopy on its
closed time cylinder.  Neither smoothness of the integral, differentiation
under the integral, nor a homotopy identity is assumed.
-/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

open Set Manifold
open scoped ContDiff Manifold Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DR01

open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open GC01 SC01

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

local notation "F" => CapFilledCarrier x d n
local notation "IF" => modelWithCornersEuclideanHalfSpace 4

/-- The actual smooth GC12 homotopy supplies both analytic obligations for
the original SC01 integral operator, in all natural-number degrees. -/
theorem actualIntegralRegularity (V : TopologicalSpace.Opens F) (P : ℝ × V → V) :
    letI := capFilledChartedSpace x d n hn
    ContMDiffOn (𝓘(ℝ, ℝ).prod IF) IF ∞ P (Icc (0 : ℝ) 1 ×ˢ (univ : Set V)) →
      LocalIntegralRegularity x d n hn V P := by
  let _ := capFilledChartedSpace x d n hn
  let _ := capFilledIsManifold x d n hn
  intro hP
  refine ⟨?_, ?_⟩
  · intro k a
    exact nativeIntegralK_smooth IF hP k a
  · intro k a p
    exact nativeTimeIntegrand_intervalIntegrable IF hP k a p

#print axioms actualIntegralRegularity

end KnotHolonomy.ContractRevision20261117.SourceForward0306.DR01
