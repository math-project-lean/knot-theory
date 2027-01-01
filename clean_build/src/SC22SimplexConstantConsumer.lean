import SC22SimplexDegreeZero
import SC22DegreeZeroConstant

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open CategoryTheory
open scoped Manifold Simplicial

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22R1
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapFilledChartedSpace

theorem simplexIntegral_constantZeroForm
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
    (s : (TopCat.toSSet.obj (TopCat.of (SC01.Filled x d n))).obj (Opposite.op ⦋0⦌))
    (hs : letI := capFilledChartedSpace x d n hn;
      SC20Actual.hasSmoothNeighborhood (𝓡∂4) (Opposite.op ⦋0⦌) s)
    (c : ℂ) : simplexIntegral x d n hn 0 s hs (constantZeroForm x d n hn c) = c := by
  rw [simplexIntegral_degreeZero]
  rfl

#print axioms simplexIntegral_constantZeroForm
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22R1
