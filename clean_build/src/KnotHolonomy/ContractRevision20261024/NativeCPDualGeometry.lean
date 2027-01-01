import KnotHolonomy.ContractRevision20261024.NativeCPDualTopology
import KnotHolonomy.ContractRevision20261024.NativeComplexHomSmooth

/-!
Canonical smooth geometry on the literal complex dual of the native
reduced line of the SAME original ASDSetup.Raw/CharacteristicData. The
original Hom carrier/topology is retained and every Geometry field is
constructed. Connections, curvature signs and indices are separate outputs.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
open Set Bundle Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261024.NativeCPDualGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open CPDualCharacteristicNumbers NativeCPDualTopology

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (C : S.CharacteristicData)

theorem canonicalSmoothBundle :
    letI := S.completion.surfaceCharts
    letI := totalTopology S C
    letI := canonicalFiberBundle S C
    letI := canonicalRealBundle S C
    ContMDiffVectorBundle ∞ Model (Fiber S) (𝓡 2) := by
  letI := S.completion.surfaceCharts
  letI := S.completion.surfaceManifold
  letI := C.reducedLine.fiberBundle
  letI := C.reducedLine.complexBundle
  letI := C.reducedLine.realBundle
  letI := C.reducedLine.smoothBundle
  exact NativeComplexHomSmooth.complexLineHom_real_smooth (𝓡 2)
    (E₁ := NativeFiber S) (E₂ := Bundle.Trivial (Completion.Surface d) ℂ)

/-- An actual unconditional construction of the original dual Geometry. -/
def canonicalGeometry : Geometry S C where
  fiberBundle := canonicalFiberBundle S C
  complexBundle := canonicalComplexBundle S C
  realBundle := canonicalRealBundle S C
  smoothBundle := canonicalSmoothBundle S C

end KnotHolonomy.ContractRevision20261024.NativeCPDualGeometry
