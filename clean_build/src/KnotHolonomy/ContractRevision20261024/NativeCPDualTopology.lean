import KnotHolonomy.ContractRevision20261024.NativeComplexBundleRealStructure

/-!
The canonical Hom fiber-bundle and both scalar structures on the actual
complex dual of the given native reduced line. The carrier and total-space
topology are exactly those fixed in CPDualCharacteristicNumbers. This
supplies three structural fields; real smoothness, a dual connection and
curvature/index conclusions are not asserted here.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
open Set Bundle Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261024.NativeCPDualTopology
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open CPDualCharacteristicNumbers

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (C : S.CharacteristicData)

def canonicalFiberBundle : letI := totalTopology S C; FiberBundle Model (Fiber S) := by
  letI := C.reducedLine.fiberBundle
  letI := C.reducedLine.complexBundle
  exact inferInstance

theorem canonicalComplexBundle : letI := totalTopology S C
    letI := canonicalFiberBundle S C; VectorBundle ℂ Model (Fiber S) := by
  letI := C.reducedLine.fiberBundle
  letI := C.reducedLine.complexBundle
  exact inferInstance

theorem canonicalRealBundle : letI := totalTopology S C
    letI := canonicalFiberBundle S C; VectorBundle ℝ Model (Fiber S) := by
  letI := totalTopology S C
  letI := canonicalFiberBundle S C
  letI := canonicalComplexBundle S C
  exact NativeComplexBundleRealStructure.realVectorBundle

end KnotHolonomy.ContractRevision20261024.NativeCPDualTopology
