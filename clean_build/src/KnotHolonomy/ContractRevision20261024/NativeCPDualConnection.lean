import KnotHolonomy.ContractRevision20261024.NativeComplexDualSmooth
import KnotHolonomy.ContractRevision20261024.NativeComplexDualFrames
import KnotHolonomy.ContractRevision20261024.NativeCPDualGeometry

/-!
Construct the connection in the ORIGINAL CP dual carrier, on the proved
canonical same-topology Geometry, from the SAME C.lineReference.  The
original evaluation-differentiation, smoothness and prescribed two-collar
framing conditions are discharged from C.Conditions.line.  The connection
uses no global nonvanishing frame and no replacement topology.  Curvature
and integral comparison remain separate results; no Output or desired
curvature identity is assumed.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261024.NativeCPDualConnection
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 CPDualCharacteristicNumbers
open NativeCPDualGeometry NativeComplexConnectionLocality NativeComplexDualEvaluation

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (C : S.CharacteristicData)

def canonicalConnection : Connection S C (canonicalGeometry S C) := by
  letI := S.completion.surfaceT2
  letI := S.completion.surfaceCharts
  letI := S.completion.surfaceManifold
  letI := C.reducedLine.fiberBundle
  letI := C.reducedLine.complexBundle
  letI := C.reducedLine.realBundle
  letI := C.reducedLine.smoothBundle
  exact NativeComplexDualConnection.dualConnection (𝓡 2) C.lineReference

theorem canonicalDualConnectionCondition (hC : C.Conditions) :
    DualConnectionCondition S C (canonicalGeometry S C) (canonicalConnection S C) := by
  let := S.completion.surfaceT2
  let := S.completion.surfaceCharts
  let := S.completion.surfaceManifold
  let := C.reducedLine.fiberBundle
  let := C.reducedLine.complexBundle
  let := C.reducedLine.realBundle
  let := C.reducedLine.smoothBundle
  have hL : GlobalComplexLeibniz (𝓡 2) C.lineReference := hC.line.1.2.1
  intro f s hf hs p v
  exact dualConnection_evaluation (𝓡 2) C.lineReference hL f s hf hs p v

/-- Native smoothness on the original canonical Hom bundle. -/
theorem canonicalConnection_smooth (hC : C.Conditions) :
    letI := S.completion.surfaceCharts
    letI := S.completion.surfaceManifold
    letI := totalTopology S C
    letI := (canonicalGeometry S C).fiberBundle
    letI := (canonicalGeometry S C).realBundle
    CovariantDerivative.ContMDiffCovariantDerivative (canonicalConnection S C) ∞ := by
  let := S.completion.surfaceT2
  let := S.completion.surfaceCharts
  let := S.completion.surfaceManifold
  let := C.reducedLine.fiberBundle
  let := C.reducedLine.complexBundle
  let := C.reducedLine.realBundle
  let := C.reducedLine.smoothBundle
  exact NativeComplexDualSmooth.dualConnection_contMDiff (𝓡 2) C.lineReference
    hC.line.1.1 hC.line.1.2.1

/-- The actual two prescribed original dual units are parallel on the
same positive-width compact collars as the original line units. -/
theorem canonicalFramedCondition (hC : C.Conditions) :
    FramedCondition S C (canonicalGeometry S C) (canonicalConnection S C) := by
  let := S.completion.surfaceT2
  let := S.completion.surfaceCharts
  let := S.completion.surfaceManifold
  let := C.reducedLine.fiberBundle
  let := C.reducedLine.complexBundle
  let := C.reducedLine.realBundle
  let := C.reducedLine.smoothBundle
  have hL : GlobalComplexLeibniz (𝓡 2) C.lineReference := hC.line.1.2.1
  rcases hC.line.2 with ⟨r, hr, hout, hin⟩
  refine ⟨r, hr, ?_, ?_⟩
  · intro p hp
    let := C.reducedFrames.outerAtlas
    exact NativeComplexDualFrames.dualConnection_frame_eq_zero (𝓡 2)
      C.lineReference hL C.reducedFrames.outer (hout p hp).1 (hout p hp).2
  · intro p hp
    let := C.reducedFrames.innerAtlas
    exact NativeComplexDualFrames.dualConnection_frame_eq_zero (𝓡 2)
      C.lineReference hL C.reducedFrames.inner (hin p hp).1 (hin p hp).2

end KnotHolonomy.ContractRevision20261024.NativeCPDualConnection
