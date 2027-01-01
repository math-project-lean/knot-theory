import P026OrdinaryCovariantReadback
import P053E29RawOriginalNativePhysicalCore

/-! The unchanged actual global adjoint frame in a fixed original regular
native chart. Both its smoothness and its literal readback are inherited
from the original frame and preferred bundle trivialization. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOriginalRegularFrame
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open P026Ordinary
universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

def matrix (q : Complement S.completion) (z : E4) : AdjointModel→L[ℝ]AdjointModel :=
  originalAdjointFrameMatrix S.bundle (actualAmbientSection S.bundle)
    (actualAmbientSection_smooth S.bundle) S.adjoint q
    (actualOriginalPoint S.bundle (originalRegularPoint S q z))

theorem matrix_smooth (q : Complement S.completion) :
    ContDiffOn ℝ ∞ (matrix S q) (originalRegularDomain S q) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro z hz
  have hm := originalAdjointFrameMatrix_smooth S.bundle (actualAmbientSection S.bundle)
    (actualAmbientSection_smooth S.bundle) S.adjoint q
    (actualOriginalPoint S.bundle (originalRegularPoint S q z)) hz.2
  have hp := (actualOriginalPoint_smooth S.bundle).contMDiffAt.comp z
    ((originalRegularPoint_smoothOn S q).contMDiffAt ((originalRegularDomain_open S q).mem_nhds hz))
  exact (hm.comp z hp).contDiffAt.contDiffWithinAt

theorem matrix_read (q : Complement S.completion) (z : E4)
    (hz : z∈originalRegularDomain S q) (v : AdjointModel) :
    matrix S q z v=originalNativeFrame S (.inr q)
      ⟨z,hz,(originalRegularPoint S q z).property⟩
      (actualOriginalFrame S.bundle (originalRegularPoint S q z) v) := by
  change (trivializationAt AdjointModel (Fiber S.bundle) q).continuousLinearMapAt ℝ
    (originalRegularPoint S q z) _ = _
  exact (trivializationAt AdjointModel (Fiber S.bundle) q).continuousLinearMapAt_apply_of_mem ℝ hz.2 _

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOriginalRegularFrame
