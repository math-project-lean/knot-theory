import P043PhysicalGlobalFrameBase
import P036OriginalMetricJetBudget

/-! Actual global-frame tensor smoothness in every fixed original ambient
chart, reconstructed from its finite coordinate-basis contractions. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.P043PhysicalGlobalFrame
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets P026Ordinary
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.P036OriginalJetReadback KnotHolonomy.P036OriginalMetricJetBudget

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)
local instance : FiberBundle ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ ASDAdjoint.AdjointModel
    (ASDAdjoint.Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

theorem basis_component_smoothAt {r : ℕ}
    (T : ASDAdjoint.CovariantTensor S.bundle r)
    (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
    (q : ASDGeometry.Complement S.completion) (z : Model 4)
    (hz : z∈originalRegularDomain S q) (index : Fin r → Fin 4) :
    ContDiffAt ℝ ∞ (fun y => tensor S T q y
      (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (index j))) z := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let sigma : ASDAdjoint.Section S.bundle :=
    fun p => T p (fun j => nativeFixedChartField q (index j) p)
  have hsmooth := regular_contraction_smoothAt S T hT q index z hz
  have hc := actualOriginalCoordinates_contMDiffAt S.bundle S.adjoint sigma
    (originalRegularPoint S q z) hsmooth
  have hP := (originalRegularPoint_smoothOn S q).contMDiffAt
    ((originalRegularDomain_open S q).mem_nhds hz)
  have hh : ContDiffAt ℝ ∞ (sectionRead S sigma q) z := (hc.comp z hP).contDiffAt
  apply hh.congr_of_eventuallyEq
  filter_upwards [(originalRegularDomain_open S q).mem_nhds hz] with y hy
  exact (contraction_read S T q index y hy).symm

theorem tensor_smoothOn {r : ℕ}
    (T : ASDAdjoint.CovariantTensor S.bundle r)
    (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
    (q : ASDGeometry.Complement S.completion) :
    ContDiffOn ℝ ∞ (tensor S T q) (originalRegularDomain S q) := by
  intro z hz
  have h := (nativeReconstructor r).contDiff.contDiffAt.comp z
    (contDiffAt_pi.mpr (fun index : Fin r → Fin 4 =>
      basis_component_smoothAt S T hT q z hz index))
  have he : (fun y => nativeReconstructor r
      (fun index => tensor S T q y
        (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (index j)))) = tensor S T q := by
    funext y
    exact nativeReconstructor_reconstruct r _
  change ContDiffAt ℝ ∞ (fun y => nativeReconstructor r
    (fun index => tensor S T q y
      (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (index j)))) z at h
  rw [he] at h
  exact h.contDiffWithinAt

#print axioms tensor_smoothOn
end KnotHolonomy.P043PhysicalGlobalFrame
end
