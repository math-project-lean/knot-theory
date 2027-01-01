import P053E29RawOriginalJetRecursion
import P026OrdinaryCovariantReadback

/-! The literal original physical tensor in the actual once-chosen global
adjoint frame, expressed in an unchanged preferred ambient chart. -/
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
open NativeFiniteJets P026Ordinary P026Connection
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.P036OriginalJetConnection KnotHolonomy.P036OriginalJetReadback

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)
local instance : FiberBundle ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ ASDAdjoint.AdjointModel
    (ASDAdjoint.Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

def tensor {r : ℕ} (T : ASDAdjoint.CovariantTensor S.bundle r)
    (q : ASDGeometry.Complement S.completion) (z : Model 4) :
    NativeOrdered 4 r ASDAdjoint.AdjointModel :=
  (actualOriginalFrame S.bundle (originalRegularPoint S q z)).symm.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
    ((T (originalRegularPoint S q z)).compContinuousLinearMap
      (fun _ => originalPreferredChartTangentMap S q z))

def sectionRead (T : ASDAdjoint.Section S.bundle)
    (q : ASDGeometry.Complement S.completion) (z : Model 4) : ASDAdjoint.AdjointModel :=
  actualOriginalCoordinates S.bundle T (originalRegularPoint S q z)

def coefficient (q : ASDGeometry.Complement S.completion) (z : Model 4) :
    Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact (originalFrameConnection S.bundle (actualAmbientSection S.bundle)
    (actualAmbientSection_smooth S.bundle) S.adjoint S.reference S.nativeAdjoint
    (actualOriginalPoint S.bundle (originalRegularPoint S q z))).comp
      (originalPreferredChartTangentMap S q z)

theorem section_readback (T : ASDAdjoint.Section S.bundle)
    (q : ASDGeometry.Complement S.completion) (z : Model 4)
    (hz : z ∈ originalRegularDomain S q)
    (hT : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDAdjoint.AdjointModel)) ∞
      (fun p => (⟨p,T p⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle)))
      (originalRegularPoint S q z)) (v : Model 4) :
    (actualOriginalFrame S.bundle (originalRegularPoint S q z)).symm
      (S.nativeAdjoint.val T (originalRegularPoint S q z)
        (originalPreferredChartTangentMap S q z v)) =
      fderiv ℝ (sectionRead S T q) z v +
        coefficient S q z v (sectionRead S T q z) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let f := actualOriginalCoordinates S.bundle T
  let P := originalRegularPoint S q
  have hP := (originalRegularPoint_smoothOn S q).contMDiffAt
    ((originalRegularDomain_open S q).mem_nhds hz)
  have hf := actualOriginalCoordinates_contMDiffAt S.bundle S.adjoint T (P z) hT
  have hdf : HasFDerivAt (sectionRead S T q)
      ((mfderiv (𝓡 4) 𝓘(ℝ,ASDAdjoint.AdjointModel) f (P z)).comp
        (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) P z)) z :=
    ((hf.mdifferentiableAt (by simp)).hasMFDerivAt.comp z
      (hP.mdifferentiableAt (by simp)).hasMFDerivAt).hasFDerivAt
  have hd : fderiv ℝ (sectionRead S T q) z v =
      mvfderiv (𝓡 4) f (P z) (originalPreferredChartTangentMap S q z v) :=
    congrArg (fun R : Model 4 →L[ℝ] ASDAdjoint.AdjointModel => R v) hdf.fderiv
  rw [hd]
  exact actualOriginalCoordinates_covariant S.bundle S.adjoint S.reference S.nativeAdjoint
    T (P z) (originalPreferredChartTangentMap S q z v) hT

theorem contraction_read {r : ℕ} (T : ASDAdjoint.CovariantTensor S.bundle r)
    (q : ASDGeometry.Complement S.completion) (index : Fin r → Fin 4)
    (z : Model 4) (hz : z∈originalRegularDomain S q) :
    sectionRead S (fun p => T p (fun j => nativeFixedChartField q (index j) p)) q z =
      tensor S T q z (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (index j)) := by
  apply congrArg (actualOriginalFrame S.bundle (originalRegularPoint S q z)).symm
  apply congrArg (T (originalRegularPoint S q z))
  funext j
  exact nativeFixedChartField_on_chart q z (by simpa [extChartAt] using hz.1) (index j)

#print axioms section_readback
end KnotHolonomy.P043PhysicalGlobalFrame
end
