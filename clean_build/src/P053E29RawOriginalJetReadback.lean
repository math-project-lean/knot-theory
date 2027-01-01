import P053E29RawOriginalJetConnection
import P053E29RawOriginalNativeReadTransport

/-! Coordinate readback for the original physical covariant jets. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 300000
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.P036OriginalJetReadback
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036OriginalJetConnection
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : FiberBundle ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) :=
  S.adjoint.fiberBundle
local instance : VectorBundle ℝ ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) :=
  S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ ASDAdjoint.AdjointModel
    (ASDAdjoint.Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

/-- The original regular readback law is valid for a locally smooth
section, as needed for fixed chart contractions of a physical tensor. -/
theorem regular_local_section_readback
    (q : ASDGeometry.Complement S.completion) (T : ASDAdjoint.Section S.bundle)
    (x : Model 4) (hx : x ∈ originalRegularDomain S q)
    (hT : ContMDiffAt (𝓡 4) ((𝓡 4).prod (modelWithCornersSelf ℝ ASDAdjoint.AdjointModel))
      ∞ (fun y => TotalSpace.mk' ASDAdjoint.AdjointModel y (T y))
      (originalRegularPoint S q x)) (v : Model 4) :
    fderiv ℝ (originalRegularReadout S q T) x v +
      (originalNativeConnection S hS).coefficient (Sum.inr q) x v
        (originalRegularReadout S q T x) =
      originalRegularNativeDerivativeReadout S q T x v := by
  exact regularChartCoefficient_readback (𝓡 4) S.nativeAdjoint.val
    (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) q)
    (originalRegularPoint S q) hx.2
    (hT.mdifferentiableAt (by simp))
    (((originalRegularPoint_smoothOn S q).contMDiffAt
      ((originalRegularDomain_open S q).mem_nhds hx)).mdifferentiableAt (by simp)) v

/-- The original regular derivative readout uses the literal native frame. -/
theorem regular_derivative_readout_frame
    (q : ASDGeometry.Complement S.completion) (T : ASDAdjoint.Section S.bundle)
    (x : Model 4) (hx : x ∈ originalRegularDomain S q) (v : Model 4) :
    originalRegularNativeDerivativeReadout S q T x v =
      originalNativeFrame S (Sum.inr q)
        ⟨x,hx,(originalRegularPoint S q x).property⟩
        (S.nativeAdjoint.val T (originalRegularPoint S q x)
          (originalPreferredChartTangentMap S q x v)) := by
  change (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) q).continuousLinearMapAt ℝ
    (originalRegularPoint S q x) _ = _
  exact Trivialization.continuousLinearMapAt_apply_of_mem ℝ
    (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) q)
    (b := originalRegularPoint S q x) (show originalRegularPoint S q x ∈
      (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) q).baseSet from hx.2) _

/-- A fixed chart contraction reads precisely the original tensor family. -/
theorem regular_contraction_readout {r : ℕ}
    (T : ASDAdjoint.CovariantTensor S.bundle r)
    (q : ASDGeometry.Complement S.completion) (index : Fin r → Fin 4)
    (x : Model 4) (hx : x ∈ originalRegularDomain S q) :
    originalRegularReadout S q
      (fun p => T p (fun j => nativeFixedChartField q (index j) p)) x =
      nativeRead S T (Sum.inr q) ⟨x,hx,(originalRegularPoint S q x).property⟩
        (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (index j)) := by
  let z : OriginalNativeOffAxis S (Sum.inr q) :=
    ⟨x,hx,(originalRegularPoint S q x).property⟩
  have h := originalUnifiedReadout_eq_frame S (Sum.inr q)
    (fun p => T p (fun j => nativeFixedChartField q (index j) p)) z
  change originalRegularReadout S q
    (fun p => T p (fun j => nativeFixedChartField q (index j) p)) x = _ at h
  rw [h]
  apply congrArg (originalNativeFrame S (Sum.inr q) z)
  apply congrArg (T (originalRegularPoint S q x))
  funext j
  exact nativeFixedChartField_on_chart q x (by simpa [extChartAt] using hx.1) (index j)

/-- The required local section smoothness follows from the actual old
SmoothTensor predicate and the actual fixed preferred chart frame. -/
theorem regular_contraction_smoothAt {r : ℕ}
    (T : ASDAdjoint.CovariantTensor S.bundle r)
    (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
    (q : ASDGeometry.Complement S.completion) (index : Fin r → Fin 4)
    (x : Model 4) (hx : x ∈ originalRegularDomain S q) :
    ContMDiffAt (𝓡 4) ((𝓡 4).prod (modelWithCornersSelf ℝ ASDAdjoint.AdjointModel))
      ∞ (fun p => TotalSpace.mk' ASDAdjoint.AdjointModel p
        (T p (fun j => nativeFixedChartField q (index j) p)))
      (originalRegularPoint S q x) := by
  apply nativeSmoothTensor_fixedChart_contraction_contMDiffAt ASDAdjoint.AdjointModel
    T hT q (originalRegularPoint S q x) _ index
  change originalRegularPoint S q x ∈ (chartAt (Model 4) q).source
  exact (chartAt (Model 4) q).map_target hx.1

#print axioms regular_local_section_readback
#print axioms regular_derivative_readout_frame
#print axioms regular_contraction_readout
#print axioms regular_contraction_smoothAt
end KnotHolonomy.P036OriginalJetReadback
