import P043PhysicalGlobalFrameBase
import P043NativeTensorDerivative

/-! All-rank original physical covariant differentiation in the actual
global adjoint frame, locally in a genuine fixed ambient chart. -/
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
open NativeFiniteJets P026Ordinary P026Connection P026TensorAllSlots
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.P036OriginalJetConnection KnotHolonomy.P036OriginalJetReadback
open KnotHolonomy.P036JetCoordinateAlgebra

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : FiberBundle ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ ASDAdjoint.AdjointModel
    (ASDAdjoint.Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

theorem derivative_basis {r : ℕ} (q : ASDGeometry.Complement S.completion)
    (f : Model 4 → NativeOrdered 4 r ASDAdjoint.AdjointModel)
    (z : Model 4) (i : Fin 4) (index : Fin r → Fin 4) :
    derivative ((originalNativeConnection S hS).christoffel (Sum.inr q))
      (coefficient S q) f z
      (Fin.cons (EuclideanSpace.basisFun (Fin 4) ℝ i)
        (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (index j))) =
      fderiv ℝ f z (EuclideanSpace.basisFun (Fin 4) ℝ i)
        (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (index j)) +
      coefficient S q z (EuclideanSpace.basisFun (Fin 4) ℝ i)
        (f z (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (index j))) -
      ∑ slot : Fin r, ∑ out : Fin 4,
        CovariantSobolev.christoffel S.metricData.metric q z out i (index slot) •
          f z (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (Function.update index slot out j)) := by
  letI := S.completion.ambientT2
  rw [derivative_apply]
  simp only [Fin.cons_zero, Fin.tail_cons, Fin.cons_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro slot hslot
  rw [regular_christoffel_basis S hS]
  erw [multilinear_update_sum_smul]
  apply Finset.sum_congr rfl
  intro out hout
  rw [frame_update]

theorem physical_step_basis {r : ℕ}
    (T : ASDAdjoint.CovariantTensor S.bundle r)
    (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
    (q : ASDGeometry.Complement S.completion) (U : Set (Model 4))
    (hU : IsOpen U) (hUq : U ⊆ originalRegularDomain S q)
    (f : Model 4 → NativeOrdered 4 r ASDAdjoint.AdjointModel)
    (hf : ContDiffOn ℝ ∞ f U)
    (hread : ∀ y∈U, tensor S T q y = f y)
    (z : Model 4) (hz : z∈U) (i : Fin 4) (index : Fin r → Fin 4) :
    tensor S (nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric
      S.nativeAdjoint.val T hT) q z
      (Fin.cons (EuclideanSpace.basisFun (Fin 4) ℝ i)
        (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (index j))) =
      derivative ((originalNativeConnection S hS).christoffel (Sum.inr q))
        (coefficient S q) f z
        (Fin.cons (EuclideanSpace.basisFun (Fin 4) ℝ i)
          (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (index j))) := by
  let v : Fin r → Model 4 := fun j => EuclideanSpace.basisFun (Fin 4) ℝ (index j)
  let sigma : ASDAdjoint.Section S.bundle :=
    fun p => T p (fun j => nativeFixedChartField q (index j) p)
  have hzq := hUq hz
  have hzt : z ∈ (extChartAt (𝓡 4) q).target := by simpa [extChartAt] using hzq.1
  have hsmooth := regular_contraction_smoothAt S T hT q index z hzq
  have hd := section_readback S sigma q z hzq hsmooth (EuclideanSpace.basisFun (Fin 4) ℝ i)
  have hfun : sectionRead S sigma q =ᶠ[𝓝 z] (fun y => f y v) := by
    filter_upwards [hU.mem_nhds hz] with y hy
    exact (contraction_read S T q index y (hUq hy)).trans
      (congrArg (fun t => t v) (hread y hy))
  rw [hfun.fderiv_eq] at hd
  have hdf := (hf.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  rw [tensor_apply_fderiv f z hdf v, hfun.self_of_nhds] at hd
  have hv := nativeCovariantTensor_fixedChart_vector ASDAdjoint.AdjointModel
    S.metricData.metric S.nativeAdjoint.val T hT q z hzt i index
  have hh := congrArg (actualOriginalFrame S.bundle (originalRegularPoint S q z)).symm hv
  simp only [map_sub,map_sum,map_smul] at hh
  change tensor S (nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric
      S.nativeAdjoint.val T hT) q z
      (Fin.cons (EuclideanSpace.basisFun (Fin 4) ℝ i) v) =
    (actualOriginalFrame S.bundle (originalRegularPoint S q z)).symm
      (S.nativeAdjoint.val sigma (originalRegularPoint S q z)
        (originalPreferredChartTangentMap S q z (EuclideanSpace.basisFun (Fin 4) ℝ i))) -
    ∑ slot : Fin r, ∑ out : Fin 4,
      CovariantSobolev.christoffel S.metricData.metric q z out i (index slot) •
        tensor S T q z
          (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (Function.update index slot out j)) at hh
  rw [hd,hread z hz] at hh
  rw [derivative_basis S hS q f z i index]
  exact hh

theorem physical_step {r : ℕ}
    (T : ASDAdjoint.CovariantTensor S.bundle r)
    (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
    (q : ASDGeometry.Complement S.completion) (U : Set (Model 4))
    (hU : IsOpen U) (hUq : U ⊆ originalRegularDomain S q)
    (f : Model 4 → NativeOrdered 4 r ASDAdjoint.AdjointModel)
    (hf : ContDiffOn ℝ ∞ f U)
    (hread : ∀ y∈U, tensor S T q y = f y)
    (z : Model 4) (hz : z∈U) :
    tensor S (nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric
      S.nativeAdjoint.val T hT) q z =
      derivative ((originalNativeConnection S hS).christoffel (Sum.inr q))
        (coefficient S q) f z := by
  apply ContinuousMultilinearMap.toMultilinearMap_injective
  apply Module.Basis.ext_multilinear (fun _ => (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis)
  intro index
  have h := physical_step_basis S hS T hT q U hU hUq f hf hread z hz (index 0) (Fin.tail index)
  have he : Fin.cons (EuclideanSpace.basisFun (Fin 4) ℝ (index 0))
      (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (Fin.tail index j)) =
      (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (index j)) := by
    funext j
    refine Fin.cases ?_ (fun k => ?_) j <;> rfl
  rw [he] at h
  exact h

#print axioms physical_step
end KnotHolonomy.P043PhysicalGlobalFrame
end
