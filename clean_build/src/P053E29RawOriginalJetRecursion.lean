import KnotHolonomy.ContractRevision20261020.NativeTensorFrameDerivative
import P053E29RawOriginalJetReadback
import P053E29RawJetCoordinateAlgebra

/-! The first original physical covariant derivative reads as the actual
full-native derivative, including both connection corrections. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 300000
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.P036OriginalJetRecursion
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036OriginalJetConnection
open KnotHolonomy.P036OriginalJetReadback
open KnotHolonomy.P036JetCoordinateAlgebra
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : FiberBundle ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ ASDAdjoint.AdjointModel
    (ASDAdjoint.Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

/-- Coordinate expansion of the actual native first derivative using the
same original physical Levi-Civita symbols. -/
theorem native_step_basis {r : ℕ} (q : ASDGeometry.Complement S.completion)
    (f : Model 4 → NativeOrdered 4 r ASDAdjoint.AdjointModel)
    (x : Model 4) (i : Fin 4) (index : Fin r → Fin 4) :
    orderedCovariantTensor (originalNativeConnection S hS) (Sum.inr q) f x
      (Fin.cons ((EuclideanSpace.basisFun (Fin 4) ℝ) i)
        (fun j => (EuclideanSpace.basisFun (Fin 4) ℝ) (index j))) =
      (fderiv ℝ f x ((EuclideanSpace.basisFun (Fin 4) ℝ) i))
        (fun j => (EuclideanSpace.basisFun (Fin 4) ℝ) (index j)) +
      (originalNativeConnection S hS).coefficient (Sum.inr q) x
        ((EuclideanSpace.basisFun (Fin 4) ℝ) i)
        (f x (fun j => (EuclideanSpace.basisFun (Fin 4) ℝ) (index j))) -
      ∑ slot : Fin r, ∑ out : Fin 4,
        CovariantSobolev.christoffel S.metricData.metric q x out i (index slot) •
          f x (fun j => (EuclideanSpace.basisFun (Fin 4) ℝ) (Function.update index slot out j)) := by
  letI : T2Space (Completion.Ambient d) := S.completion.ambientT2
  rw [orderedCovariantTensor_apply, tangentSlotDifferential_apply]
  simp only [Fin.cons_zero, Fin.tail_cons]
  congr 1
  apply Finset.sum_congr rfl
  intro slot hslot
  rw [regular_christoffel_basis]
  erw [multilinear_update_sum_smul]
  apply Finset.sum_congr rfl
  intro out hout
  rw [frame_update]

/-- The actual physical first jet reads as the native first jet on every
original regular chart, once the zeroth family has been identified there. -/
theorem physical_step_basis {r : ℕ}
    (T : ASDAdjoint.CovariantTensor S.bundle r)
    (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
    (q : ASDGeometry.Complement S.completion)
    (f : Model 4 → NativeOrdered 4 r ASDAdjoint.AdjointModel)
    (hf : ContDiffOn ℝ ∞ f (originalRegularDomain S q))
    (hread : ∀ y (hy : y ∈ originalRegularDomain S q) (v : Fin r → Model 4),
      nativeRead S T (Sum.inr q) ⟨y,hy,(originalRegularPoint S q y).property⟩ v = f y v)
    (x : Model 4) (hx : x ∈ originalRegularDomain S q)
    (i : Fin 4) (index : Fin r → Fin 4) :
    nativeRead S (nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric
      S.nativeAdjoint.val T hT) (Sum.inr q) ⟨x,hx,(originalRegularPoint S q x).property⟩
      (Fin.cons ((EuclideanSpace.basisFun (Fin 4) ℝ) i)
        (fun j => (EuclideanSpace.basisFun (Fin 4) ℝ) (index j))) =
      orderedCovariantTensor (originalNativeConnection S hS) (Sum.inr q) f x
        (Fin.cons ((EuclideanSpace.basisFun (Fin 4) ℝ) i)
          (fun j => (EuclideanSpace.basisFun (Fin 4) ℝ) (index j))) := by
  let z : OriginalNativeOffAxis S (Sum.inr q) :=
    ⟨x,hx,(originalRegularPoint S q x).property⟩
  let v : Fin r → Model 4 := fun j => (EuclideanSpace.basisFun (Fin 4) ℝ) (index j)
  let σ : ASDAdjoint.Section S.bundle :=
    fun p => T p (fun j => nativeFixedChartField q (index j) p)
  have hx' : x ∈ (extChartAt (𝓡 4) q).target := by simpa [extChartAt] using hx.1
  have hsmooth := regular_contraction_smoothAt S T hT q index x hx
  have hd := regular_local_section_readback S hS q σ x hx hsmooth
    ((EuclideanSpace.basisFun (Fin 4) ℝ) i)
  rw [regular_derivative_readout_frame S q σ x hx] at hd
  have hfun : originalRegularReadout S q σ =ᶠ[𝓝 x] (fun y => f y v) := by
    filter_upwards [(originalRegularDomain_open S q).mem_nhds hx] with y hy
    exact (regular_contraction_readout S T q index y hy).trans (hread y hy v)
  rw [hfun.fderiv_eq] at hd
  have hdf : DifferentiableAt ℝ f x :=
    (hf.contDiffAt ((originalRegularDomain_open S q).mem_nhds hx)).differentiableAt (by simp)
  rw [tensor_apply_fderiv f x hdf v] at hd
  have hval : originalRegularReadout S q σ x = f x v := hfun.eq_of_nhds
  rw [hval] at hd
  have hv := nativeCovariantTensor_fixedChart_vector ASDAdjoint.AdjointModel
    S.metricData.metric S.nativeAdjoint.val T hT q x hx' i index
  have hh := congrArg (originalNativeFrame S (Sum.inr q) z) hv
  simp only [map_sub, map_sum, map_smul] at hh
  change nativeRead S (nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric
      S.nativeAdjoint.val T hT) (Sum.inr q) z
      (Fin.cons ((EuclideanSpace.basisFun (Fin 4) ℝ) i) v) =
    originalNativeFrame S (Sum.inr q) z
      (S.nativeAdjoint.val σ (originalRegularPoint S q x)
        (originalPreferredChartTangentMap S q x ((EuclideanSpace.basisFun (Fin 4) ℝ) i))) -
    ∑ slot : Fin r, ∑ out : Fin 4,
      CovariantSobolev.christoffel S.metricData.metric q x out i (index slot) •
        nativeRead S T (Sum.inr q) z
          (fun j => (EuclideanSpace.basisFun (Fin 4) ℝ) (Function.update index slot out j)) at hh
  rw [← hd] at hh
  have hrep : nativeRead S T (Sum.inr q) z = (fun v => f x v) := funext (hread x hx)
  erw [hrep] at hh
  rw [native_step_basis S hS q f x i index]
  exact hh

/-- Multilinearity upgrades the actual coordinate-basis calculation to
all tangent arguments in the original regular chart. -/
theorem physical_step_regular {r : ℕ}
    (T : ASDAdjoint.CovariantTensor S.bundle r)
    (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
    (q : ASDGeometry.Complement S.completion)
    (f : Model 4 → NativeOrdered 4 r ASDAdjoint.AdjointModel)
    (hf : ContDiffOn ℝ ∞ f (originalRegularDomain S q))
    (hread : ∀ y (hy : y ∈ originalRegularDomain S q) (v : Fin r → Model 4),
      nativeRead S T (Sum.inr q) ⟨y,hy,(originalRegularPoint S q y).property⟩ v = f y v)
    (x : Model 4) (hx : x ∈ originalRegularDomain S q) (v : Fin (r+1) → Model 4) :
    nativeRead S (nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric
      S.nativeAdjoint.val T hT) (Sum.inr q) ⟨x,hx,(originalRegularPoint S q x).property⟩ v =
      orderedCovariantTensor (originalNativeConnection S hS) (Sum.inr q) f x v := by
  let z : OriginalNativeOffAxis S (Sum.inr q) := ⟨x,hx,(originalRegularPoint S q x).property⟩
  let J := nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val T hT
  let lhs : NativeOrdered 4 (r+1) ASDAdjoint.AdjointModel :=
    (originalNativeFrame S (Sum.inr q) z).toContinuousLinearMap.compContinuousMultilinearMap
      ((J (originalNativePoint S (Sum.inr q) z)).compContinuousLinearMap
        (fun _ => originalNativeTangent S (Sum.inr q) z))
  have heq : lhs = orderedCovariantTensor (originalNativeConnection S hS) (Sum.inr q) f x := by
    apply ContinuousMultilinearMap.toMultilinearMap_injective
    apply Module.Basis.ext_multilinear (fun _ => (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis)
    intro index
    have h := physical_step_basis S hS T hT q f hf hread x hx (index 0) (Fin.tail index)
    have hindex : Fin.cons ((EuclideanSpace.basisFun (Fin 4) ℝ) (index 0))
        (fun j => (EuclideanSpace.basisFun (Fin 4) ℝ) (Fin.tail index j)) =
        (fun j => (EuclideanSpace.basisFun (Fin 4) ℝ) (index j)) := by
      funext j
      refine Fin.cases ?_ (fun k => ?_) j <;> rfl
    rw [hindex] at h
    exact h
  exact congrArg (fun t => t v) heq

#print axioms native_step_basis
#print axioms physical_step_basis
#print axioms physical_step_regular
end KnotHolonomy.P036OriginalJetRecursion
