import P053IncomingRegularJetTransport
import P053SignedGlobalJets

/-! The actual original incoming first covariant jet, in all slots,
read through the original ordinary frame and full four-dimensional
connection law. These are the jets used by the physical adjoint. -/
open KnotHolonomy.FullContracts20261013.ASDCharacteristicNumbers
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff InnerProductSpace BigOperators
namespace P053.IncomingFirstJetReadback
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDSectors
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261117.SourceForward0306 NativeFiniteJets
open KnotHolonomy.P002I02 Geometry.GG41 Geometry.GG41Original Geometry.GG41Product
open Geometry.GG26CanonicalFibre
open P037OriginalProduct P037OriginalFlat P037SameWitness P037ActualNative
open P053IncomingRegularTensor P053IncomingDeepEnd
open OriginalRegularTensorPullback IncomingOrdinaryConnectionChange
open _root_.P053.IncomingOriginalMetricChange (regularParameter)

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle) (paired : Paired x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)

open IncomingRegularJetTransport

theorem covariant {q : ℕ} (a : OriginalPhysicalTensor.Core S q)
    (ia : IncomingChartIndex × ℝ) (b : Complement S.completion)
    (z : NativeE 4) (hz : z ∈ localDomain x d n S ia b)
    (v : Fin (q+1) → NativeE 4) :
    P026TensorAllSlots.derivative
      ((originalNativeConnection S hS).christoffel (.inr b))
      ((originalNativeConnection S hS).coefficient (.inr b))
      (a.val (.inr b)) (coordinateChange x d n S ia b z)
      (fun j => fderiv ℝ (coordinateChange x d n S ia b) z (v j)) =
    frame x d n hn S hS hAb anchor paired hR ia b z
      (P026TensorAllSlots.derivative
        (P026LC.nativeLC incomingCylinderNativeAtlas
          (P037CylinderMetric.incomingCylinder x d n hn S hS) ia) (fun _ => 0)
        (P053IncomingProductTensor.linear x d n hn S hS hAb anchor paired hR q ia a) z v) := by
  letI := S.completion.ambientT2
  let U := localDomain x d n S ia b
  let F := coordinateChange x d n S ia b
  let T := frame x d n hn S hS hAb anchor paired hR ia b
  let g := P037CylinderMetric.incomingCylinder x d n hn S hS
  let Γ := P026LC.nativeLC incomingCylinderNativeAtlas g ia
  let CA : NativeE 4 → NativeE 4 →L[ℝ]
      (InitialFibre x d S hS hAb anchor) →L[ℝ] (InitialFibre x d S hS hAb anchor) := fun _ => 0
  let C := originalNativeConnection S hS
  let A := originalNativeAtlas S
  let P := P053IncomingProductTensor.linear x d n hn S hS hAb anchor paired hR q ia
  have hU : IsOpen U := localDomain_open x d n S ia b
  have hsource : U ⊆ incomingCylinderNativeAtlas.domain ia := fun _ hy => hy.1.1
  have hdeep : U ⊆ P053IncomingRegularTensor.deepDomain ia := by
    intro y hy
    have hy' : y ∈ P053IncomingRegularTensor.deepDomain ia ∩
        P053IncomingRegularTensor.regularLocus ia := by
      rw [← P053IncomingRegularTensor.domain_eq]
      exact hy.1
    exact hy'.1
  have hmap : MapsTo F U (A.domain (.inr b)) :=
    fun y hy => coordinateChange_mem x d n S ia b y hy
  have hconn : ∀ y ∈ U, ∀ v u,
      T y (CA y v u) = fderiv ℝ T y v u +
        C.coefficient (.inr b) (F y) (fderiv ℝ F y v) (T y u) := by
    intro y hy v u
    rw [show CA y v u = 0 from rfl,map_zero]
    exact (frame_connection x d n hn S hS hAb anchor paired hR ia b y hy v u).symm
  exact CrossAtlasTensorNaturality.covariant Γ CA (C.christoffel (.inr b))
    (C.coefficient (.inr b)) U (A.domain (.inr b)) hU (A.domain_open (.inr b))
    F (coordinateChange_smooth x d n S ia b) hmap T
    (frame_smooth x d n hn S hS hAb anchor paired hR ia b)
    hconn (fun y hy v w => IncomingOrdinaryConnectionChange.christoffel
      x d n hn S hS ia b y hy v w)
    (P a) (a.val (.inr b))
    ((P053IncomingProductTensor.linear_smooth x d n hn S hS hAb anchor paired hR a ia).mono hdeep)
    (NativeCompactCore.core_smooth a (.inr b))
    (fun y hy v => tensor_readback x d n hn S hS hAb anchor paired hR a ia b y hy v)
    z hz v

 theorem native_covariant {q : ℕ} (a : OriginalPhysicalTensor.Core S q)
    (ia : IncomingChartIndex × ℝ) (b : Complement S.completion)
    (z : NativeE 4) (hz : z ∈ localDomain x d n S ia b)
    (v : Fin (q+1) → NativeE 4) :
    orderedCovariantTensor (originalNativeConnection S hS) (.inr b) (a.val (.inr b))
      (coordinateChange x d n S ia b z)
      (fun j => fderiv ℝ (coordinateChange x d n S ia b) z (v j)) =
    frame x d n hn S hS hAb anchor paired hR ia b z
      (orderedCovariantTensor
        (SignedGlobalJets.connection incomingCylinderNativeAtlas
          (P037CylinderMetric.incomingCylinder x d n hn S hS)
          (InitialFibre x d S hS hAb anchor)) ia
        (P053IncomingProductTensor.linear x d n hn S hS hAb anchor paired hR q ia a) z v) := by
  letI := S.completion.ambientT2
  have h := covariant x d n hn S hS hAb anchor paired hR a ia b z hz v
  have hl := congrArg (fun f => f (coordinateChange x d n S ia b z)
      (fun j => fderiv ℝ (coordinateChange x d n S ia b) z (v j)))
    (CrossAtlasTensorNaturality.native_derivative (originalNativeAtlas S)
      (originalNativeConnection S hS) (.inr b) (a.val (.inr b)))
  have hr := congrArg (fun f => frame x d n hn S hS hAb anchor paired hR ia b z (f z v))
    (CrossAtlasTensorNaturality.native_derivative incomingCylinderNativeAtlas
      (SignedGlobalJets.connection incomingCylinderNativeAtlas
        (P037CylinderMetric.incomingCylinder x d n hn S hS)
        (InitialFibre x d S hS hAb anchor)) ia
      (P053IncomingProductTensor.linear x d n hn S hS hAb anchor paired hR q ia a))
  exact hl.trans (h.trans hr.symm)

#print axioms covariant
#print axioms native_covariant
end P053.IncomingFirstJetReadback
