import P053OutgoingRegularJetFrame
import P053SignedGlobalJets
import P053E28ProductFrames

/-! The actual original outgoing first covariant jet, in all slots,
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
namespace P053.OutgoingFirstJetReadback
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDSectors
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261117.SourceForward0306 NativeFiniteJets
open KnotHolonomy.P002I02 Geometry.GG41 Geometry.GG41Original Geometry.GG41Product
open Geometry.GG26CanonicalFibre
open P037OriginalProduct P037OriginalFlat P037SameWitness P037ActualNative
open SourceActualCapNormalCharts SourceActualCapBoundaryNormalTrivialization SourceCapBoundaryRootData
open SourceActualCapNativeChartReadout SourceCapFilledChartedSpace SourceCapNativeTubeDiffeomorph
open ASDNormalConventions
open P053OutgoingRegularTensor P053OutgoingDeepEnd
open OriginalRegularTensorPullback OutgoingOrdinaryConnectionChange
open _root_.P053.OutgoingOriginalMetricChange (regularParameter)

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle) (paired : Paired x d n S hn anchor)
  (R : CapMetricRootData x d n) (cap : CapSurface x)
  (a₀ : CapSmoothFullDomain x d cap) (y₀ : fixedSheetBoundaryDomain x d n hn R cap a₀)
  (pos : PositiveNormalConvention S)
attribute [local instance] outgoingDeepBoundaryCharts outgoingDeepBoundarySmooth

open OutgoingRegularJetTransport

theorem covariant {q : ℕ} (a : OriginalPhysicalTensor.Core S q)
    (ia : OutgoingChartIndex x d n hn × ℝ) (b : Complement S.completion)
    (z : NativeE 4) (hz : z ∈ localDomain x d n hn S R cap a₀ y₀ ia b)
    (v : Fin (q+1) → NativeE 4) :
    P026TensorAllSlots.derivative
      ((originalNativeConnection S hS).christoffel (.inr b))
      ((originalNativeConnection S hS).coefficient (.inr b))
      (a.val (.inr b)) (coordinateChange x d n hn S R cap a₀ y₀ ia b z)
      (fun j => fderiv ℝ (coordinateChange x d n hn S R cap a₀ y₀ ia b) z (v j)) =
    frame x d n hn S hS hAb anchor paired R cap a₀ y₀ ia b z
      (P026TensorAllSlots.derivative
        (P026LC.nativeLC (outgoingCylinderNativeAtlas x d n hn)
          (P037CylinderMetric.outgoingCylinder x d n hn S anchor paired.B) ia) (fun _ => 0)
        (P053OutgoingProductTensor.linear x d n hn R cap a₀ y₀ S hS hAb anchor paired pos q ia a) z v) := by
  letI := S.completion.ambientT2
  let U := localDomain x d n hn S R cap a₀ y₀ ia b
  let F := coordinateChange x d n hn S R cap a₀ y₀ ia b
  let T := frame x d n hn S hS hAb anchor paired R cap a₀ y₀ ia b
  let g := P037CylinderMetric.outgoingCylinder x d n hn S anchor paired.B
  let Γ := P026LC.nativeLC (outgoingCylinderNativeAtlas x d n hn) g ia
  let CA : NativeE 4 → NativeE 4 →L[ℝ]
      (InitialFibre x d S hS hAb anchor) →L[ℝ] (InitialFibre x d S hS hAb anchor) := fun _ => 0
  let C := originalNativeConnection S hS
  let A := originalNativeAtlas S
  let P := P053OutgoingProductTensor.linear x d n hn R cap a₀ y₀ S hS hAb anchor paired pos q ia
  have hU : IsOpen U := localDomain_open x d n hn S R cap a₀ y₀ ia b
  have hsource : U ⊆ (outgoingCylinderNativeAtlas x d n hn).domain ia := fun _ hy => hy.1.1
  have hdeep : U ⊆ P053OutgoingProductTensor.deepDomain x d n hn ia := by
    intro y hy
    have hy' : y ∈ P053OutgoingProductTensor.deepDomain x d n hn ia ∩
        P053OutgoingProductTensor.regularLocus x d n hn ia := by
      rw [← P053OutgoingProductTensor.regularDomain_eq x d n hn R cap a₀ y₀]
      exact hy.1
    exact hy'.1
  have hmap : MapsTo F U (A.domain (.inr b)) :=
    fun y hy => coordinateChange_mem x d n hn S R cap a₀ y₀ ia b y hy
  have hconn : ∀ y ∈ U, ∀ v u,
      T y (CA y v u) = fderiv ℝ T y v u +
        C.coefficient (.inr b) (F y) (fderiv ℝ F y v) (T y u) := by
    intro y hy v u
    rw [show CA y v u = 0 from rfl,map_zero]
    exact (frame_connection x d n hn S hS hAb anchor paired R cap a₀ y₀ pos ia b y hy v u).symm
  exact CrossAtlasTensorNaturality.covariant Γ CA (C.christoffel (.inr b))
    (C.coefficient (.inr b)) U (A.domain (.inr b)) hU (A.domain_open (.inr b))
    F (coordinateChange_smooth x d n hn S R cap a₀ y₀ ia b) hmap T
    (frame_smooth x d n hn S hS hAb anchor paired R cap a₀ y₀ pos ia b)
    hconn (fun y hy v w => OutgoingOrdinaryConnectionChange.christoffel
      x d n hn S hS anchor paired.B R cap a₀ y₀ ia b y hy v w)
    (P a) (a.val (.inr b))
    ((P053OutgoingProductTensor.linear_smooth x d n hn R cap a₀ y₀ S hS hAb anchor paired pos a ia).mono hdeep)
    (NativeCompactCore.core_smooth a (.inr b))
    (fun y hy v => tensor_readback x d n hn S hS hAb anchor paired R cap a₀ y₀ pos a ia b y hy v)
    z hz v

 theorem native_covariant {q : ℕ} (a : OriginalPhysicalTensor.Core S q)
    (ia : OutgoingChartIndex x d n hn × ℝ) (b : Complement S.completion)
    (z : NativeE 4) (hz : z ∈ localDomain x d n hn S R cap a₀ y₀ ia b)
    (v : Fin (q+1) → NativeE 4) :
    orderedCovariantTensor (originalNativeConnection S hS) (.inr b) (a.val (.inr b))
      (coordinateChange x d n hn S R cap a₀ y₀ ia b z)
      (fun j => fderiv ℝ (coordinateChange x d n hn S R cap a₀ y₀ ia b) z (v j)) =
    frame x d n hn S hS hAb anchor paired R cap a₀ y₀ ia b z
      (orderedCovariantTensor
        (SignedGlobalJets.connection (outgoingCylinderNativeAtlas x d n hn)
          (P037CylinderMetric.outgoingCylinder x d n hn S anchor paired.B)
          (InitialFibre x d S hS hAb anchor)) ia
        (P053OutgoingProductTensor.linear x d n hn R cap a₀ y₀ S hS hAb anchor paired pos q ia a) z v) := by
  letI := S.completion.ambientT2
  have h := covariant x d n hn S hS hAb anchor paired R cap a₀ y₀ pos a ia b z hz v
  have hl := congrArg (fun f => f (coordinateChange x d n hn S R cap a₀ y₀ ia b z)
      (fun j => fderiv ℝ (coordinateChange x d n hn S R cap a₀ y₀ ia b) z (v j)))
    (CrossAtlasTensorNaturality.native_derivative (originalNativeAtlas S)
      (originalNativeConnection S hS) (.inr b) (a.val (.inr b)))
  have hr := congrArg (fun f => frame x d n hn S hS hAb anchor paired R cap a₀ y₀ ia b z (f z v))
    (CrossAtlasTensorNaturality.native_derivative (outgoingCylinderNativeAtlas x d n hn)
      (SignedGlobalJets.connection (outgoingCylinderNativeAtlas x d n hn)
        (P037CylinderMetric.outgoingCylinder x d n hn S anchor paired.B)
        (InitialFibre x d S hS hAb anchor)) ia
      (P053OutgoingProductTensor.linear x d n hn R cap a₀ y₀ S hS hAb anchor paired pos q ia a))
  exact hl.trans (h.trans hr.symm)

#print axioms covariant
#print axioms native_covariant
end P053.OutgoingFirstJetReadback
