import P053OutgoingOrdinaryConnectionChange
import P053OriginalRegularFrameConnection
import P053OutgoingProductTensor
import P053CrossAtlasTensorNaturality

/-! The original outgoing physical tensor and all its covariant jets in
an actual ordinary native chart. The colour frame is the original deep
end frame, and its connection equation is derived from that producer. -/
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
namespace P053.OutgoingRegularJetTransport
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDSectors ASDNormalConventions ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261117.SourceForward0306 NativeFiniteJets
open KnotHolonomy.P002I02 Geometry.GG41 Geometry.GG41Original Geometry.GG41Product
open Geometry.GG26CanonicalFibre
open P037OriginalProduct P037OriginalFlat P037SameWitness P037ActualNative
open P053OutgoingRegularTensor P053OutgoingDeepEnd
open OriginalRegularTensorPullback OutgoingOrdinaryConnectionChange
open _root_.P053.OutgoingOriginalMetricChange (regularParameter)
open SourceActualCapNormalCharts SourceActualCapBoundaryNormalTrivialization SourceCapBoundaryRootData
open SourceActualCapNativeChartReadout SourceCapFilledChartedSpace SourceCapNativeTubeDiffeomorph

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle) (paired : Paired x d n S hn anchor)
  (R : CapMetricRootData x d n) (cap : CapSurface x)
  (a₀ : CapSmoothFullDomain x d cap) (y₀ : fixedSheetBoundaryDomain x d n hn R cap a₀)
  (pos : PositiveNormalConvention S)
attribute [local instance] outgoingDeepBoundaryCharts outgoingDeepBoundarySmooth

def frameIso (ia : OutgoingChartIndex x d n hn × ℝ) (b : Complement S.completion) (z : NativeE 4) :
    InitialFibre x d S hS hAb anchor ≃ₗᵢ[ℝ] AdjointModel :=
  ((initialFrame S hS hAb anchor).symm.trans
    (globalFrame x d n S hn anchor paired hS hAb (regularParameter x d n hn R cap a₀ y₀ ia z))).trans
      (fromGlobal S b (coordinateChange x d n hn S R cap a₀ y₀ ia b z))

def frame (ia : OutgoingChartIndex x d n hn × ℝ) (b : Complement S.completion) (z : NativeE 4) :
    InitialFibre x d S hS hAb anchor →L[ℝ] AdjointModel :=
  (frameIso x d n hn S hS hAb anchor paired R cap a₀ y₀ ia b z).toContinuousLinearEquiv.toContinuousLinearMap

theorem frame_inner (ia : OutgoingChartIndex x d n hn × ℝ) (b : Complement S.completion)
    (z : NativeE 4) (v w : InitialFibre x d S hS hAb anchor) :
    inner ℝ (frame x d n hn S hS hAb anchor paired R cap a₀ y₀ ia b z v)
      (frame x d n hn S hS hAb anchor paired R cap a₀ y₀ ia b z w) = inner ℝ v w :=
  (frameIso x d n hn S hS hAb anchor paired R cap a₀ y₀ ia b z).inner_map_map v w

include pos in
theorem frame_smooth (ia : OutgoingChartIndex x d n hn × ℝ) (b : Complement S.completion) :
    ContDiffOn ℝ ∞ (frame x d n hn S hS hAb anchor paired R cap a₀ y₀ ia b)
      (localDomain x d n hn S R cap a₀ y₀ ia b) := by
  intro z hz
  let U := fun y => (globalFrame x d n S hn anchor paired hS hAb
    (regularParameter x d n hn R cap a₀ y₀ ia y)).toContinuousLinearEquiv.toContinuousLinearMap
  have hU : ContDiffAt ℝ ∞ U z :=
    globalFrame_product_smoothAt x d n S hn anchor paired hS hAb pos
      (regularParameter x d n hn R cap a₀ y₀ ia) z (parameter_smoothAt x d n hn R cap a₀ y₀ ia z hz.1)
  have h := OriginalRegularFrameConnection.smoothAt S b (sourcePoint x d n hn R cap a₀ y₀ S ia) U z
    ((sourcePoint_smooth x d n hn R cap a₀ y₀ S ia).contMDiffAt ((domain_open x d n hn R cap a₀ y₀ ia).mem_nhds hz.1))
    hz.2.1 hz.2.2 hU
  exact (h.clm_comp (contDiffAt_const
    (c := (initialFrame S hS hAb anchor).symm.toContinuousLinearEquiv.toContinuousLinearMap))).contDiffWithinAt

include pos in
theorem frame_parallel (ia : OutgoingChartIndex x d n hn × ℝ) (b : Complement S.completion)
    (z : NativeE 4) (hz : z ∈ localDomain x d n hn S R cap a₀ y₀ ia b)
    (v : NativeE 4) (a : InitialFibre x d S hS hAb anchor) :
    fderiv ℝ (fun y => frame x d n hn S hS hAb anchor paired R cap a₀ y₀ ia b y a) z v +
      (originalNativeConnection S hS).coefficient (.inr b) (coordinateChange x d n hn S R cap a₀ y₀ ia b z)
        (fderiv ℝ (coordinateChange x d n hn S R cap a₀ y₀ ia b) z v)
        (frame x d n hn S hS hAb anchor paired R cap a₀ y₀ ia b z a) = 0 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let U := fun y => (globalFrame x d n S hn anchor paired hS hAb
    (regularParameter x d n hn R cap a₀ y₀ ia y)).toContinuousLinearEquiv.toContinuousLinearMap
  have hU : ContDiffAt ℝ ∞ U z :=
    globalFrame_product_smoothAt x d n S hn anchor paired hS hAb pos
      (regularParameter x d n hn R cap a₀ y₀ ia) z (parameter_smoothAt x d n hn R cap a₀ y₀ ia z hz.1)
  exact OriginalRegularFrameConnection.parallel S hS b (sourcePoint x d n hn R cap a₀ y₀ S ia) U z
    ((sourcePoint_smooth x d n hn R cap a₀ y₀ S ia).contMDiffAt ((domain_open x d n hn R cap a₀ y₀ ia).mem_nhds hz.1))
    hz.2.1 hz.2.2 hU
    (fun w c => globalFrame_product_parallel x d n S hn anchor paired hS hAb pos
      (regularParameter x d n hn R cap a₀ y₀ ia) z (parameter_smoothAt x d n hn R cap a₀ y₀ ia z hz.1)
      (parameter_time x d n hn R cap a₀ y₀ ia z hz.1) c w)
    v ((initialFrame S hS hAb anchor).symm a)

include pos in
theorem frame_connection (ia : OutgoingChartIndex x d n hn × ℝ) (b : Complement S.completion)
    (z : NativeE 4) (hz : z ∈ localDomain x d n hn S R cap a₀ y₀ ia b)
    (v : NativeE 4) (a : InitialFibre x d S hS hAb anchor) :
    fderiv ℝ (frame x d n hn S hS hAb anchor paired R cap a₀ y₀ ia b) z v a +
      (originalNativeConnection S hS).coefficient (.inr b) (coordinateChange x d n hn S R cap a₀ y₀ ia b z)
        (fderiv ℝ (coordinateChange x d n hn S R cap a₀ y₀ ia b) z v)
        (frame x d n hn S hS hAb anchor paired R cap a₀ y₀ ia b z a) = 0 := by
  have h := frame_parallel x d n hn S hS hAb anchor paired R cap a₀ y₀ pos ia b z hz v a
  have hd := ((frame_smooth x d n hn S hS hAb anchor paired R cap a₀ y₀ pos ia b).contDiffAt
    ((localDomain_open x d n hn S R cap a₀ y₀ ia b).mem_nhds hz)).differentiableAt (by simp)
  rw [OriginalRegularFrameConnection.fderiv_apply_const _ z v a hd] at h
  exact h

theorem tensor_readback {q : ℕ} (a : OriginalPhysicalTensor.Core S q)
    (ia : OutgoingChartIndex x d n hn × ℝ) (b : Complement S.completion)
    (z : NativeE 4) (hz : z ∈ localDomain x d n hn S R cap a₀ y₀ ia b) (v : Fin q → NativeE 4) :
    a.val (.inr b) (coordinateChange x d n hn S R cap a₀ y₀ ia b z)
      (fun j => fderiv ℝ (coordinateChange x d n hn S R cap a₀ y₀ ia b) z (v j)) =
      frame x d n hn S hS hAb anchor paired R cap a₀ y₀ ia b z
        (P053OutgoingProductTensor.linear x d n hn R cap a₀ y₀ S hS hAb anchor paired pos q ia a z v) := by
  rw [P053OutgoingProductTensor.linear_readback x d n hn R cap a₀ y₀ S hS hAb anchor paired pos a ia z hz.1]
  change a.val (.inr b) (coordinates S b (sourcePoint x d n hn R cap a₀ y₀ S ia) z)
    (fun j => fderiv ℝ (coordinates S b (sourcePoint x d n hn R cap a₀ y₀ S ia)) z (v j)) =
    fromGlobal S b (coordinates S b (sourcePoint x d n hn R cap a₀ y₀ S ia) z)
      (globalFrame x d n S hn anchor paired hS hAb (regularParameter x d n hn R cap a₀ y₀ ia z)
        ((initialFrame S hS hAb anchor).symm
          (initialFrame S hS hAb anchor
            ((globalFrame x d n S hn anchor paired hS hAb (regularParameter x d n hn R cap a₀ y₀ ia z)).symm
              (pullback S hS a (sourcePoint x d n hn R cap a₀ y₀ S ia) z v)))))
  rw [LinearIsometryEquiv.symm_apply_apply,LinearIsometryEquiv.apply_symm_apply]
  rw [pullback_all_slots S hS b a (sourcePoint x d n hn R cap a₀ y₀ S ia) z
    ((sourcePoint_smooth x d n hn R cap a₀ y₀ S ia).contMDiffAt ((domain_open x d n hn R cap a₀ y₀ ia).mem_nhds hz.1))
    hz.2.1 hz.2.2 v]
  change _ = fromGlobal S b (coordinates S b (sourcePoint x d n hn R cap a₀ y₀ S ia) z)
    ((fromGlobal S b (coordinates S b (sourcePoint x d n hn R cap a₀ y₀ S ia) z)).symm _)
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl


#print axioms frame_inner
#print axioms frame_smooth
#print axioms frame_connection
#print axioms tensor_readback
end P053.OutgoingRegularJetTransport
