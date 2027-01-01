import P053IncomingOrdinaryConnectionChange
import P053IncomingProductTensor
import P053CrossAtlasTensorNaturality

/-! The original incoming physical tensor and all its covariant jets in
an actual ordinary native chart. The colour frame is the original deep
end frame, and its connection equation is derived from that producer. -/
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
namespace P053.IncomingRegularJetTransport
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

def frameIso (ia : IncomingChartIndex × ℝ) (b : Complement S.completion) (z : NativeE 4) :
    InitialFibre x d S hS hAb anchor ≃ₗᵢ[ℝ] AdjointModel :=
  ((initialFrame S hS hAb anchor).symm.trans
    (globalFrame x d n S hn anchor paired hS hAb hR (regularParameter ia z))).trans
      (fromGlobal S b (coordinateChange x d n S ia b z))

def frame (ia : IncomingChartIndex × ℝ) (b : Complement S.completion) (z : NativeE 4) :
    InitialFibre x d S hS hAb anchor →L[ℝ] AdjointModel :=
  (frameIso x d n hn S hS hAb anchor paired hR ia b z).toContinuousLinearEquiv.toContinuousLinearMap

theorem frame_inner (ia : IncomingChartIndex × ℝ) (b : Complement S.completion)
    (z : NativeE 4) (v w : InitialFibre x d S hS hAb anchor) :
    inner ℝ (frame x d n hn S hS hAb anchor paired hR ia b z v)
      (frame x d n hn S hS hAb anchor paired hR ia b z w) = inner ℝ v w :=
  (frameIso x d n hn S hS hAb anchor paired hR ia b z).inner_map_map v w

theorem frame_smooth (ia : IncomingChartIndex × ℝ) (b : Complement S.completion) :
    ContDiffOn ℝ ∞ (frame x d n hn S hS hAb anchor paired hR ia b)
      (localDomain x d n S ia b) := by
  intro z hz
  let U := fun y => (globalFrame x d n S hn anchor paired hS hAb hR
    (regularParameter ia y)).toContinuousLinearEquiv.toContinuousLinearMap
  have hU : ContDiffAt ℝ ∞ U z :=
    globalFrame_smoothAt x d n S hn anchor paired hS hAb hR
      (regularParameter ia) z (parameter_smoothAt ia z hz.1)
  have h := OriginalRegularFrameConnection.smoothAt S b (sourcePoint x d n S ia) U z
    ((sourcePoint_smooth x d n S ia).contMDiffAt ((domain_open ia).mem_nhds hz.1))
    hz.2.1 hz.2.2 hU
  exact (h.clm_comp (contDiffAt_const
    (c := (initialFrame S hS hAb anchor).symm.toContinuousLinearEquiv.toContinuousLinearMap))).contDiffWithinAt

theorem frame_parallel (ia : IncomingChartIndex × ℝ) (b : Complement S.completion)
    (z : NativeE 4) (hz : z ∈ localDomain x d n S ia b)
    (v : NativeE 4) (a : InitialFibre x d S hS hAb anchor) :
    fderiv ℝ (fun y => frame x d n hn S hS hAb anchor paired hR ia b y a) z v +
      (originalNativeConnection S hS).coefficient (.inr b) (coordinateChange x d n S ia b z)
        (fderiv ℝ (coordinateChange x d n S ia b) z v)
        (frame x d n hn S hS hAb anchor paired hR ia b z a) = 0 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let U := fun y => (globalFrame x d n S hn anchor paired hS hAb hR
    (regularParameter ia y)).toContinuousLinearEquiv.toContinuousLinearMap
  have hU : ContDiffAt ℝ ∞ U z :=
    globalFrame_smoothAt x d n S hn anchor paired hS hAb hR
      (regularParameter ia) z (parameter_smoothAt ia z hz.1)
  exact OriginalRegularFrameConnection.parallel S hS b (sourcePoint x d n S ia) U z
    ((sourcePoint_smooth x d n S ia).contMDiffAt ((domain_open ia).mem_nhds hz.1))
    hz.2.1 hz.2.2 hU
    (fun w c => globalFrame_parallel x d n S hn anchor paired hS hAb hR
      (regularParameter ia) z (parameter_smoothAt ia z hz.1)
      (parameter_time ia z hz.1) w c)
    v ((initialFrame S hS hAb anchor).symm a)

theorem frame_connection (ia : IncomingChartIndex × ℝ) (b : Complement S.completion)
    (z : NativeE 4) (hz : z ∈ localDomain x d n S ia b)
    (v : NativeE 4) (a : InitialFibre x d S hS hAb anchor) :
    fderiv ℝ (frame x d n hn S hS hAb anchor paired hR ia b) z v a +
      (originalNativeConnection S hS).coefficient (.inr b) (coordinateChange x d n S ia b z)
        (fderiv ℝ (coordinateChange x d n S ia b) z v)
        (frame x d n hn S hS hAb anchor paired hR ia b z a) = 0 := by
  have h := frame_parallel x d n hn S hS hAb anchor paired hR ia b z hz v a
  have hd := ((frame_smooth x d n hn S hS hAb anchor paired hR ia b).contDiffAt
    ((localDomain_open x d n S ia b).mem_nhds hz)).differentiableAt (by simp)
  rw [OriginalRegularFrameConnection.fderiv_apply_const _ z v a hd] at h
  exact h

theorem tensor_readback {q : ℕ} (a : OriginalPhysicalTensor.Core S q)
    (ia : IncomingChartIndex × ℝ) (b : Complement S.completion)
    (z : NativeE 4) (hz : z ∈ localDomain x d n S ia b) (v : Fin q → NativeE 4) :
    a.val (.inr b) (coordinateChange x d n S ia b z)
      (fun j => fderiv ℝ (coordinateChange x d n S ia b) z (v j)) =
      frame x d n hn S hS hAb anchor paired hR ia b z
        (P053IncomingProductTensor.linear x d n hn S hS hAb anchor paired hR q ia a z v) := by
  rw [P053IncomingProductTensor.linear_readback x d n hn S hS hAb anchor paired hR a ia z hz.1]
  change a.val (.inr b) (coordinates S b (sourcePoint x d n S ia) z)
    (fun j => fderiv ℝ (coordinates S b (sourcePoint x d n S ia)) z (v j)) =
    fromGlobal S b (coordinates S b (sourcePoint x d n S ia) z)
      (globalFrame x d n S hn anchor paired hS hAb hR (regularParameter ia z)
        ((initialFrame S hS hAb anchor).symm
          (initialFrame S hS hAb anchor
            ((globalFrame x d n S hn anchor paired hS hAb hR (regularParameter ia z)).symm
              (pullback S hS a (sourcePoint x d n S ia) z v)))))
  rw [LinearIsometryEquiv.symm_apply_apply,LinearIsometryEquiv.apply_symm_apply]
  rw [pullback_all_slots S hS b a (sourcePoint x d n S ia) z
    ((sourcePoint_smooth x d n S ia).contMDiffAt ((domain_open ia).mem_nhds hz.1))
    hz.2.1 hz.2.2 v]
  change _ = fromGlobal S b (coordinates S b (sourcePoint x d n S ia) z)
    ((fromGlobal S b (coordinates S b (sourcePoint x d n S ia) z)).symm _)
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

/-- Every finite covariant order, with every tensor and derivative slot,
is the same literal original physical jet pairing on the regular locus. -/
theorem finite_pairing_frame {q : ℕ} (a c : OriginalPhysicalTensor.Core S q)
    (ia : IncomingChartIndex × ℝ) (b : Complement S.completion)
    (m : ℕ) (z : NativeE 4) (hz : z ∈ localDomain x d n S ia b)
    (e : Fin 4 → NativeE 4)
    (he : ∀ j k, (P037CylinderMetric.incomingCylinder x d n hn S hS).tensor ia z (e j) (e k) = if j=k then 1 else 0) :
    nativeJetPairing (originalNativeConnection S hS) (originalNativeMetric S hS)
      a c m (.inr b) (coordinateChange x d n S ia b z) =
    CrossAtlasTensorNaturality.finitePairing
      (P026LC.nativeLC incomingCylinderNativeAtlas
        (P037CylinderMetric.incomingCylinder x d n hn S hS) ia) (fun _ => 0)
      (P053IncomingProductTensor.linear x d n hn S hS hAb anchor paired hR q ia a)
      (P053IncomingProductTensor.linear x d n hn S hS hAb anchor paired hR q ia c) m z
      e := by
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
  have hv : ∀ j k, (originalNativeMetric S hS).tensor (.inr b) (F z)
      (fderiv ℝ F z (e j)) (fderiv ℝ F z (e k)) = if j=k then 1 else 0 := by
    intro j k
    exact (IncomingOrdinaryConnectionChange.metric x d n hn S hS ia b z hz (e j) (e k)).trans (he j k)
  rw [CrossAtlasTensorNaturality.native_finite_pairing A C (.inr b)
    (originalNativeMetric S hS) a c m (F z) (fun j => fderiv ℝ F z (e j)) hv]
  exact CrossAtlasTensorNaturality.finite_pairing Γ CA (C.christoffel (.inr b))
    (C.coefficient (.inr b)) U (A.domain (.inr b)) hU (A.domain_open (.inr b))
    F (coordinateChange_smooth x d n S ia b) hmap T
    (frame_smooth x d n hn S hS hAb anchor paired hR ia b)
    hconn (fun y hy v w => IncomingOrdinaryConnectionChange.christoffel
      x d n hn S hS ia b y hy v w)
    ((P026LC.nativeLC_smooth incomingCylinderNativeAtlas g ia).mono hsource)
    contDiffOn_const (originalNativeConnection_tangent_smooth S hS (.inr b))
    (originalNativeConnection_colour_smooth S hS (.inr b))
    (fun y _ v w => frame_inner x d n hn S hS hAb anchor paired hR ia b y v w)
    (P a) (P c) (a.val (.inr b)) (c.val (.inr b))
    ((P053IncomingProductTensor.linear_smooth x d n hn S hS hAb anchor paired hR a ia).mono hdeep)
    ((P053IncomingProductTensor.linear_smooth x d n hn S hS hAb anchor paired hR c ia).mono hdeep)
    (NativeCompactCore.core_smooth a (.inr b)) (NativeCompactCore.core_smooth c (.inr b))
    (fun y hy v => tensor_readback x d n hn S hS hAb anchor paired hR a ia b y hy v)
    (fun y hy v => tensor_readback x d n hn S hS hAb anchor paired hR c ia b y hy v)
    m z hz e

theorem finite_pairing {q : ℕ} (a c : OriginalPhysicalTensor.Core S q)
    (ia : IncomingChartIndex × ℝ) (b : Complement S.completion)
    (m : ℕ) (z : NativeE 4) (hz : z ∈ localDomain x d n S ia b) :
    nativeJetPairing (originalNativeConnection S hS) (originalNativeMetric S hS)
      a c m (.inr b) (coordinateChange x d n S ia b z) =
    CrossAtlasTensorNaturality.finitePairing
      (P026LC.nativeLC incomingCylinderNativeAtlas
        (P037CylinderMetric.incomingCylinder x d n hn S hS) ia) (fun _ => 0)
      (P053IncomingProductTensor.linear x d n hn S hS hAb anchor paired hR q ia a)
      (P053IncomingProductTensor.linear x d n hn S hS hAb anchor paired hR q ia c) m z
      (Geometry.GG37.nativeMetricFrame incomingCylinderNativeAtlas
        (P037CylinderMetric.incomingCylinder x d n hn S hS) ia z) := by
  exact finite_pairing_frame x d n hn S hS hAb anchor paired hR a c ia b m z hz
    (Geometry.GG37.nativeMetricFrame incomingCylinderNativeAtlas (P037CylinderMetric.incomingCylinder x d n hn S hS) ia z)
    (Geometry.GG37.nativeMetricFrame_orthonormal incomingCylinderNativeAtlas
      (P037CylinderMetric.incomingCylinder x d n hn S hS) ia z hz.1.1)

#print axioms frame_inner
#print axioms frame_smooth
#print axioms frame_connection
#print axioms tensor_readback
#print axioms finite_pairing_frame
#print axioms finite_pairing
end P053.IncomingRegularJetTransport
