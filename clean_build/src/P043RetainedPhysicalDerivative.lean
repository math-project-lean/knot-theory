import P026GG31RetainedReadback

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option warningAsError false
set_option maxHeartbeats 500000
set_option maxRecDepth 8192
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Filter Manifold
open scoped Topology ContDiff Manifold BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RetainedPhysicalDerivative
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry CovariantSobolev
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open Geometry.GG02 Geometry.GG02.NormalizedFamily809
open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open Geometry.GG13 Geometry.GG13CoverLift Geometry.GG13CoverNative
open GG28Construction P026Connection P026SelectedDerivative
open KnotHolonomy.ContractRevision20261020
open NativeEuclideanMetricTensor NativeNormalCoverLeviCivita NativeModelCovariantTensor
open NativeNormalCoverCovariantTensor NativeCovariantCalculus P026LC P026TensorAllSlots
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0 < n)
  (gcap : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
  (D7 : GG07Data x d n S hn) (D8 : GG08Data x d n S hn gcap D7)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle
local notation "F" => selectedFibre x d n S hS hAb anchor hn D7
local notation "e" => selectedCoordinates x d n S hS hAb anchor hn D7


/-- The actual higher tensor lift into the selected fibre, through the
unchanged retained 950 gauge in every tangent slot. -/
def retainedTensorLift {r : ℕ} (i : D7.native.Chart) (p : Completion.Surface d.disk)
    (bp : retained949Domain x d n S p) (t : LocalTensor r AdjointModel) (z : E4) :
    NativeOrdered 4 r (F i) :=
  GG29Construction.orderedTransport r (retainedOriginalGauge x d S p bp).symm
    (e i).symm.toContinuousLinearEquiv (t (retainedOriginalGauge x d S p bp z))

theorem retainedTensorLift_read {r : ℕ} (i : D7.native.Chart) (p : Completion.Surface d.disk)
    (bp : retained949Domain x d n S p) (t : LocalTensor r AdjointModel)
    (z : E4) (v : Fin r → E4) :
    e i (retainedTensorLift x d S hS hAb anchor hn D7 i p bp t z v) =
      t (retainedOriginalGauge x d S p bp z)
        (fun j => retainedOriginalGauge x d S p bp (v j)) := by
  simp only [retainedTensorLift,GG29Construction.orderedTransport_apply,
    ContinuousLinearEquiv.symm_symm,LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    LinearIsometryEquiv.apply_symm_apply]

theorem retainedTensorLift_differentiableAt {r : ℕ} (i : D7.native.Chart)
    (p : Completion.Surface d.disk) (bp : retained949Domain x d n S p)
    (t : LocalTensor r AdjointModel) (z : E4)
    (ht : DifferentiableAt ℝ t (retainedOriginalGauge x d S p bp z)) :
    DifferentiableAt ℝ (retainedTensorLift x d S hS hAb anchor hn D7 i p bp t) z :=
  (GG29Construction.orderedTransport r (retainedOriginalGauge x d S p bp).symm
    (e i).symm.toContinuousLinearEquiv).differentiableAt.comp z
      (ht.comp z (retainedOriginalGauge x d S p bp).differentiableAt)


variable {x d S hS hAb anchor hn gcap D7 D8}
  {M : ModelBundle x d S anchor hn D7}
  (D : GG31Data x d n S hS hAb anchor hn gcap D7 D8 M)

/-- The actual constructed higher derivative reads the original physical
native adjoint covariant tensor, with its original Levi-Civita connection,
on the literal original tangent vectors. No derivative equality is assumed. -/
theorem retained_original_tensor {r : ℕ} (i : D7.native.Chart)
    (p : Completion.Surface d.disk) (bp : retained949Domain x d n S p)
    (hi : D7.charts.finite.index i = .inr (.inr (.inl ⟨p,bp⟩)))
    (T : CovariantTensor S.bundle r) (t : LocalTensor r AdjointModel)
    (ht : ContDiffOn ℝ ∞ t (uniformizingSource S.completion n (S.atlas.charts p).chart))
    (hread : ∀ (a : OffAxisSource (G := S.completion) n (S.atlas.charts p).chart)
      (v : Fin r → E4), t a.val v = (S.atlas.charts p).fiberIsometry a
        (T (coverPoint n (S.atlas.charts p).chart a)
          (fun j => coverTangent n (S.atlas.charts p).chart a (v j))))
    (hT : SmoothTensor AdjointModel T)
    (z : E4) (hz : z ∈ D7.native.domain i)
    (hoff : retainedOriginalGauge x d S p bp z ∈
      OffAxisSource (G := S.completion) n (S.atlas.charts p).chart)
    (v : Fin (r+1) → E4) :
    e i (D.ordered i (retainedTensorLift x d S hS hAb anchor hn D7 i p bp t) z v) =
      (S.atlas.charts p).fiberIsometry ⟨retainedOriginalGauge x d S p bp z,hoff⟩
        (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT
          (coverPoint n (S.atlas.charts p).chart ⟨retainedOriginalGauge x d S p bp z,hoff⟩)
          (fun j => coverTangent n (S.atlas.charts p).chart
            ⟨retainedOriginalGauge x d S p bp z,hoff⟩ (retainedOriginalGauge x d S p bp (v j)))) := by
  let a : OffAxisSource (G := S.completion) n (S.atlas.charts p).chart :=
    ⟨retainedOriginalGauge x d S p bp z,hoff⟩
  have hsrc : a.val ∈ uniformizingSource S.completion n (S.atlas.charts p).chart ∧
      normalProjection a.val ≠ 0 := by
    simpa only [actualOffAxisSource_eq,Set.mem_inter_iff,Set.mem_ofPred_eq] using a.property
  have htd : DifferentiableAt ℝ t a.val :=
    (ht.contDiffAt ((uniformizingSource_isOpen S.completion n (S.atlas.charts p).chart
      ).mem_nhds hsrc.1)).differentiableAt (by simp)
  rw [D.ordered_prescribed]
  refine (P026SelectedDerivative.retained_ordered_read x d S hS hAb anchor hn gcap D7 D8 i p bp hi _ t z hz
    (retainedTensorLift_differentiableAt x d S hS hAb anchor hn D7 i p bp t z htd) htd
    (Filter.Eventually.of_forall (fun y b =>
      (retainedTensorLift_read x d S hS hAb anchor hn D7 i p bp t y b).symm)) v).trans ?_
  exact retainedTensorDerivative_actual x d S hS p (coverPoint n (S.atlas.charts p).chart a)
    T t ht hread hT a (fun j => retainedOriginalGauge x d S p bp (v j))


#print axioms retainedTensorLift_read
#print axioms retained_original_tensor
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RetainedPhysicalDerivative
