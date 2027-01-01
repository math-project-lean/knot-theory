import GeometryRetainedNative
import I07OriginalPhysicalNativePairing

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
open Set Function Bundle Manifold
open scoped ContDiff Topology BigOperators Matrix Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P038Geometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry CovariantSobolev
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverCovariantTensor
open ASDNormalConventions ASDCharacteristicNumbers
open P026OriginalContext GG28Construction P030ExactHodge
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
variable (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
local notation "P" => P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction
local notation "A" => Q.D7.native
local notation "F" => selectedFibre x d n S hS hAb anchor hn Q.D7
local notation "B" => (P).D28.native
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG02.Reentry983 Geometry.GG02.Reentry984
open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809

/-- The old actual reference-cover test is pulled into the SAME selected
retained chart by its original constant tangent and colour maps. -/
def retainedSelectedField (q : ℕ) (i : (A).Chart) (p : Completion.Surface d.disk)
    (bp : retained949Domain x d n S p) (f : E4 → NativeOrdered 4 q AdjointModel) :
    E4 → NativeOrdered 4 q (F i) := fun v =>
  (retainedTensorTransport x d n S hS hAb pos anchor hn Q hReduction q i p bp).symm
    (f (P026SelectedDerivative.retainedOriginalGauge x d S p bp v))

theorem retainedOld_selected (q : ℕ) (i : (A).Chart) (p : Completion.Surface d.disk)
    (bp : retained949Domain x d n S p) (f : E4 → NativeOrdered 4 q AdjointModel) :
    retainedOldField x d n S hS hAb pos anchor hn Q hReduction q i p bp
      (retainedSelectedField x d n S hS hAb pos anchor hn Q hReduction q i p bp f) = f := by
  funext y
  unfold retainedOldField retainedSelectedField
  rw [ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply]

/-- The actual physical reference tensor readout. Physical fibres and tangent
maps are evaluated only on the original OffAxisSource. -/
def retainedPhysicalTensorReadout {q : ℕ} (p : Completion.Surface d.disk)
    (T : CovariantTensor S.bundle q)
    (z : OffAxisSource (G:=S.completion) n (S.atlas.charts p).chart) :
    NativeOrdered 4 q AdjointModel := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  exact ((S.atlas.charts p).fiberIsometry z).toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
    ((T (coverPoint n (S.atlas.charts p).chart z)).compContinuousLinearMap
      (fun _ => coverTangent n (S.atlas.charts p).chart z))

/-- Genuine same-Q D31/Raw readback in EVERY covariant slot. The selected
field is computed, and the physical caller remains off the original axis. -/
theorem retainedSelected_covariant_physical {q : ℕ}
    (i : (A).Chart) (p : Completion.Surface d.disk) (bp : retained949Domain x d n S p)
    (hi : Q.D7.charts.finite.index i = .inr (.inr (.inl ⟨p,bp⟩)))
    (q₀ : ASDGeometry.Complement S.completion) (T : CovariantTensor S.bundle q)
    (f : E4 → NativeOrdered 4 q AdjointModel)
    (hf : ContDiffOn ℝ ∞ f (uniformizingSource S.completion n (S.atlas.charts p).chart))
    (hlift : ∀ y : OffAxisSource (G:=S.completion) n (S.atlas.charts p).chart,
      f y.val = retainedPhysicalTensorReadout x d n S p T y)
    (v : E4) (hv : v ∈ (A).domain i)
    (hz : P026SelectedDerivative.retainedOriginalGauge x d S p bp v ∈
      OffAxisSource (G:=S.completion) n (S.atlas.charts p).chart) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ hT : SmoothTensor AdjointModel T,
    retainedTensorTransport x d n S hS hAb pos anchor hn Q hReduction (q+1) i p bp
      ((P).D31.ordered i
        (retainedSelectedField x d n S hS hAb pos anchor hn Q hReduction q i p bp f) v) =
    retainedPhysicalTensorReadout x d n S p
      (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT)
      ⟨P026SelectedDerivative.retainedOriginalGauge x d S p bp v,hz⟩ := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro hT
  let R := P026SelectedDerivative.retainedOriginalGauge x d S p bp
  have hfz : DifferentiableAt ℝ f (R v) :=
    (hf.contDiffAt ((S.atlas.charts p).uniformizing_open.mem_nhds hz.1)).differentiableAt (by simp)
  have hs : DifferentiableAt ℝ
      (retainedSelectedField x d n S hS hAb pos anchor hn Q hReduction q i p bp f) v :=
    (retainedTensorTransport x d n S hS hAb pos anchor hn Q hReduction q i p bp).symm.differentiableAt.comp
      v (hfz.comp v R.differentiableAt)
  rw [retainedOriginal_covariant_transport x d n S hS hAb pos anchor hn Q hReduction
    i p bp hi _ v hv hs,retainedOld_selected]
  apply ContinuousMultilinearMap.ext
  intro w
  exact actualReferenceCoverCovariantTensor_eq S hS p q₀ T f hf
    (fun y a => congrArg (fun Z : NativeOrdered 4 q AdjointModel => Z a) (hlift y)) hT ⟨R v,hz⟩ w

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P038Geometry
