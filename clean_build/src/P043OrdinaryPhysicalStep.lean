import P043OrdinaryPhysicalReadback
import P043OrdinaryLCReadback
import P043PhysicalGlobalFrameStep
import P043PhysicalGlobalFrameSmooth

/-! Actual all-rank ordinary covariant differentiation. All coefficient
and LC readbacks are supplied by the original geometry and by the actual
physical connection; the only field input is its literal zeroth copy. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 120000
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OrdinaryPhysicalStep
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG06.Rescue809
open Geometry.GG02.OriginalFrame809
open KnotHolonomy.P002I02 P026Ordinary P026OrdinaryCurvature
open P026Connection P026TensorAllSlots GG28Construction
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
  (D7 : GG07Data x d n S hn)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle
local notation "F" => selectedFibre x d n S hS hAb anchor hn D7
local notation "e" => selectedCoordinates x d n S hS hAb anchor hn D7
local notation "C" => selectedCoefficients x d S hS hAb anchor hn D7
variable (gcap : ∀ _z : CapFilledCarrier x d n, E4→L[ℝ] E4→L[ℝ] ℝ)
  (D8 : GG08Data x d n S hn gcap D7)
  (M : ModelBundle x d S anchor hn D7)
  (D31 : GG31Data x d n S hS hAb anchor hn gcap D7 D8 M)
  (i : D7.native.Chart) (q : capAttachmentOriginalPiece x d S.completion)
  (a : (retained949RegularChart x d n S q).domain)
  (hi : D7.charts.finite.index i=.inr (.inr (.inr ⟨q,a⟩)))

include hi in
theorem selected_coefficient (p : Complement S.completion) (z v : E4)
    (hz : z∈D7.native.domain i) (c : F i) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    ordinaryPoint x d S q a z∈(extChartAt (𝓡 4) p).source →
    e i (C i z v c)=KnotHolonomy.P043PhysicalGlobalFrame.coefficient S p
      (actualCoordinates x d S q a p z)
      (fderiv ℝ (actualCoordinates x d S q a p) z v) (e i c) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  intro hp
  rw [selectedCoefficients_read]
  simp only [selectedModelCoefficients,hi,modelCoefficients]
  exact P043OrdinaryPhysicalReadback.coefficient_read x d S q a p z D7.charts.beta
    (P043OrdinaryMetricReadback.domain_read x d n S hn D7 i q a hi z hz) v (e i c) hp

include hi D31 in
theorem physical_step_in_chart {r : ℕ}
    (T : CovariantTensor S.bundle r) (hT : CovariantSobolev.SmoothTensor AdjointModel T)
    (s : E4→NativeOrdered 4 r (F i)) (U : Set E4)
    (hU : IsOpen U) (hUi : U⊆D7.native.domain i) (hs : ContDiffOn ℝ ∞ s U)
    (p : Complement S.completion) (z : E4) (hz : z∈U)
    (hreg : actualCoordinates x d S q a p z∈originalRegularDomain S p)
    (v : Fin (r+1)→E4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    (∀ y∈U, ∀ b : Fin r→E4, e i (s y b)=
      (actualOriginalFrame S.bundle (ordinaryPoint x d S q a y)).symm
        (T (ordinaryPoint x d S q a y)
          (fun j=>mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q a) y (b j)))) →
    ordinaryPoint x d S q a z∈(extChartAt (𝓡 4) p).source →
    e i (D31.ordered i s z v)=
      (actualOriginalFrame S.bundle (ordinaryPoint x d S q a z)).symm
        (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT
          (ordinaryPoint x d S q a z)
          (fun j=>mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q a) z (v j))) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  intro hread hp
  let P := ordinaryPoint x d S q a
  let f := actualCoordinates x d S q a p
  let t := KnotHolonomy.P043PhysicalGlobalFrame.tensor S T p
  let B := KnotHolonomy.P043PhysicalGlobalFrame.coefficient S p
  let L := (e i).toContinuousLinearEquiv.toContinuousLinearMap
  have ho := P043OrdinaryMetricReadback.domain_read x d n S hn D7 i q a hi z (hUi hz)
  have hf := actualCoordinates_contDiffAt x d S D7.charts.beta q a p z ho hp
  have ht := KnotHolonomy.P043PhysicalGlobalFrame.tensor_smoothOn S T hT p
  have hnear := (ordinaryPoint_contMDiffAt x d S D7.charts.beta q a z ho).continuousAt.eventually
    ((isOpen_extChartAt_source (I:=𝓡 4) p).mem_nhds hp)
  have hr : ∀ᶠ y in 𝓝 z, ∀ b : Fin r→E4,
      t (f y) (fun j=>fderiv ℝ f y (b j))=L (s y b) := by
    filter_upwards [hU.mem_nhds hz,hnear] with y hy hpy
    intro b
    exact (P043OrdinaryPhysicalReadback.tensor_readback x d S q a p y T D7.charts.beta
      (P043OrdinaryMetricReadback.domain_read x d n S hn D7 i q a hi y (hUi hy)) b hpy).trans
      (hread y hy b).symm
  have hnatur := direction_natural (E:=E4) (P026LC.nativeLC D7.native D8.metric i)
    ((originalNativeConnection S hS).christoffel (.inr p)) (C i) B f (fun _=>L) s t
    z (v 0) (Fin.tail v) (hf.differentiableAt (by simp))
    ((hf.fderiv_right (m:=1) (by simp)).differentiableAt (by simp))
    (differentiableAt_const L) ((hs.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))
    ((ht.contDiffAt ((originalRegularDomain_open S p).mem_nhds hreg)).differentiableAt (by simp))
    hr (by
      intro c
      simpa only [L,B,f,fderiv_const_apply,ContinuousLinearMap.zero_apply,zero_add,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv,ContinuousLinearEquiv.coe_coe] using
        selected_coefficient x d n S hS hAb anchor hn D7 i q a hi p z (v 0) (hUi hz) c hp)
    (fun w=>P043OrdinaryLCReadback.lc_fixed_chart x d n S hS hn D7 gcap D8 i q a hi
      p z (v 0) w (hUi hz) hreg hp)
  have hphys := KnotHolonomy.P043PhysicalGlobalFrame.physical_step S hS T hT p
    (originalRegularDomain S p) (originalRegularDomain_open S p) (fun _ h=>h)
    t ht (fun _ _=>rfl) (f z) hreg
  have hval := congrArg (fun R : NativeOrdered 4 (r+1) AdjointModel=>
    R (fun j=>fderiv ℝ f z (v j))) hphys
  change _=direction ((originalNativeConnection S hS).christoffel (.inr p)) B t
    (f z) (fderiv ℝ f z (v 0)) (fun j=>fderiv ℝ f z (Fin.tail v j)) at hval
  rw [D31.ordered_prescribed]
  exact hnatur.symm.trans (hval.symm.trans
    (P043OrdinaryPhysicalReadback.tensor_readback x d S q a p z
      (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT)
      D7.charts.beta ho v hp))

#print axioms physical_step_in_chart
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OrdinaryPhysicalStep
