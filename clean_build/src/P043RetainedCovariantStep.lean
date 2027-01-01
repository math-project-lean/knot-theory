import P043RotationRetained
import P043RetainedPhysicalDerivative
import P053E29RawOriginalAllJets
import D01NativeCoreDifferential

/-! Actual retained covariant derivatives on the same Q. Each old I02 jet
is copied by the unchanged normalized gauge in every slot. GG31's proved
physical derivative and P036's proved old physical jets identify the next
jet off the axis; continuity extends the identity to the full native chart.
No equality of covariant derivatives is taken as an input. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RetainedCovariantStep
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG06.Rescue809
open Geometry.GG02.OriginalFrame809
open GG28Construction P026Connection P026SelectedDerivative
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open NativeFiniteJets P043RetainedPhysicalDerivative

universe u v
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
  (D7 : GG07Data x d n S hn)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

local notation "F" => selectedFibre x d n S hS hAb anchor hn D7
local notation "e" => selectedCoordinates x d n S hS hAb anchor hn D7
local notation "C" => selectedCoefficients x d S hS hAb anchor hn D7

variable (i : D7.native.Chart) (p : Completion.Surface d.disk)
  (bp : retained949Domain x d n S p)
  (hi : D7.charts.finite.index i = .inr (.inr (.inl ⟨p,bp⟩)))
local notation "Q" => retainedOriginalGauge x d S p bp

include hi in
theorem gauge_mapsTo : MapsTo Q (D7.native.domain i) ((originalNativeAtlas S).domain (.inl p)) := by
  intro z hz
  change z ∈ (normalized809Family x d n S hn D7.charts.beta
    (D7.charts.finite.index i)).domain at hz
  rw [hi] at hz
  exact P043RotationRetained.gauge_mapsTo x d n S hn D7.charts.beta p bp hz

theorem extend_offAxis {Y : Type v} [TopologicalSpace Y] [T2Space Y]
    (L : E4 ≃L[ℝ] E4) (U : Set E4) (hU : IsOpen U)
    (hL : MapsTo L U ((originalNativeAtlas S).domain (.inl p)))
    (f g : E4 → Y) (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (he : ∀ z∈U, L z∈originalNativeOffAxisSet S (.inl p) → f z=g z) : EqOn f g U := by
  have hsub : L.symm ⁻¹' U ⊆ originalNativeDomain S (.inl p) := by
    intro z hz
    have h := hL hz
    simpa only [originalNativeAtlas,ContinuousLinearEquiv.apply_symm_apply] using h
  have hf' : ContinuousOn (f ∘ L.symm) (L.symm ⁻¹' U) :=
    hf.comp L.symm.continuous.continuousOn (fun _ h=>h)
  have hg' : ContinuousOn (g ∘ L.symm) (L.symm ⁻¹' U) :=
    hg.comp L.symm.continuous.continuousOn (fun _ h=>h)
  have h := originalNativeOpenSource_eqOn_of_offAxis S (.inl p)
    (hU.preimage L.symm.continuous) hsub hf' hg' (by
      intro z hz
      exact he (L.symm z) hz.1 (by simpa only [originalNativeAtlas,ContinuousLinearEquiv.apply_symm_apply] using hz.2))
  intro z hz
  have hz' : L z ∈ L.symm ⁻¹' U := by
    simpa only [mem_preimage,ContinuousLinearEquiv.symm_apply_apply] using hz
  simpa only [Function.comp_apply,ContinuousLinearEquiv.symm_apply_apply] using h hz'

variable {r : ℕ}
  (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) r) (s : OriginalCore S r R)

def copiedJet (m : ℕ) : E4 → NativeOrdered 4 (r+m) (F i) :=
  retainedTensorLift x d S hS hAb anchor hn D7 i p bp
    (orderedCovariantTensorJet (originalNativeConnection S hS) s m (.inl p))

theorem copiedJet_read (m : ℕ) (z : E4) (v : Fin (r+m) → E4) :
    e i (copiedJet x d n S hS hAb anchor hn D7 i p bp R s m z v) =
      orderedCovariantTensorJet (originalNativeConnection S hS) s m (.inl p)
        (Q z) (fun j=>Q (v j)) :=
  retainedTensorLift_read x d S hS hAb anchor hn D7 i p bp _ z v

include hi in
theorem copiedJet_smooth (m : ℕ) :
    ContDiffOn ℝ ∞ (copiedJet x d n S hS hAb anchor hn D7 i p bp R s m)
      (D7.native.domain i) := by
  letI := S.completion.ambientT2
  exact (GG29Construction.orderedTransport (r+m) (Q).symm
    (e i).symm.toContinuousLinearEquiv).contDiff.comp_contDiffOn
      ((orderedCovariantTensorJet_smooth (originalNativeConnection S hS) s
        (originalNativeConnection_colour_smooth S hS)
        (originalNativeConnection_tangent_smooth S hS) m (.inl p)).comp
        (Q).contDiff.contDiffOn (gauge_mapsTo x d n S hn D7 i p bp hi))

variable (gcap : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
  (D8 : GG08Data x d n S hn gcap D7) (M : ModelBundle x d S anchor hn D7)
  (D31 : GG31Data x d n S hS hAb anchor hn gcap D7 D8 M)
local notation "Conn" => D01NativeCore.originalCoefficients D7.native D8.metric F C
local notation "J" => copiedJet x d n S hS hAb anchor hn D7 i p bp R s

include D31 hi

theorem copiedJet_step_offAxis (m : ℕ) (z : E4) (hz : z∈D7.native.domain i)
    (hoff : Q z ∈ OffAxisSource (G:=S.completion) n (S.atlas.charts p).chart)
    (v : Fin (r+m+1) → E4) :
    e i (D31.ordered i (J m) z v)=e i (J (m+1) z v) := by
  letI := S.completion.ambientT2
  let T := KnotHolonomy.P036OriginalAllJets.jet S
    ⟨physicalTensor S R s,physicalTensor_smooth S R s⟩ m
  let t := orderedCovariantTensorJet (originalNativeConnection S hS) s m (.inl p)
  have ht : ContDiffOn ℝ ∞ t (uniformizingSource S.completion n (S.atlas.charts p).chart) :=
    orderedCovariantTensorJet_smooth (originalNativeConnection S hS) s
      (originalNativeConnection_colour_smooth S hS)
      (originalNativeConnection_tangent_smooth S hS) m (.inl p)
  have hread : ∀ (a : OffAxisSource (G:=S.completion) n (S.atlas.charts p).chart)
      (v : Fin (r+m) → E4), t a.val v=(S.atlas.charts p).fiberIsometry a
        (T.val (coverPoint n (S.atlas.charts p).chart a)
          (fun j=>coverTangent n (S.atlas.charts p).chart a (v j))) := by
    intro a v
    exact (KnotHolonomy.P036OriginalAllJets.physical_all_jets S hS R s m
      (.inl p) ⟨a.val,a.property⟩ v).symm
  have h := P043RetainedPhysicalDerivative.retained_original_tensor D31 i p bp hi T.val t ht hread T.property z hz hoff v
  rw [copiedJet_read]
  exact h.trans (KnotHolonomy.P036OriginalAllJets.physical_all_jets S hS R s (m+1)
    (.inl p) ⟨Q z,hoff⟩ (fun j=>Q (v j)))

theorem copiedJet_step (m : ℕ) (z : E4) (hz : z∈D7.native.domain i) :
    D31.ordered i (J m) z=J (m+1) z := by
  apply ContinuousMultilinearMap.ext
  intro v
  apply (e i).injective
  have hs0 := (D31.ordered_smooth i (J m)
    (copiedJet_smooth x d n S hS hAb anchor hn D7 i p bp hi R s m)).continuousOn
  have hs1 := (copiedJet_smooth x d n S hS hAb anchor hn D7 i p bp hi R s (m+1)).continuousOn
  have ev := (e i).continuous.comp
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (r+m+1)=>E4) (F i) v).continuous
  exact extend_offAxis x d n S p Q (D7.native.domain i) (D7.native.domain_open i)
    (gauge_mapsTo x d n S hn D7 i p bp hi)
    (fun y=>e i (D31.ordered i (J m) y v)) (fun y=>e i (J (m+1) y v))
    (ev.comp_continuousOn hs0) (ev.comp_continuousOn hs1)
    (fun y hy hoff=>copiedJet_step_offAxis x d n S hS hAb anchor hn D7 i p bp hi R s
      gcap D8 M D31 m y hy hoff v) hz

theorem copiedJet_I02_step (m : ℕ) (z : E4) (hz : z∈D7.native.domain i) :
    orderedCovariantTensor Conn i (J m) z=J (m+1) z := by
  rw [←D01NativeCore.ordered_eq_I02 D7.native D8.metric F (M.native hS hAb) C D31]
  exact copiedJet_step x d n S hS hAb anchor hn D7 i p bp hi R s gcap D8 M D31 m z hz

#print axioms copiedJet_step_offAxis
#print axioms copiedJet_step
#print axioms copiedJet_I02_step
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RetainedCovariantStep
