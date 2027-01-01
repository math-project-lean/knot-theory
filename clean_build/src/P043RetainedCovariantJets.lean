import P043RetainedCovariantStep

/-! A local literal zeroth-order original copy determines EVERY true I02
covariant jet in the unchanged selected connection. The copy premise is
the explicit field readback of the constructed rotation components; it
does not assume any derivative, energy inequality, or completed map. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RetainedCovariantJets
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG06.Rescue809
open Geometry.GG02.OriginalFrame809
open GG28Construction P026Connection P026SelectedDerivative
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open NativeFiniteJets P043RetainedCovariantStep
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
  (D7 : GG07Data x d n S hn)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
local notation "F" => selectedFibre x d n S hS hAb anchor hn D7
local notation "e" => selectedCoordinates x d n S hS hAb anchor hn D7
local notation "C" => selectedCoefficients x d S hS hAb anchor hn D7
variable (gcap : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
  (D8 : GG08Data x d n S hn gcap D7) (M : ModelBundle x d S anchor hn D7)
  (D31 : GG31Data x d n S hS hAb anchor hn gcap D7 D8 M)
local notation "Conn" => D01NativeCore.originalCoefficients D7.native D8.metric F C
variable (i : D7.native.Chart) (p : Completion.Surface d.disk)
  (bp : retained949Domain x d n S p)
  (hi : D7.charts.finite.index i = .inr (.inr (.inl ⟨p,bp⟩)))
local notation "Q" => retainedOriginalGauge x d S p bp
variable {r : ℕ}
  (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) r) (s : OriginalCore S r R)

local notation "J" => copiedJet x d n S hS hAb anchor hn D7 i p bp R s
include D31 hi

theorem local_jet_tensor
    (coreQ : D01NativeCore.CoreAt D7.native F (M.native hS hAb) r)
    (U : Set E4) (hU : IsOpen U) (hUi : U⊆D7.native.domain i)
    (hread : ∀ z∈U, ∀ v : Fin r→E4,
      e i (coreQ.val i z v)=s.val (.inl p) (Q z) (fun j=>Q (v j)))
    (m : ℕ) (z : E4) (hz : z∈U) :
    orderedCovariantTensorJet Conn coreQ m i z=J m z := by
  induction m generalizing z with
  | zero =>
      apply ContinuousMultilinearMap.ext
      intro v
      apply (e i).injective
      exact (hread z hz v).trans
        (copiedJet_read x d n S hS hAb anchor hn D7 i p bp R s 0 z v).symm
  | succ m ih =>
      rw [orderedCovariantTensorJet_succ Conn coreQ m i z]
      have hgerm : (fun y=>orderedCovariantTensorJet Conn coreQ m i y)=ᶠ[𝓝 z] J m := by
        filter_upwards [hU.mem_nhds hz] with y hy
        exact ih y hy
      exact (orderedCovariantTensor_congr_germ Conn i _ _ z (ih z hz) hgerm).trans
        (copiedJet_I02_step x d n S hS hAb anchor hn D7 i p bp hi R s
          gcap D8 M D31 m z (hUi hz))

theorem local_all_jets
    (coreQ : D01NativeCore.CoreAt D7.native F (M.native hS hAb) r)
    (U : Set E4) (hU : IsOpen U) (hUi : U⊆D7.native.domain i)
    (hread : ∀ z∈U, ∀ v : Fin r→E4,
      e i (coreQ.val i z v)=s.val (.inl p) (Q z) (fun j=>Q (v j)))
    (m : ℕ) (z : E4) (hz : z∈U) (v : Fin (r+m)→E4) :
    e i (orderedCovariantTensorJet Conn coreQ m i z v)=
      orderedCovariantTensorJet (originalNativeConnection S hS) s m (.inl p)
        (Q z) (fun j=>Q (v j)) := by
  rw [local_jet_tensor x d n S hS hAb anchor hn D7 gcap D8 M D31
    i p bp hi R s coreQ U hU hUi hread m z hz]
  exact copiedJet_read x d n S hS hAb anchor hn D7 i p bp R s m z v

#print axioms local_jet_tensor
#print axioms local_all_jets
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RetainedCovariantJets
