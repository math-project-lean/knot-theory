import P043RetainedCovariantJets
import P043RetainedCovariantMetric

/-! Exact native covariant energy of the literal retained copy. This
combines the actual all-axis/all-order derivative identity with contraction
in the unchanged original metric. It introduces no energy or isometry
premise, and keeps every covariant tangent slot. -/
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
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RetainedCovariantEnergy
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG06.Rescue809
open Geometry.GG02.OriginalFrame809
open GG28Construction P026Connection P026SelectedDerivative
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open NativeFiniteJets P043RetainedCovariantStep P043RetainedCovariantJets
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

include D31 hi

theorem local_energy
    (t : D01NativeCore.CoreAt D7.native F (M.native hS hAb) r)
    (U : Set E4) (hU : IsOpen U) (hUi : U⊆D7.native.domain i)
    (hread : ∀ z∈U, ∀ v : Fin r→E4,
      e i (t.val i z v)=s.val (.inl p) (Q z) (fun j=>Q (v j)))
    (m : ℕ) (z : E4) (hz : z∈U) :
    nativeJetEnergy Conn D8.metric t m i z=
      nativeJetEnergy (originalNativeConnection S hS) (originalNativeMetric S hS)
        s m (.inl p) (Q z) := by
  letI := S.completion.ambientT2
  have hzi := hUi hz
  have hzq := gauge_mapsTo x d n S hn D7 i p bp hi hzi
  rw [←nativeJetPairing_self_eq_energy Conn D8.metric t m i z hzi,
    ←nativeJetPairing_self_eq_energy (originalNativeConnection S hS)
      (originalNativeMetric S hS) s m (.inl p) (Q z) hzq]
  unfold nativeJetPairing
  apply Finset.sum_congr rfl
  intro j _
  exact P043RetainedCovariantMetric.ordered_pairing_read x d n S hS hAb anchor hn
    gcap D7 D8 i p bp hi z hzi _ _ _ _
    (local_all_jets x d n S hS hAb anchor hn D7 gcap D8 M D31
      i p bp hi R s t U hU hUi hread j z hz)
    (local_all_jets x d n S hS hAb anchor hn D7 gcap D8 M D31
      i p bp hi R s t U hU hUi hread j z hz)

#print axioms local_energy
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RetainedCovariantEnergy
