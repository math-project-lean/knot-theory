import P043OrdinaryPhysicalStep
import P053E29RawOriginalAllJets
import D01NativeCoreDifferential

/-! Every finite native jet on the actual ordinary branch is the genuine
original physical jet. The hypothesis is only the local zeroth-order
value of the already constructed copy. -/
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
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OrdinaryCovariantJets
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG06.Rescue809
open Geometry.GG02.OriginalFrame809
open KnotHolonomy.P002I02 P026Ordinary P026OrdinaryCurvature P026Connection GG28Construction
open KnotHolonomy.P036OriginalNativePhysicalCore KnotHolonomy.P036OriginalAllJets NativeFiniteJets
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
variable (gcap : ∀ _z : CapFilledCarrier x d n, E4→L[ℝ] E4→L[ℝ] ℝ)
  (D8 : GG08Data x d n S hn gcap D7)
  (M : ModelBundle x d S anchor hn D7)
  (D31 : GG31Data x d n S hS hAb anchor hn gcap D7 D8 M)
  (i : D7.native.Chart) (q : capAttachmentOriginalPiece x d S.completion)
  (a : (retained949RegularChart x d n S q).domain)
  (hi : D7.charts.finite.index i=.inr (.inr (.inr ⟨q,a⟩)))
local notation "Conn" => D01NativeCore.originalCoefficients D7.native D8.metric F C
variable {r : ℕ}
  (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) r) (s : OriginalCore S r R)
local notation "T" => (⟨physicalTensor S R s,physicalTensor_smooth S R s⟩ : SmoothTensor S r)

include hi D31 in
theorem local_all_jets
    (coreQ : D01NativeCore.CoreAt D7.native F (M.native hS hAb) r)
    (U : Set E4) (hU : IsOpen U) (hUi : U⊆D7.native.domain i)
    (m : ℕ) (z : E4) (hz : z∈U) (v : Fin (r+m)→E4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    (∀ y∈U, ∀ b : Fin r→E4, e i (coreQ.val i y b)=
      (actualOriginalFrame S.bundle (ordinaryPoint x d S q a y)).symm
        (physicalTensor S R s (ordinaryPoint x d S q a y)
          (fun j=>mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q a) y (b j)))) →
    e i (orderedCovariantTensorJet Conn coreQ m i z v)=
      (actualOriginalFrame S.bundle (ordinaryPoint x d S q a z)).symm
        ((jet S T m).val (ordinaryPoint x d S q a z)
          (fun j=>mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q a) z (v j))) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  intro hread
  induction m generalizing z with
  | zero => exact hread z hz v
  | succ m ih =>
      let p := ordinaryPoint x d S q a z
      have hp : p∈(extChartAt (𝓡 4) p).source := mem_extChartAt_source p
      have hreg : actualCoordinates x d S q a p z∈originalRegularDomain S p := by
        simpa [actualCoordinates,extChartAt] using originalRegularDomain_self S p
      have hs := (orderedCovariantTensorJet_smooth Conn coreQ
        (fun j=>selectedCoefficients_smooth x d S hS hAb anchor hn D7 j)
        (P026LC.nativeLC_smooth D7.native D8.metric) m i).mono hUi
      rw [orderedCovariantTensorJet_succ Conn coreQ m i z,
        ←D01NativeCore.ordered_eq_I02 D7.native D8.metric F (M.native hS hAb) C D31]
      exact P043OrdinaryPhysicalStep.physical_step_in_chart x d n S hS hAb anchor hn
        D7 gcap D8 M D31 i q a hi (jet S T m).val (jet S T m).property
        (orderedCovariantTensorJet Conn coreQ m i) U hU hUi hs p z hz hreg v
        (fun y hy b=>ih y hy b) hp

#print axioms local_all_jets
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OrdinaryCovariantJets
