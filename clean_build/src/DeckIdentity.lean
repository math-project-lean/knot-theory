import SourceDeckObservation
import TargetDeckObservation

set_option linter.unusedSectionVars false
noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
set_option debug.skipKernelTC false
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 10600

open Set Filter Topology MeasureTheory
open scoped Topology ContDiff

namespace Knot036.Chart

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG02 Geometry.GG26CanonicalFibre GG28Construction
open P036OriginalTargetDensity P037SameWitness


section

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  (A : NativeAtlasData M) (AL : NativeAtlasLaws A) (F : A.Chart → Type*)
  [∀ j, NormedAddCommGroup (F j)] [∀ j, NormedSpace ℝ (F j)]
  (R : NativeLinearTransport A F) (i : A.Chart)
  (S : A.Model → Fibre →L[ℝ] F i) (T : A.Model → F i →L[ℝ] Fibre)


include AL in
theorem deckMatrix_zero (hl : GG29Construction.TransportLaws A AL F R)
    (h : ∀ y ∈ A.domain i, ∀ v, T y (S y v) = v)
    (z : A.Model) (hz : z ∈ A.domain i) (v : Fibre) :
    deckMatrix A F R i S T 0 z v = v := by
  simp only [deckMatrix, ContinuousLinearMap.comp_apply, neg_zero,
    A.deck_zero i z hz, hl.deck_zero i z hz, h z hz]

end
universe u

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n) (w : Paired x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  {reducible : Bool → Prop}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
  (mu : Bool → ℝ)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion

local notation "A" => w.Q.D7.native
local notation "F" => selectedFibre x d n S hS hAb anchor hn w.Q.D7
local notation "N" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "R₀" => (N).D29.tensor.ordered 0
local notation "R₂" => (N).D29.tensor.alternating 2


open NativeFiniteJets NativeInvariantSmoothing
local notation "SI" => P038Geometry.originalPhysicalSourceInverse x d n S hS hAb pos anchor hn w.Q hR
local notation "T" => P038Geometry.originalPhysicalTarget x d n S hS hAb pos anchor hn w.Q hR

open P043NativeChannelCores
attribute [local instance] P043OriginalCompletionInstances.nativeSourceComplete
  P043OriginalCompletionInstances.nativeTargetComplete
local notation "F0" => (fun j => NativeOrdered 4 0 ((F) j))
local notation "F1" => (fun j => NativeOrdered 4 1 ((F) j))
local notation "F2" => (fun j => NativeAlternating 4 2 ((F) j))
local notation "FT" => (fun j => (F0) j × (F2) j)
local notation "RT" => _root_.P038.NativeProductTransport.transport (A) F0 F2
  (R₀).toNativeLinearTransport (R₂).toNativeLinearTransport

local notation "Sys" => (F1)
local notation "Transport" => ((N).D29.tensor.ordered 1).toNativeLinearTransport
local notation "lft" => (SI)
local notation "raw" => P038Geometry.originalPhysicalSource x d n S hS hAb pos anchor hn w.Q hR

theorem src_zero (i : (A).Chart) (z : Plane) (hz : z ∈ (A).domain i) (v : Fibre) :
    srcWeight x d n S hS hAb pos anchor hn w hR i 0 z v = v := by
  have hl : GG29Construction.TransportLaws (A) w.Q.D7.laws (Sys) (Transport) := by
    k036_done (N).D29.tensor.ordered_laws 1
  have h := P038Geometry.originalPhysicalSource_source_inverse
    x d n S hS hAb pos anchor hn w.Q hR i
  k036_bind (deckMatrix_zero (A) w.Q.D7.laws (Sys) (Transport) i ((lft) i) ((raw) i))
    from_slots [hl,h,z,hz,v]

open P038TargetLocalized
local notation "SysT" => (FT)
local notation "TransportT" => reconstructionTransport x d n S hS hAb pos anchor hn w.Q hR
local notation "lftT" => reconstructionInverse x d n S hS hAb pos anchor hn w.Q hR
local notation "rawT" => (fun (j : (A).Chart) (z : E4) => ((T) j z).comp
  (P053.DeckReconstruction.pairRead (A) (F) j))

theorem tgt_zero (i : (A).Chart) (z : Plane) (hz : z ∈ (A).domain i) (v : Fibre) :
    tgtWeight x d n S hS hAb pos anchor hn w hR i 0 z v = v := by
  have hl := reconstructionTransportLaws x d n S hS hAb pos anchor hn w.Q hR
  have h (y : (A).Model) (hy : y ∈ (A).domain i) (u : Fibre) :
      (rawT) i y ((lftT) i y u) = u := by
    k036_done P038Geometry.originalPhysicalTarget_target_inverse
      x d n S hS hAb pos anchor hn w.Q hR i (⟨y,hy⟩ : ↥((A).domain i)) u
  k036_bind (deckMatrix_zero (A) w.Q.D7.laws (SysT) (TransportT) i ((lftT) i) ((rawT) i))
    from_slots [hl,h,z,hz,v]

#print axioms deckMatrix_zero
#print axioms src_zero
#print axioms tgt_zero
end Knot036.Chart
end
