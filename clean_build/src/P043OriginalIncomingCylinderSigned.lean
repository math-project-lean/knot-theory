import P043OriginalIncomingCylinderLinear
import P043OriginalIncomingTensorSigned
import P043NativeLocalTensorSigned
import P043RotationRankOneCore

/-! The actual full incoming A-column satisfies the same signed law on
every native chart, including its axis, by the proved dense extension. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingCylinderCore
open KnotHolonomy.ContractRevision20261109.SourceActualCapSphereRegularity (SphereTimeModel)
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG26CanonicalFibre Geometry.GG41Original
open P037OriginalFlat P037NativeAtlas P037SameWitness P037ActualNative P037ActualProductDeck
open P043RotationNativeCoordinates P043OriginalIncomingCylinderTensor P043NativeLocalTensorDescent
open P039FlatSignedSource (SignedCore signedInclusion)
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingBallNative001 (incomingNativeSphereMap)
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (tau : capAttachmentTimeOpen x d) (hn : 0<n) (w : Paired x d n S hn anchor)
  (pos : PositiveNormalConvention S) (D26 : GG26Data x d S hS hAb anchor)
local notation "J" => SphereTimeModel
local notation "C" => P043IncomingCylinderAtlas.oldCharts
local notation "cv" => P043IncomingCylinderAtlas.oldCharts_cover
local notation "O" => P043OriginalIncomingCylinderLocal.known x d n
local notation "base" => incomingCylinderFiniteDiffeomorph n
local notation "V0" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V0 := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V0 := P043InitialFibreInstances.inner x d S hS hAb anchor

theorem known_deck (k : ZMod n) : MapsTo (base k) O O := by
  intro p hp
  rcases hp with hp|hp
  · apply Or.inl
    change (base k p).2 < 2
    rw [incomingCylinder_action]
    exact hp
  · apply Or.inr
    change incomingNativeSphereMap n (base k p).1∉_ 
    rw [incomingCylinder_action,P043PhysicalCylinderProjection.Incoming.boundary_projection_deck]
    exact hp

section Ordered
variable {r : ℕ}
  (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) r)
  (s : OriginalCore S r R)

include pos in
theorem core_signed :
    OrderedSigned x d S hS hAb anchor D26 J C cv base
      (core x d n S hS hAb anchor hR tau hn w R s) := by
  intro k i j z hz v
  exact family_equivariant J C
    (tensor x d n S hS hAb anchor hR tau R s hn w.B) O
    (localData x d n S hS hAb anchor hR tau hn w R s)
    (chart_dense x d n S hS anchor hn w) base
    (fun k => (signedTransport x d S hS hAb anchor D26 k).toContinuousLinearMap)
    (known_deck x d n)
    (fun k p _ v=>P043OriginalIncomingTensorSigned.tensor_signed
      x d n S hS hAb anchor hR pos D26 tau R s hn w.B k p v)
    k i j z hz v


end Ordered
variable (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 1)

def signedCore (s : OriginalCore S 1 R) : SignedCore x d S hS hAb anchor D26 J C cv base :=
  P043RotationRankOneCore.signed x d S hS hAb anchor D26 J C cv base
    (core x d n S hS hAb anchor hR tau hn w R s)
    (core_signed x d n S hS hAb anchor hR tau hn w pos D26 R s)

theorem signedCore_read (s : OriginalCore S 1 R) :
    signedInclusion x d S hS hAb anchor D26 J C cv base
      (signedCore x d n S hS hAb anchor hR tau hn w pos D26 R s)=
      core x d n S hS hAb anchor hR tau hn w R s :=
  P043RotationRankOneCore.signed_read x d S hS hAb anchor D26 J C cv base _ _

private theorem inclusion_injective :
    Injective (signedInclusion x d S hS hAb anchor D26 J C cv base) := by
  intro s t h
  apply Subtype.ext
  apply NativeCompactCore.ext
  intro i z
  apply ContinuousAlternatingMap.ext
  intro v
  exact congrArg (fun a=>a.val i z v) h

def signedLinear : OriginalCore S 1 R→ₗ[ℝ]SignedCore x d S hS hAb anchor D26 J C cv base :=
  P043LinearMapOfRead.linear (𝕜:=ℝ)
    (fun (u : SignedCore x d S hS hAb anchor D26 J C cv base) (_ : PUnit.{1}) =>
      signedInclusion x d S hS hAb anchor D26 J C cv base u)
    (fun u v h => inclusion_injective x d n S hS hAb anchor D26 (h PUnit.unit))
    (fun u v _ => (signedInclusion x d S hS hAb anchor D26 J C cv base).map_add u v)
    (fun c u _ => (signedInclusion x d S hS hAb anchor D26 J C cv base).map_smul c u)
    (signedCore x d n S hS hAb anchor hR tau hn w pos D26 R)
    (fun s _ => linear x d n S hS hAb anchor hR tau hn w R s)
    (fun s _ => signedCore_read x d n S hS hAb anchor hR tau hn w pos D26 R s)
    (fun s t _ => (linear x d n S hS hAb anchor hR tau hn w R).map_add s t)
    (fun c s _ => (linear x d n S hS hAb anchor hR tau hn w R).map_smul c s)

#print axioms core_signed
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingCylinderCore
