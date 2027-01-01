import P043OriginalOutgoingCylinderLinear
import P043OriginalOutgoingTensorSigned
import P043NativeLocalTensorSigned
import P043RotationRankOneCore

/-! The whole smooth outgoing cylinder core has the actual finite signed
law, forced by its dense original physical readings. The rank-one term
therefore enters the original signed SOURCE core by an actual linear map. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
set_option maxRecDepth 8192
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingCylinderCore
open Geometry.GG41Product
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapFilledHausdorff
open Geometry.GG26CanonicalFibre Geometry.GG41Original
open P037OriginalFlat P037NativeAtlas P037SameWitness P037ActualNative P037ActualProductDeck
open P043RotationNativeCoordinates P039FlatSignedSource
open P043OriginalOutgoingCylinderTensor P043NativeLocalTensorDescent
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (hPositive : ASDNormalConventions.PositiveNormalConvention S)
  (anchor : Circle) (hn : 0<n) (w : Paired x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor)
local notation "Y" => OutgoingBoundary x d n
local instance : T2Space Y := by
  letI := capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space
local instance : ChartedSpace BoundaryCoord Y := outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local notation "J" => OutgoingNativeProductModel
local notation "C" => P043OutgoingCylinderAtlas.oldCharts x d n hn
local notation "cv" => P043OutgoingCylinderAtlas.oldCharts_cover x d n hn
local notation "O" => P043OriginalOutgoingCylinderLocal.known x d n
local notation "F" => outgoingCylinderFiniteDiffeomorph x d n hn
local notation "V0" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V0 := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V0 := P043InitialFibreInstances.inner x d S hS hAb anchor

theorem known_deck (k : ZMod n) : MapsTo (F k) O O := by
  intro p hp
  rcases hp with hlo|hreg
  · left
    change (F k p).2<2
    rwa [outgoingCylinderFinite_clock]
  · right
    change (F k p).1.val.2∉Set.range d.representative
    rw [outgoingCylinder_action,P043OriginalOutgoingActiveDeck.boundary_value]
    exact hreg

theorem core_signed {r : ℕ}
    (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) r)
    (s : OriginalCore S r R) :
    OrderedSigned x d S hS hAb anchor D26 J C cv F
      (core x d n S hS hAb hPositive anchor hn w R s) := by
  intro k i j z hz v
  exact family_equivariant J C (tensor x d n S hS hAb anchor R s hn w.B) O
    (localData x d n S hS hAb hPositive anchor hn w R s)
    (chart_dense x d n S hS anchor hn w) F
    (fun k=>(signedTransport x d S hS hAb anchor D26 k).toContinuousLinearMap)
    (known_deck x d n hn)
    (fun k p _ v=>P043OriginalOutgoingTensorSigned.tensor_signed
      x d n S hS hAb hPositive anchor hn D26 R s w.B k p v) k i j z hz v

variable (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 1)

def signedCore (s : OriginalCore S 1 R) : SignedCore x d S hS hAb anchor D26 J C cv F :=
  P043RotationRankOneCore.signed x d S hS hAb anchor D26 J C cv F
    (core x d n S hS hAb hPositive anchor hn w R s)
    (core_signed x d n S hS hAb hPositive anchor hn w D26 R s)

theorem signedCore_read (s : OriginalCore S 1 R) :
    signedInclusion x d S hS hAb anchor D26 J C cv F
      (signedCore x d n S hS hAb hPositive anchor hn w D26 R s)=
    core x d n S hS hAb hPositive anchor hn w R s :=
  P043RotationRankOneCore.signed_read x d S hS hAb anchor D26 J C cv F _ _

private theorem inclusion_injective :
    Injective (signedInclusion x d S hS hAb anchor D26 J C cv F) := by
  intro s t h
  apply Subtype.ext
  apply NativeCompactCore.ext
  intro i z
  apply ContinuousAlternatingMap.ext
  intro v
  exact congrArg (fun a=>a.val i z v) h

def signedLinear : OriginalCore S 1 R→ₗ[ℝ]SignedCore x d S hS hAb anchor D26 J C cv F :=
  P043LinearMapOfRead.linear (𝕜:=ℝ)
    (fun (u : SignedCore x d S hS hAb anchor D26 J C cv F) (_ : PUnit.{1}) =>
      signedInclusion x d S hS hAb anchor D26 J C cv F u)
    (fun u v h => inclusion_injective x d n S hS hAb anchor hn D26 (h PUnit.unit))
    (fun u v _ => (signedInclusion x d S hS hAb anchor D26 J C cv F).map_add u v)
    (fun c u _ => (signedInclusion x d S hS hAb anchor D26 J C cv F).map_smul c u)
    (signedCore x d n S hS hAb hPositive anchor hn w D26 R)
    (fun s _ => linear x d n S hS hAb hPositive anchor hn w R s)
    (fun s _ => signedCore_read x d n S hS hAb hPositive anchor hn w D26 R s)
    (fun s t _ => (linear x d n S hS hAb hPositive anchor hn w R).map_add s t)
    (fun c s _ => (linear x d n S hS hAb hPositive anchor hn w R).map_smul c s)

#print axioms core_signed
#print axioms signedLinear
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingCylinderCore
