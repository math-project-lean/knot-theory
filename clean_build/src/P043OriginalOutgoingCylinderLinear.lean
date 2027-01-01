import P043OriginalOutgoingCylinderCore
import P043OriginalOutgoingTensorLinearity
import P043NativeCoreDenseExt
import P043RotationNativeSourceLinearity
import P043LinearMapOfRead

/-! The full actual outgoing cylinder term is a linear map. The original
dense physical reading fixes the chosen full-axis extension uniquely. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 380000
set_option maxRecDepth 8192
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingCylinderCore
open Geometry.GG41Product
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity SourceCapFilledHausdorff
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG26CanonicalFibre Geometry.GG41Original
open P037OriginalFlat P037NativeAtlas P037SameWitness P043RotationNativeCoordinates
open P043OriginalOutgoingCylinderTensor P043NativeLocalTensorDescent
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (hPositive : ASDNormalConventions.PositiveNormalConvention S)
  (anchor : Circle) (hn : 0<n) (w : Paired x d n S hn anchor)
local notation "Y" => OutgoingBoundary x d n
local instance : T2Space Y := by
  letI := capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space
local instance : ChartedSpace BoundaryCoord Y := outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local notation "J" => OutgoingNativeProductModel
local notation "C" => P043OutgoingCylinderAtlas.oldCharts x d n hn
local notation "cv" => P043OutgoingCylinderAtlas.oldCharts_cover x d n hn
local notation "O" => P043OriginalOutgoingCylinderLocal.known x d n
local notation "V0" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V0 := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V0 := P043InitialFibreInstances.inner x d S hS hAb anchor
variable {r : ℕ}
  (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) r)

theorem core_tangent (s : OriginalCore S r R) (p : OutgoingCylinder x d n) (hp : p∈O) :
    tangent x d S hS hAb anchor J C cv (core x d n S hS hAb hPositive anchor hn w R s) p=
      tensor x d n S hS hAb anchor R s hn w.B p := by
  apply ContinuousMultilinearMap.ext
  exact core_tangent_read x d n S hS hAb hPositive anchor hn w R s p hp

def linear : OriginalCore S r R→ₗ[ℝ]OrderedCore x d S hS hAb anchor J C cv r :=
  P043LinearMapOfRead.linear (𝕜:=ℝ)
    (fun (u : OrderedCore x d S hS hAb anchor J C cv r) (p : O)=>
      tangent x d S hS hAb anchor J C cv u p.val)
    (fun u v h=>P043NativeLocalTensorCore.core_ext_on_tangent
      x d S hS hAb anchor J C cv O (chart_dense x d n S hS anchor hn w)
      u v (fun p hp=>h ⟨p,hp⟩))
    (fun u v p=>P043RotationNativeSourceLinearity.tangent_add
      x d S hS hAb anchor J C cv u v p.val)
    (fun c u p=>P043RotationNativeSourceLinearity.tangent_smul
      x d S hS hAb anchor J C cv c u p.val)
    (core x d n S hS hAb hPositive anchor hn w R)
    (fun s p=>tensor x d n S hS hAb anchor R s hn w.B p.val)
    (fun s p=>core_tangent x d n S hS hAb hPositive anchor hn w R s p.val p.property)
    (fun s t p=>tensor_add x d n S hS hAb anchor R hn w.B s t p.val)
    (fun c s p=>tensor_smul x d n S hS hAb anchor R hn w.B c s p.val)

#print axioms linear
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingCylinderCore
