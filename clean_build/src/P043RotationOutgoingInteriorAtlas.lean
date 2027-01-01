import P037OutgoingNativeCapArrow
import P053N12NativeCoverCore
import P043InitialFibreInstances

/-! The original normalized outgoing parameters form a genuine native cap
interior cover, including the ramification divisor. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 220000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingInterior
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceOpenCollarGluing
open SourceCapFilledHausdorff
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG02 Geometry.GG02.Outgoing809 Geometry.GG02.OriginalWeight809
open Geometry.GG02.Reentry983 Geometry.GG02.NormalizedFamily809
open Geometry.GG40OutgoingAuxiliary GG40OutgoingAuxiliary
open P037NativeCapArrows P037OutgoingOriginalCap P043RotationNativeCoordinates
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
local instance : TopologicalSpace (SourceActualTwoCapGluing001.ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "K" => modelWithCornersEuclideanHalfSpace 4
local notation "U" => nativeAuxCapInterior x d n
local instance : T2Space (CapFilledCarrier x d n) := capFilled_t2Space x d n
local instance : ChartedSpace (EuclideanHalfSpace 4) (CapFilledCarrier x d n) :=
  capFilledChartedSpace x d n (NeZero.pos n)
local instance : IsManifold K ∞ (CapFilledCarrier x d n) :=
  capFilledIsManifold x d n (NeZero.pos n)

def charts (q : actual962FullPiece x d n) : PartialDiffeomorph K (𝓡 4) U E4 ∞ :=
  (outgoingParameter x d n hn S q).symm

theorem charts_target (q : actual962FullPiece x d n) :
    (charts x d n hn S q).target=(outgoing809NormalizedChart x d n S hn q).domain :=
  outgoingParameter_source x d n hn S q

theorem charts_cover (p : U) : ∃q,p∈(charts x d n hn S q).source := by
  let q : actual962FullPiece x d n := p
  have hz := normalizedCenter_mem x d n hn S q
  have he : outgoingParameter x d n hn S q (normalizedCenter x d n hn S q)=p :=
    (outgoingParameter_point x d n hn S q _ hz).trans
      (normalizedPoint_at_center x d n hn S q)
  refine ⟨q,?_⟩
  rw [←he]
  exact (outgoingParameter x d n hn S q).map_source
    (by rwa [outgoingParameter_source])

theorem parameter_projection (q : actual962FullPiece x d n) (z : E4)
    (hz : z∈(outgoing809NormalizedChart x d n S hn q).domain) :
    (outgoing809NormalizedChart x d n S hn q).projection z=
      Geometry.GP942.Rescue809.outgoingInclusion x d S.completion
        (outgoingNativeInteriorToPhysical x d n (outgoingParameter x d n hn S q z)) := by
  rw [normalizedPoint_original_projection x d n hn S q z hz,
    outgoingParameter_point x d n hn S q z hz]
  rfl

variable (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (anchor : Circle)

abbrev Core (r : ℕ) := OrderedCore x d S hS hAb anchor K
  (charts x d n hn S) (charts_cover x d n hn S) r

#print axioms charts_cover
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingInterior
