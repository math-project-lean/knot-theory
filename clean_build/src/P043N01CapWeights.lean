import P053N12OriginalN01CapWeights

import P039ActualCapChannel

/-! N01 constructs the two weights on the literal P039 caps by a compact
positive multiplier.  Every geometric/channel field is the original one.
The common collar is exactly the retained profile; the independent actual
outward rate and original finite deck action are preserved. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 300000
open Set Function Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043N01CapWeights
open NativePositiveWeights P037OriginalFlat P037ActualNative P037NativeAtlas P043N01
open P037IncomingAuxiliary P037IncomingGeometry P037IncomingShort P037Postings
open Geometry Geometry.GG26CanonicalFibre Geometry.GG17 Geometry.GG41Original Geometry.GG41Product
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary P036OriginalTargetDensity
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualIncomingUnknotCollar001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)

namespace Incoming
local notation "f" => shortTailPosting x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "U" => shortTime B.gamma
local notation "A" => P037IncomingOriented.nativeAtlas x d B.gamma B.gamma_pos B.gamma_lt_width.le

/-- Direct original P039 channel call with only its newly constructed N01
weight replaced; all genuine native geometric fields are definitionally reused. -/
def channel (delta mu : ℝ) : OriginalNativeAnalyticChannel :=
  { P039ActualCapChannel.Incoming.channel x d n hn S hS hAb anchor B mu with
    weight := weight x d n hn S anchor B delta mu }

theorem channel_atlas (delta mu : ℝ) :
    (channel x d n hn S hS hAb anchor B delta mu).atlas=
      (P039ActualCapChannel.Incoming.channel x d n hn S hS hAb anchor B mu).atlas := rfl

theorem channel_measure (delta mu : ℝ) :
    (channel x d n hn S hS hAb anchor B delta mu).measure=
      (P039ActualCapChannel.Incoming.channel x d n hn S hS hAb anchor B mu).measure := rfl

end Incoming

namespace Outgoing
local instance : T2Space (ActualOutgoingAuxiliaryNativeCap x d n hn) :=
  outgoingNativeAuxiliary_hausdorff x d n hn
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local instance : CompactSpace (OutgoingBoundary x d n) :=
  GG39bActualBoundary.outgoingCompact x d n (NeZero.pos n)
local notation "f" => outgoingTailPosting x d n hn S anchor B hS
local notation "U" => gg40SignedTailTime B.gamma
local notation "A" => P037OutgoingOriented.nativeAtlas x d n hn S anchor B hS

def channel (delta mu : ℝ) : OriginalNativeAnalyticChannel :=
  { P039ActualCapChannel.Outgoing.channel x d n hn S hS hAb anchor B mu with
    weight := weight x d n hn S hS anchor B delta mu }

theorem channel_atlas (delta mu : ℝ) :
    (channel x d n hn S hS hAb anchor B delta mu).atlas=
      (P039ActualCapChannel.Outgoing.channel x d n hn S hS hAb anchor B mu).atlas := rfl

theorem channel_measure (delta mu : ℝ) :
    (channel x d n hn S hS hAb anchor B delta mu).measure=
      (P039ActualCapChannel.Outgoing.channel x d n hn S hS hAb anchor B mu).measure := rfl

end Outgoing
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043N01CapWeights
