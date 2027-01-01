import P053E29OriginalOutgoingPhysicalAtlas
import P053N12OriginalLocalQuotientWeight
import P053N12OriginalN01CapWeights
/-! The already constructed outgoing N01 scalar descends through the
literal original finite projection. No new scalar supplier is assumed. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 160000
set_option maxRecDepth 8192
open Set Function Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OutgoingPhysical
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary Geometry.GG25Canonical Geometry.GG41Original
open P037OriginalFlat P037ActualNative NativePositiveWeights
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor) (hS : S.GeometryConditions) [NeZero n]
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local notation "F" => outgoingCapFiniteDiffeomorph x d S hS anchor hn B
local notation "C" => charts x d n hn S anchor B hS
local notation "D" => coverData x d n hn S anchor B hS
local instance : T2Space N := outgoingNativeAuxiliary_hausdorff x d n hn

def weight (delta mu : ℝ) : BaseWeight (atlas x d n hn S anchor B hS) := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  exact P043LocalQuotientWeight.weight (𝓡 4) C F D
    (P043N01CapWeights.Outgoing.value x d n hn S hS anchor B delta mu)
    (P043N01CapWeights.Outgoing.value_positive x d n hn S hS anchor B delta mu)
    (P043N01CapWeights.Outgoing.value_smooth x d n hn S hS anchor B delta mu)
    (P043N01CapWeights.Outgoing.value_signed x d n hn S hS anchor B delta mu)

theorem weight_original_readback (delta mu : ℝ) (p : N) :
    (weight x d n hn S anchor B hS delta mu).val (outgoingNativeToPhysical x d n hn p)=
      P043N01CapWeights.Outgoing.value x d n hn S hS anchor B delta mu p := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  exact P043LocalQuotientWeight.weight_readback (𝓡 4) C F D
    (P043N01CapWeights.Outgoing.value x d n hn S hS anchor B delta mu)
    (P043N01CapWeights.Outgoing.value_positive x d n hn S hS anchor B delta mu)
    (P043N01CapWeights.Outgoing.value_smooth x d n hn S hS anchor B delta mu)
    (P043N01CapWeights.Outgoing.value_signed x d n hn S hS anchor B delta mu) p

#print axioms weight
#print axioms weight_original_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OutgoingPhysical
