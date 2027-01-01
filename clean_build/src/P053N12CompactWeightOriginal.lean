import P053N12CompactWeightSmooth
import P053N12OriginalEndRate
/-! Exact original/core/cap readbacks of the new compact same-Q weight. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
open Set Function Filter Topology Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CompactWeight
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualCapAttachment
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.P043OriginalWeight
open GG39bOriginalNative
open Geometry.GG41Original

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) [NeZero n]
  (hS : S.GeometryConditions) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)
  {reducible : Bool→Prop} {delta : Bool→ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas reducible delta S.weight) (mu : Bool→ℝ)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

def originalCompactWeight : NativePositiveWeights.BaseWeight B.D.native :=
  weight x d n S hn anchor B hphi hS (effectiveRate (reducible:=reducible) (delta:=delta)) mu


#print axioms originalCompactWeight
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CompactWeight
