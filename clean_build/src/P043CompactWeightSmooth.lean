import P053N12CompactWeightSmooth

import P043N01NativeWeightBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Smoothness of the actual logarithmic blend. Each zero extension is
proved locally: its support lies in its original open piece, where it is a
product of genuine native smooth scalars. Outside that support it is locally
zero. The original finite chart-lift theorem then gives the unchanged same-Q
atlas. No smoothness of either coarse branched projection is asserted. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 300000
open Set Function Filter Topology Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CompactWeight
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualCapAttachment
open KnotHolonomy.P043OriginalWeight
open Geometry.GG02.NormalizedFamily809 Geometry.GG02.OriginalFrame809 Geometry.GG02.Reentry983
open Geometry.GG02.Reentry984 Geometry.GG02.Reentry996
open GG39bOriginalNative GG39bOriginalNativeLaws

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)
  {reducible : Bool → Prop} {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas reducible delta S.weight)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion

variable [NeZero n] (hS : S.GeometryConditions) (rates mu : Bool → ℝ)
theorem value_continuous : Continuous (value x d n S hn anchor B hphi hS rates mu) :=
  P043N01.native_weight_continuous B.D.native
    (weight x d n S hn anchor B hphi hS rates mu)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CompactWeight
