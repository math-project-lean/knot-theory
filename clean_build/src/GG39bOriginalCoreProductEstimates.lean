import GG39bOriginalProductEstimates
import GG39bCompactProductEstimates

/-! Actual finite compact-core scalar and guard estimates on both true original
native product ends. The representative agrees with the actual source above
the fixed shared lower band endpoint, including the full branch axis. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 900000
open Set Function Filter Topology
open scoped ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bOriginalCoreProducts
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open Geometry.GG41Original Geometry.GG41Product
open GG39bOriginalNative GG39bOriginalNativeProduct
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)

def incomingDerivativeBound (m : ℕ) : ℝ :=
  GG39bCompactProduct.derivativeBound (𝓡 3) incomingFixedBoundaryChart GG39bActualBoundary.incomingCover
    (incomingCore x d n S hn anchor B) m

theorem incoming_finite_bound (m k : ℕ) (hk : k≤m) (j : IncomingChartIndex)
    (gi : Bool×GG39bOriginalPartition.Index x d n S hn B.D) (q : Model)
    (hq : q.1∈(incomingFixedBoundaryChart j).target)
    (hy : (incomingFixedBoundaryChart j).symm q.1∈tsupport (GG39bActualBoundary.incomingCover.scalar j)) :
    ‖iteratedFDeriv ℝ k (fun z=>incomingCore x d n S hn anchor B gi ((incomingFixedBoundaryChart j).symm z.1,z.2)) q‖≤
      incomingDerivativeBound x d n S hn anchor B m :=
  GG39bCompactProduct.native_bound (𝓡 3) incomingFixedBoundaryChart GG39bActualBoundary.incomingCover
    (incomingCore x d n S hn anchor B) (incomingCore_smooth x d n S hn anchor B)
    (fun j=>(incomingFixedBoundaryChart_native_smooth j).2) (2+B.gamma/6)
    (sameBandLevels x d n S hn anchor B).high
    (incomingCore_low x d n S hn anchor B) (incomingCore_high x d n S hn anchor B)
    m k hk j gi q hq hy

variable [NeZero n]
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) := outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local instance : CompactSpace (OutgoingBoundary x d n) := GG39bActualBoundary.outgoingCompact x d n (NeZero.pos n)

def outgoingDerivativeBound (m : ℕ) : ℝ :=
  GG39bCompactProduct.derivativeBound 𝓘(ℝ,BoundaryCoord) (outgoingFixedBoundaryChart x d n hn)
    (GG39bActualBoundary.outgoingCover x d n hn) (outgoingCore x d n S hn anchor B) m

theorem outgoing_finite_bound (hS : S.GeometryConditions) (m k : ℕ) (hk : k≤m)
    (j : OutgoingChartIndex x d n hn) (gi : Bool×GG39bOriginalPartition.Index x d n S hn B.D) (q : Model)
    (hq : q.1∈(outgoingFixedBoundaryChart x d n hn j).target)
    (hy : (outgoingFixedBoundaryChart x d n hn j).symm q.1∈tsupport ((GG39bActualBoundary.outgoingCover x d n hn).scalar j)) :
    ‖iteratedFDeriv ℝ k (fun z=>outgoingCore x d n S hn anchor B gi ((outgoingFixedBoundaryChart x d n hn j).symm z.1,z.2)) q‖≤
      outgoingDerivativeBound x d n S hn anchor B m :=
  GG39bCompactProduct.native_bound 𝓘(ℝ,BoundaryCoord) (outgoingFixedBoundaryChart x d n hn)
    (GG39bActualBoundary.outgoingCover x d n hn) (outgoingCore x d n S hn anchor B)
    (outgoingCore_smooth x d n S hn anchor B hS)
    (fun j=>(outgoingFixedBoundaryChart_native_smooth x d n hn j).2) (2+B.gamma/6)
    (sameBandLevels x d n S hn anchor B).high
    (outgoingCore_low x d n S hn anchor B) (outgoingCore_high x d n S hn anchor B)
    m k hk j gi q hq hy

#print axioms incoming_finite_bound
#print axioms outgoing_finite_bound
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bOriginalCoreProducts
