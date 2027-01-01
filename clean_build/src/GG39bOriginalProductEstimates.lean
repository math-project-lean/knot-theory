import GG39bOriginalNativeProductFunctions
import GG39bStepProductEstimates

/-! Actual original-A incoming/outgoing tails in the unchanged finite native
boundary charts. The constants include the native compact transition band,
all integer translates and the strictly larger guards. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1800000
open Set Function Filter Topology
open scoped ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bOriginalEstimates
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 PositiveWeightSupply
open Geometry.GG41Original Geometry.GG41Product
open GG39bOriginalNative GG39bOriginalNativeProduct GG39bOriginalTails GG39bOriginalWhole GG39bFixedGrid
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)

def incomingScalar (g : Bool) (i : IncomingChartIndex) (k : ℤ) : IncomingBoundary×ℝ→ℝ :=
  GG39bStepProduct.scalar (𝓡 3) (GG39bInvariantBoundary.incomingCover n hn)
    (incomingCutoff x d n S hn anchor B) g i k

def incomingDerivativeBound (g : Bool) (m : ℕ) : ℝ :=
  GG39bStepProduct.derivativeBound (𝓡 3) incomingFixedBoundaryChart GG39bActualBoundary.incomingCover
    (GG39bInvariantBoundary.incomingCover n hn) (incomingCutoff x d n S hn anchor B) g m

theorem incoming_smooth (g : Bool) (i : IncomingChartIndex) (k : ℤ) :
    ContMDiff ((𝓡 3).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (incomingScalar x d n S hn anchor B g i k) :=
  GG39bStepProduct.scalar_smooth _ _ _ (incomingCutoff_smooth x d n S hn anchor B) g i k

theorem incoming_finite_bound (g : Bool) (m j : ℕ) (hj : j≤m)
    (i v : IncomingChartIndex) (k : ℤ) (q : Model)
    (hq : q.1∈(incomingFixedBoundaryChart i).target)
    (hy : (incomingFixedBoundaryChart i).symm q.1∈tsupport (GG39bActualBoundary.incomingCover.scalar i)) :
    ‖iteratedFDeriv ℝ j (fun z=>incomingScalar x d n S hn anchor B g v k ((incomingFixedBoundaryChart i).symm z.1,z.2)) q‖≤
      incomingDerivativeBound x d n S hn anchor B g m :=
  GG39bStepProduct.native_bound (𝓡 3) incomingFixedBoundaryChart GG39bActualBoundary.incomingCover
    (GG39bInvariantBoundary.incomingCover n hn) (incomingCutoff x d n S hn anchor B)
    (incomingCutoff_smooth x d n S hn anchor B) (fun i=>(incomingFixedBoundaryChart_native_smooth i).2)
    (sameBandLevels x d n S hn anchor B).low (sameBandLevels x d n S hn anchor B).high
    (incomingCutoff_low x d n S hn anchor B) (incomingCutoff_high x d n S hn anchor B)
    g m j hj i v k q hq hy

theorem incoming_scalar_readback (i : IncomingChartIndex) (k : ℤ)
    (p : IncomingBoundary×Completion.PositiveTime) : incomingScalar x d n S hn anchor B false i k (p.1,p.2.val)=
      tailScalar x d n S hn anchor B (.inl i) k (GG39bOriginalEnds.incomingPosting x d n p) := by
  rw [incoming_tail_readback]
  change (GG39bPhase.tail (incomingCutoff x d n S hn anchor B (p.1,p.2.val))*
    (GG39bInvariantBoundary.incomingCover n hn).scalar i p.1)*translated (k:ℝ) p.2.val=_
  rw [incomingCutoff_exact]
  exact mul_assoc _ _ _

theorem incoming_guard_readback (i : IncomingChartIndex) (k : ℤ)
    (p : IncomingBoundary×Completion.PositiveTime) : incomingScalar x d n S hn anchor B true i k (p.1,p.2.val)=
      tailLargerGuard x d n S hn anchor B (.inl i) k (GG39bOriginalEnds.incomingPosting x d n p) := by
  change (GG39bPhase.tailGuard (incomingCutoff x d n S hn anchor B (p.1,p.2.val))*
    (GG39bInvariantBoundary.incomingCover n hn).guard i p.1)*translatedGuard (k:ℝ) p.2.val=
      sideGuard x d n S hn anchor B (GG39bCoarseBoundary.incoming n hn) false i
        (GG39bOriginalEnds.incomingPosting x d n p)*translatedGuard (k:ℝ)
          (actualAttachedTime d.disk (GG39bOriginalEnds.incomingPosting x d n p))
  rw [incomingCutoff_exact,GG39bOriginalEnds.incoming_clock]
  unfold GG39bOriginalEnds.incomingPosting
  rw [sideGuard_on_posting,GG39bCoarseBoundary.incoming_guard_readback]
  rfl

variable [NeZero n]
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) := outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local instance : CompactSpace (OutgoingBoundary x d n) := GG39bActualBoundary.outgoingCompact x d n (NeZero.pos n)

def outgoingScalar (g : Bool) (i : OutgoingChartIndex x d n hn) (k : ℤ) : OutgoingBoundary x d n×ℝ→ℝ :=
  GG39bStepProduct.scalar 𝓘(ℝ,BoundaryCoord) (GG39bInvariantBoundary.outgoingCover x d n hn)
    (outgoingCutoff x d n S hn anchor B) g i k

def outgoingDerivativeBound (g : Bool) (m : ℕ) : ℝ :=
  GG39bStepProduct.derivativeBound 𝓘(ℝ,BoundaryCoord) (outgoingFixedBoundaryChart x d n hn)
    (GG39bActualBoundary.outgoingCover x d n hn) (GG39bInvariantBoundary.outgoingCover x d n hn)
    (outgoingCutoff x d n S hn anchor B) g m

theorem outgoing_smooth (hS : S.GeometryConditions) (g : Bool) (i : OutgoingChartIndex x d n hn) (k : ℤ) :
    ContMDiff OutgoingNativeProductModel 𝓘(ℝ) ∞ (outgoingScalar x d n S hn anchor B g i k) :=
  GG39bStepProduct.scalar_smooth _ _ _ (outgoingCutoff_smooth x d n S hn anchor B hS) g i k

theorem outgoing_finite_bound (hS : S.GeometryConditions) (g : Bool) (m j : ℕ) (hj : j≤m)
    (i v : OutgoingChartIndex x d n hn) (k : ℤ) (q : Model)
    (hq : q.1∈(outgoingFixedBoundaryChart x d n hn i).target)
    (hy : (outgoingFixedBoundaryChart x d n hn i).symm q.1∈tsupport ((GG39bActualBoundary.outgoingCover x d n hn).scalar i)) :
    ‖iteratedFDeriv ℝ j (fun z=>outgoingScalar x d n S hn anchor B g v k ((outgoingFixedBoundaryChart x d n hn i).symm z.1,z.2)) q‖≤
      outgoingDerivativeBound x d n S hn anchor B g m :=
  GG39bStepProduct.native_bound 𝓘(ℝ,BoundaryCoord) (outgoingFixedBoundaryChart x d n hn)
    (GG39bActualBoundary.outgoingCover x d n hn) (GG39bInvariantBoundary.outgoingCover x d n hn)
    (outgoingCutoff x d n S hn anchor B) (outgoingCutoff_smooth x d n S hn anchor B hS)
    (fun i=>(outgoingFixedBoundaryChart_native_smooth x d n hn i).2)
    (sameBandLevels x d n S hn anchor B).low (sameBandLevels x d n S hn anchor B).high
    (outgoingCutoff_low x d n S hn anchor B) (outgoingCutoff_high x d n S hn anchor B)
    g m j hj i v k q hq hy

theorem outgoing_scalar_readback (i : OutgoingChartIndex x d n hn) (k : ℤ)
    (p : OutgoingBoundary x d n×Completion.PositiveTime) : outgoingScalar x d n S hn anchor B false i k (p.1,p.2.val)=
      tailScalar x d n S hn anchor B (.inr i) k (GG39bOriginalEnds.outgoingPosting x d n p) := by
  rw [outgoing_tail_readback]
  change (GG39bPhase.tail (outgoingCutoff x d n S hn anchor B (p.1,p.2.val))*
    (GG39bInvariantBoundary.outgoingCover x d n hn).scalar i p.1)*translated (k:ℝ) p.2.val=_
  rw [outgoingCutoff_exact]
  exact mul_assoc _ _ _

theorem outgoing_guard_readback (i : OutgoingChartIndex x d n hn) (k : ℤ)
    (p : OutgoingBoundary x d n×Completion.PositiveTime) : outgoingScalar x d n S hn anchor B true i k (p.1,p.2.val)=
      tailLargerGuard x d n S hn anchor B (.inr i) k (GG39bOriginalEnds.outgoingPosting x d n p) := by
  change (GG39bPhase.tailGuard (outgoingCutoff x d n S hn anchor B (p.1,p.2.val))*
    (GG39bInvariantBoundary.outgoingCover x d n hn).guard i p.1)*translatedGuard (k:ℝ) p.2.val=
      sideGuard x d n S hn anchor B (GG39bCoarseBoundary.outgoing n hn x d) true i
        (GG39bOriginalEnds.outgoingPosting x d n p)*translatedGuard (k:ℝ)
          (actualAttachedTime d.disk (GG39bOriginalEnds.outgoingPosting x d n p))
  rw [outgoingCutoff_exact,GG39bOriginalEnds.outgoing_clock]
  unfold GG39bOriginalEnds.outgoingPosting
  rw [sideGuard_on_posting,GG39bCoarseBoundary.outgoing_guard_readback]
  rfl

#print axioms incoming_finite_bound
#print axioms outgoing_finite_bound
#print axioms outgoing_guard_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bOriginalEstimates
