import GG39bContinuousSquare

/-! The true finite orbit quotient of each fixed native boundary partition.
No ordinary smoothness of the branched coarse projection is assumed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1500000
open Set Function Filter Topology
open scoped ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bCoarseBoundary
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualIncomingBallNative001
open Geometry.GG41Original GG39bActualDeck GG39bInvariantBoundary
open GG39bBoundaryDescent GG39bContinuousSquare
variable (n : ℕ) (hn : 0<n)

def incomingNative : Data IncomingChartIndex IncomingBoundary := ofSmooth (incomingCover n hn)
theorem incomingScalar_fibre (i : IncomingChartIndex) (p q : IncomingBoundary)
    (h : incomingNativeSphereMap n p=incomingNativeSphereMap n q) :
    (incomingNative n hn).scalar i p=(incomingNative n hn).scalar i q := by
  obtain ⟨k,hk⟩ := incomingProjection_fibre n hn p q h
  rw [←hk]
  apply invariant_iterate
  intro y
  exact GG39bFiniteOrbit.scalar_invariant _ n (incomingPositive_period n hn) _ i y

theorem incomingGuard_fibre (i : IncomingChartIndex) (p q : IncomingBoundary)
    (h : incomingNativeSphereMap n p=incomingNativeSphereMap n q) :
    (incomingNative n hn).guard i p=(incomingNative n hn).guard i q := by
  obtain ⟨k,hk⟩ := incomingProjection_fibre n hn p q h
  rw [←hk]
  apply invariant_iterate
  intro y
  exact GG39bFiniteOrbit.guard_invariant _ n (incomingPositive_period n hn) _ i y

def incomingQuotient : IsQuotientMap (incomingNativeSphereMap n) :=
  IsQuotientMap.of_surjective_continuous (incomingNativeSphereMap_surjective n hn) (incomingNativeSphereMap n).continuous

include hn in
theorem incomingOpen : IsOpenMap (incomingNativeSphereMap n) :=
  quotient_open_of_orbits _ (incomingQuotient n hn) (incomingPositive n) (incomingPositive_smooth n).continuous
    (incomingPositive_projection n hn) (incomingProjection_fibre n hn)

def incoming : Data IncomingChartIndex UnitS3 :=
  descendData (incomingNative n hn) (incomingNativeSphereMap n) (incomingQuotient n hn) (incomingOpen n hn)
    (incomingScalar_fibre n hn) (incomingGuard_fibre n hn)

theorem incoming_scalar_readback (i : IncomingChartIndex) (y : IncomingBoundary) :
    (incoming n hn).scalar i (incomingNativeSphereMap n y)=(incomingCover n hn).scalar i y :=
  descend_readback _ _ _ (incomingScalar_fibre n hn i) y

theorem incoming_guard_readback (i : IncomingChartIndex) (y : IncomingBoundary) :
    (incoming n hn).guard i (incomingNativeSphereMap n y)=(incomingCover n hn).guard i y :=
  descend_readback _ _ _ (incomingGuard_fibre n hn i) y

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
def outgoingNative : Data (OutgoingChartIndex x d n hn) (OutgoingBoundary x d n) := by
  letI := outgoingBoundaryChartedSpace x d n hn
  exact ofSmooth (outgoingCover x d n hn)

theorem outgoingScalar_fibre (i : OutgoingChartIndex x d n hn) (p q : OutgoingBoundary x d n)
    (h : outgoingProjection x d n p=outgoingProjection x d n q) :
    (outgoingNative n hn x d).scalar i p=(outgoingNative n hn x d).scalar i q := by
  letI := outgoingBoundaryChartedSpace x d n hn
  obtain ⟨k,hk⟩ := outgoingProjection_fibre x d n hn p q h
  rw [←hk]
  apply invariant_iterate
  intro y
  exact GG39bFiniteOrbit.scalar_invariant _ n (outgoingPositive_period x d n hn) _ i y

theorem outgoingGuard_fibre (i : OutgoingChartIndex x d n hn) (p q : OutgoingBoundary x d n)
    (h : outgoingProjection x d n p=outgoingProjection x d n q) :
    (outgoingNative n hn x d).guard i p=(outgoingNative n hn x d).guard i q := by
  letI := outgoingBoundaryChartedSpace x d n hn
  obtain ⟨k,hk⟩ := outgoingProjection_fibre x d n hn p q h
  rw [←hk]
  apply invariant_iterate
  intro y
  exact GG39bFiniteOrbit.guard_invariant _ n (outgoingPositive_period x d n hn) _ i y

include hn in
theorem outgoingOpen : IsOpenMap (outgoingProjection x d n) := by
  letI := outgoingBoundaryChartedSpace x d n hn
  exact quotient_open_of_orbits _ (outgoingProjection_quotient x d n hn) (outgoingPositive x d n hn)
    (outgoingPositive_smooth x d n hn).continuous (fun _ => rfl) (outgoingProjection_fibre x d n hn)

def outgoing : Data (OutgoingChartIndex x d n hn) UnitS3 :=
  descendData (outgoingNative n hn x d) (outgoingProjection x d n) (outgoingProjection_quotient x d n hn)
    (outgoingOpen n hn x d) (outgoingScalar_fibre n hn x d) (outgoingGuard_fibre n hn x d)

theorem outgoing_scalar_readback (i : OutgoingChartIndex x d n hn) (y : OutgoingBoundary x d n) :
    (outgoing n hn x d).scalar i y.val.2=(outgoingNative n hn x d).scalar i y :=
  descend_readback _ _ _ (outgoingScalar_fibre n hn x d i) y

theorem outgoing_guard_readback (i : OutgoingChartIndex x d n hn) (y : OutgoingBoundary x d n) :
    (outgoing n hn x d).guard i y.val.2=(outgoingNative n hn x d).guard i y :=
  descend_readback _ _ _ (outgoingGuard_fibre n hn x d i) y

#print axioms incoming
#print axioms outgoing
#print axioms incoming_scalar_readback
#print axioms outgoing_scalar_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bCoarseBoundary
