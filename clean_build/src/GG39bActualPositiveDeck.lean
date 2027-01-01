import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41
import GG39bFiniteOrbitPartition

/-! The positive generators are the original native actions. Their finite
periods are read from the actual old cap deck, not supplied as a new premise. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 2000000
open Set Function Topology Filter Metric
open scoped ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bActualDeck
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open Geometry.GG41 Geometry.GG41Original
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFullDiskTransition SourceCapFilledDeckPeriod
open KnotHolonomy.ContractRevision20261110
open SourceActualIncomingUnknotCollar001 SourceActualIncomingMetricDeck001
open SourceActualIncomingBallNative001

def incomingPositive (n : ℕ) : IncomingBoundary → IncomingBoundary :=
  incomingNativeSphereRotation (deckCircle n 1)

theorem incomingPositive_smooth (n : ℕ) : ContMDiff (𝓡 3) (𝓡 3) ∞ (incomingPositive n) :=
  incomingNativeSphereRotation_smooth _

def incomingSphereIntoBall (y : IncomingBoundary) : incomingCapBall :=
  ⟨(1/2 : ℝ) • y.val, by
    change dist ((1/2 : ℝ) • y.val) 0 < 1
    rw [dist_zero_right,norm_smul,mem_sphere_zero_iff_norm.mp y.property]
    norm_num⟩

theorem incomingSphereIntoBall_injective : Injective incomingSphereIntoBall := by
  intro y z h
  apply Subtype.ext
  have hv := congrArg Subtype.val h
  have hh := congrArg (fun v : E4 => (2 : ℝ) • v) hv
  change (2 : ℝ) • ((1/2 : ℝ) • y.val) = (2 : ℝ) • ((1/2 : ℝ) • z.val) at hh
  simpa only [smul_smul,show (2 : ℝ)*(1/2)=1 by norm_num,one_smul] using hh

theorem incomingSphereIntoBall_positive (n : ℕ) (y : IncomingBoundary) :
    incomingSphereIntoBall (incomingPositive n y) =
      incomingMetricDeck n 1 (incomingSphereIntoBall y) := by
  apply Subtype.ext
  change (1/2 : ℝ) • (incomingMetricRotationIsometry (deckCircle n 1) y.val) =
    incomingMetricRotationIsometry (deckCircle n 1) ((1/2 : ℝ) • y.val)
  exact (map_smul (incomingMetricRotationIsometry (deckCircle n 1)) (1/2 : ℝ) y.val).symm

theorem incomingSphereIntoBall_iterate (n j : ℕ) (y : IncomingBoundary) :
    incomingSphereIntoBall ((incomingPositive n)^[j] y) =
      (incomingMetricDeck n 1 : incomingCapBall → incomingCapBall)^[j]
        (incomingSphereIntoBall y) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',
      incomingSphereIntoBall_positive,ih]

theorem incomingPositive_period (n : ℕ) (hn : 0<n) (y : IncomingBoundary) :
    (incomingPositive n)^[n] y = y := by
  apply incomingSphereIntoBall_injective
  rw [incomingSphereIntoBall_iterate,incomingMetricDeck_period n hn]

theorem incomingPositive_projection (n : ℕ) (hn : 0<n) (y : IncomingBoundary) :
    incomingNativeSphereMap n (incomingPositive n y) = incomingNativeSphereMap n y := by
  apply Subtype.ext
  exact incomingNativeCover_original_deck n hn 1 y.val

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

def outgoingPositive : OutgoingBoundary x d n → OutgoingBoundary x d n :=
  GG25Canonical.originalFullBoundaryDeck x d n hn

theorem outgoingPositive_cap (y : OutgoingBoundary x d n) :
    (outgoingPositive x d n hn y).val.1 = capFilledPositiveDeck x d n y.val.1 := rfl

theorem outgoingPositive_base (y : OutgoingBoundary x d n) :
    (outgoingPositive x d n hn y).val.2 = y.val.2 := rfl

theorem outgoingPositive_iterate_cap (j : ℕ) (y : OutgoingBoundary x d n) :
    ((outgoingPositive x d n hn)^[j] y).val.1 =
      (capFilledPositiveDeck x d n)^[j] y.val.1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',outgoingPositive_cap,ih]

theorem outgoingPositive_iterate_base (j : ℕ) (y : OutgoingBoundary x d n) :
    ((outgoingPositive x d n hn)^[j] y).val.2 = y.val.2 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply',outgoingPositive_base,ih]

theorem outgoingPositive_period (y : OutgoingBoundary x d n) :
    (outgoingPositive x d n hn)^[n] y = y := by
  apply Subtype.ext
  apply Prod.ext
  · rw [outgoingPositive_iterate_cap,capFilledPositiveDeck_iterate_period]
  · exact outgoingPositive_iterate_base x d n hn n y

#print axioms incomingPositive_period
#print axioms incomingPositive_projection
#print axioms outgoingPositive_period
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bActualDeck
