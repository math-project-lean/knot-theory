import NeutralStrip036
import OX07OrdinaryDRReadback
import OX07NativeComparison
import OX07FirstIntegration
import KernelCount036
import RestoreCore036
import PointPDE036
import SmoothHarmonic036
import FlatTargetPosting036
import FlatPostedDerivative036
import RetainedLift
import FlatSourceMatch036
import FlatClosedSourceFrame036
import RetainedClosedIntegral
import RetainedEndIntegral
import PhysicalControls
import OriginalSamples
import RightCapTarget
import ReverseCapBound
import CapSamples
import RankTurn
import ClosedTargetFrame
import IncomingWeighted
import IncomingProjected
import OutgoingProjected
import OutgoingWeighted
import BothSlices
import AddedData
import FlatClosedTargetFrame036
import FlatBothSlices036
import CapTangentSquare
import OrdinaryProjected
import OutgoingCentre
import FlatSlots
import IncomingSlots
import OutgoingZone
import OutgoingSlots
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 3300000
set_option maxRecDepth 17000
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology CategoryTheory Convexity
open scoped Topology Simplicial ContDiff
namespace Knot036.Forms
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open OX07 SC24 SC22R1

variable {M : Type} [TopologicalSpace M] {N : NativeAtlasData M}
  {k : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def liftRead (a : InvariantForm N k) (i : N.Chart) (f : E → N.Model)
    (x : E) : E [⋀^Fin k]→L[ℝ] ℂ :=
  (a.coefficient i (f x)).compContinuousLinearMap (fderiv ℝ f x)

theorem lift_smooth (a : InvariantForm N k) (i : N.Chart) {U : Set E} (hu : IsOpen U)
    {f : E → N.Model} (hf : ContDiffOn ℝ ∞ f U) (hm : MapsTo f U (N.domain i)) :
    ContDiffOn ℝ ∞ (liftRead a i f) U :=
  SC01.contDiffOn_alternatingPullback ((a.smooth i).comp hf hm)
    (hf.fderiv_of_isOpen hu (by simp))

theorem d_open {U : Set E} (hu : IsOpen U) {x : E} (hx : x ∈ U)
    (w : E → E [⋀^Fin k]→L[ℝ] ℂ) : extDerivWithin w U x = extDeriv w x := by
  unfold extDerivWithin extDeriv
  rw [fderivWithin_of_isOpen hu hx]

theorem lift_closed (a : InvariantForm N k) (ha : OX07.Closed N a)
    (i : N.Chart) {U : Set E} (hu : IsOpen U)
    {f : E → N.Model} (hf : ContDiffOn ℝ ∞ f U) (hm : MapsTo f U (N.domain i))
    (x : E) (hx : x ∈ U) : extDeriv (liftRead a i f) x = 0 := by
  have he := ha i (f x) (hm hx)
  rw [d_open (N.domain_open i) (hm hx)] at he
  have hd := ((a.smooth i).contDiffAt ((N.domain_open i).mem_nhds (hm hx))).differentiableAt (by simp)
  unfold liftRead
  rw [extDeriv_pullback hd (hf.contDiffAt (hu.mem_nhds hx)) (by simp),he]
  rfl

theorem deck_read (a : InvariantForm N k) (i : N.Chart) (p : ZMod (N.order i))
    {f : E → N.Model} {x : E} (hd : DifferentiableAt ℝ f x) (hx : f x ∈ N.domain i) :
    liftRead a i (N.deck i p ∘ f) x = liftRead a i f x := by
  have h := a.deck_invariant i p _ hx
  have he := N.deckDerivative_eq i p _ hx
  rw [fderivWithin_of_isOpen (N.domain_open i) hx] at he
  rw [he] at h
  have hh := ((N.deck_smooth i p).contDiffAt ((N.domain_open i).mem_nhds hx)).differentiableAt (by simp)
  unfold liftRead
  rw [fderiv_comp x hh hd, ← h]
  rfl

theorem arrow_read (a : InvariantForm N k) (p : N.Arrow)
    {f : E → N.Model} {x : E} (hd : DifferentiableAt ℝ f x) (hx : f x ∈ N.arrowDomain p) :
    liftRead a (N.targetChart p) (N.arrow p ∘ f) x = liftRead a (N.sourceChart p) f x := by
  have h := a.arrow_invariant p _ hx
  have he := N.derivative_eq p _ hx
  rw [fderivWithin_of_isOpen (N.arrowDomain_open p) hx] at he
  rw [he] at h
  have hh := ((N.arrow_smooth p).contDiffAt ((N.arrowDomain_open p).mem_nhds hx)).differentiableAt (by simp)
  unfold liftRead
  rw [fderiv_comp x hh hd, ← h]
  rfl

#print axioms liftRead
#print axioms lift_smooth
#print axioms d_open
#print axioms lift_closed
#print axioms deck_read
#print axioms arrow_read
end Knot036.Forms
end
