import DualSpan036
import TwelvePrimal
import OutgoingRetainedBand
import TwinSquare
import OriginalPhysicalSquare
import SlidePoint036
import AbsolutePair036
import ChangeMark036
import LiftingForms036
import SurfaceJoin036
import SectionPath036
import ClassEquivalence036
import NativeChain036
import SurfaceRep036
import RawSquare036
import RawTest036
import TopPatch036
import TwoThom036
import ModelPairing036
import TwoLinearAction036
import CrossInduction036
import CastTwo036
import FrameMarked036
import UnitCup036
import ChartRay036
import ExceptionalMatrix036
import RealTopCup036
import RationalAW036
import BallAngles036
import RatKronecker036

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


variable {M : Type} [TopologicalSpace M] {N : NativeAtlasData M} {k : ℕ}

private theorem deriv_pull_on (a : InvariantForm N k) (i j : N.Chart)
    {U : Set N.Model} (hu : IsOpen U) {f : N.Model → N.Model}
    (hf : ContDiffOn ℝ ∞ f U) (hm : MapsTo f U (N.domain j))
    (he : EqOn (liftRead a j f) (a.coefficient i) U)
    (x : N.Model) (hx : x ∈ U) :
    (extDeriv (a.coefficient j) (f x)).compContinuousLinearMap (fderiv ℝ f x) =
      extDeriv (a.coefficient i) x := by
  have hd := ((a.smooth j).contDiffAt ((N.domain_open j).mem_nhds (hm hx))).differentiableAt
    (by simp)
  have hPull : extDeriv (liftRead a j f) x =
      (extDeriv (a.coefficient j) (f x)).compContinuousLinearMap (fderiv ℝ f x) :=
    extDeriv_pullback hd (hf.contDiffAt (hu.mem_nhds hx)) (by simp)
  have hEq : liftRead a j f =ᶠ[𝓝 x] a.coefficient i :=
    (hu.eventually_mem hx).mono (fun _ hy => he hy)
  exact hPull.symm.trans hEq.extDeriv_eq

private theorem deriv_deck_fderiv (i : N.Chart) (p : ZMod (N.order i))
    (x : N.Model) (hx : x ∈ N.domain i) :
    (N.deckDerivative i p x).toContinuousLinearMap = fderiv ℝ (N.deck i p) x := by
  exact (N.deckDerivative_eq i p x hx).trans (fderivWithin_of_isOpen (N.domain_open i) hx)

private theorem deriv_arrow_fderiv (p : N.Arrow) (x : N.Model)
    (hx : x ∈ N.arrowDomain p) :
    (N.derivative p x).toContinuousLinearMap = fderiv ℝ (N.arrow p) x := by
  exact (N.derivative_eq p x hx).trans (fderivWithin_of_isOpen (N.arrowDomain_open p) hx)

def derivForm (a : InvariantForm N k) : InvariantForm N (k+1) := by
  refine .mk (fun i => extDeriv (a.coefficient i)) ?_ ?_ ?_
  · intro i
    exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM (n:=k) ℝ N.Model ℂ).contDiff.comp_contDiffOn
      ((a.smooth i).fderiv_of_isOpen (m:=∞) (N.domain_open i) (by simp))
  · intro i p x hx
    have hr : EqOn (liftRead a i (N.deck i p)) (a.coefficient i) (N.domain i) := by
      intro y hy
      unfold liftRead
      rw [← deriv_deck_fderiv i p y hy]
      exact a.deck_invariant i p y hy
    rw [deriv_deck_fderiv i p x hx]
    exact deriv_pull_on a i i (N.domain_open i) (N.deck_smooth i p)
      (fun y hy => N.deck_mem i p y hy) hr x hx
  · intro p x hx
    have hr : EqOn (liftRead a (N.targetChart p) (N.arrow p))
        (a.coefficient (N.sourceChart p)) (N.arrowDomain p) := by
      intro y hy
      unfold liftRead
      rw [← deriv_arrow_fderiv p y hy]
      exact a.arrow_invariant p y hy
    rw [deriv_arrow_fderiv p x hx]
    exact deriv_pull_on a (N.sourceChart p) (N.targetChart p) (N.arrowDomain_open p)
      (N.arrow_smooth p) (fun y hy => N.arrow_mem p y hy) hr x hx

theorem deriv_read (a : InvariantForm N k) (i : N.Chart) (z : N.Model) (hz : z ∈ N.domain i) :
    extDerivWithin (a.coefficient i) (N.domain i) z = (derivForm a).coefficient i z :=
  d_open (N.domain_open i) hz (a.coefficient i)

theorem deriv_closed (a : InvariantForm N k) : OX07.Closed N (derivForm a) := by
  intro i z hz
  rw [d_open (N.domain_open i) hz]
  change extDeriv (extDeriv (a.coefficient i)) z = 0
  exact extDeriv_extDeriv_apply ((a.smooth i).contDiffAt ((N.domain_open i).mem_nhds hz)) (by simp)

#print axioms derivForm
#print axioms deriv_read
#print axioms deriv_closed

end Knot036.Forms

end
