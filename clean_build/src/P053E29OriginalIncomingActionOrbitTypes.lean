import P053E29OriginalIncomingPhysicalProjection
/-! The preserved incoming normal rotation has full branch isotropy and
free regular orbits. This reads the original normal coordinate and its
actual finite deck, without an assumed isotropy supplier. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
set_option maxRecDepth 8192
open Set Function Filter Topology
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043IncomingActionOrbitTypes
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.ContractRevision20261110
open SourceActualIncomingBallNative001 SourceActualIncomingMetricDeck001
open SourceActualIncomingUnknotCollar001
open P037IncomingDeckOrientation
open Geometry.GG02.Incoming809

variable (n : ℕ) [NeZero n]

/-- Equality of the original linear finite deck with its original actual
958 chart operator, obtained from its preserved unit-ball readback. -/
theorem linearAction_actual (k : ZMod n) :
    originalLinearAction n k=actual958AmbientCLE n k := by
  have he : (originalLinearAction n k : E4→E4)=ᶠ[𝓝 0] actual958AmbientCLE n k := by
    filter_upwards [Metric.ball_mem_nhds (0 : E4) (by norm_num : (0 : ℝ)<1)] with z hz
    exact P043IncomingPhysicalProjection.linearAction_ball n k ⟨z,hz⟩
  have hd := he.fderiv_eq (𝕜:=ℝ)
  rw [ContinuousLinearEquiv.fderiv,ContinuousLinearEquiv.fderiv] at hd
  apply DFunLike.ext
  intro v
  exact congrArg (fun L : E4→L[ℝ]E4 => L v) hd

theorem orbit_type (z : E4) :
    (∀k : ZMod n,originalLinearAction n k z=z) ∨
      Injective (fun k : ZMod n => originalLinearAction n k z) := by
  classical
  by_cases hz : incomingNormalCoordinate z=0
  · left
    intro k
    rw [linearAction_actual]
    change incomingNormalRotation (deckCircle n (k.val : ℤ)) z=z
    exact incomingNormalRotation_fixes_axis _ _ hz
  · right
    simpa only [linearAction_actual] using
      P026GG28IncomingDeck.incoming_deck_regular_injective n (NeZero.pos n) z hz

#print axioms linearAction_actual
#print axioms orbit_type
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043IncomingActionOrbitTypes
