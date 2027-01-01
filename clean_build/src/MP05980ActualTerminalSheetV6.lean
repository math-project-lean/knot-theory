import KnotHolonomy.ContractRevision20261109.SourceCapCircularStripLift
import MP05976LiteralOriginalStripReadbackV2
set_option linter.unusedVariables false
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.MP05980
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapNormalCharts SourceActualSeifertCap
open SourceCapAngularNormalBox SourceCapAngularMembrane SourceCapAngularCone
open SourceActualCapSlitSheets SourceActualCapCyclicCover SourceActualCapSlitContraction
open SourceCapNormalClockHomotopy SourceCapCircularParameters SourceCapInwardAngularSlit
open SourceCapCircularStripLift SourceCapClockwiseDeck SourceCapSourceNormalSign SourceActualCapPositiveDeck
open MP05976
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
variable (a : ℝ) (ha : 0<a) (haw : a≤capAngularBoxWidth x d)
theorem originalStartSlit_readback :
    originalBodyTipSlit x d a ha haw = capCircularStartSlit x d a ha haw := by
  apply ContinuousMap.ext
  intro p
  apply Subtype.ext
  change (angularBody x d a (original_ribbon_bound x d a ha haw) ha.ne' (p.val,1)).val =
    capAngularNormalPoint x d p.val (capInwardSemicircle x d a ha haw 1).val
  rw [angularBody_actual,capInwardSemicircle_value]
  simp [capAngularNormalPoint,angularRadialPoint]

theorem originalInitialSheet_readback (n : ℕ) (e : CapSlitCoverFiber x d n) :
    originalInitialSheet x d a ha haw n e = capCircularStripInitial x d a ha haw n e := by
  unfold originalInitialSheet capCircularStripInitial
  rw [originalStartSlit_readback]

theorem actualUpstairsStrip_eq_original (n : ℕ) (e : CapSlitCoverFiber x d n) :
    actualUpstairsStrip x d a ha haw n e = capCircularStripLift x d a ha haw n e := by
  unfold actualUpstairsStrip capCircularStripLift
  congr 1
  · exact actualBaseStrip_eq_original x d a ha haw
  · exact originalInitialSheet_readback x d a ha haw n e

theorem actualUpstairsStrip_terminal (n : ℕ) (e : CapSlitCoverFiber x d n)
    (p : CapInteriorCore x d) :
    actualUpstairsStrip x d a ha haw n e (1,p) =
      capSlitSheet x d n (capClockwiseSlitIndex x d n e) (capCircularEndSlit x d a ha haw p) := by
  rw [actualUpstairsStrip_eq_original]
  exact capCircularStripLift_one x d a ha haw n e p

theorem actualUpstairsStrip_terminal_positive (n : ℕ) (e : CapSlitCoverFiber x d n)
    (p : CapInteriorCore x d) (hk : sourceNormalSign x d=1) :
    actualUpstairsStrip x d a ha haw n e (1,p) =
      (capPositiveDeck x d n).symm (capSlitSheet x d n e (capCircularEndSlit x d a ha haw p)) := by
  rw [actualUpstairsStrip_terminal,← capClockwiseDeck_slitSheet]
  rw [capClockwiseDeck,ite_eq_left hk]

theorem actualUpstairsStrip_terminal_negative (n : ℕ) (e : CapSlitCoverFiber x d n)
    (p : CapInteriorCore x d) (hk : sourceNormalSign x d= -1) :
    actualUpstairsStrip x d a ha haw n e (1,p) =
      capPositiveDeck x d n (capSlitSheet x d n e (capCircularEndSlit x d a ha haw p)) := by
  rw [actualUpstairsStrip_terminal,← capClockwiseDeck_slitSheet]
  rw [capClockwiseDeck,ite_eq_right (by rw [hk]; norm_num)]
#print axioms actualUpstairsStrip_eq_original
#print axioms actualUpstairsStrip_terminal_positive
#print axioms actualUpstairsStrip_terminal_negative
end KnotHolonomy.ContractRevision20261117.SourceForward0306.MP05980
