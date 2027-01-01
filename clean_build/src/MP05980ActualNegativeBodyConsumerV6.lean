import MP05980ActualTerminalSheetV6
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
open SourceCapCircularStripLift SourceCapClockwiseDeck SourceCapInwardAngularSlit
open SourceCapBranchedCarrier SourceCapBranchedTopology SourceActualCurtainRibbonInjectivity
open MP05976 MP05970
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
variable (a : ℝ) (ha : 0<a) (haw : a≤capAngularBoxWidth x d)
include ha haw in
theorem negative_ribbon_bound : ‖-a‖≤curtainRibbonWidth x d := by
  simpa only [norm_neg] using original_ribbon_bound x d a ha haw

def actualNegativeBodyTip (p : CapInteriorCore x d) : SourceCapSlit x d :=
  angularBody x d (-a) (negative_ribbon_bound x d a ha haw) (neg_ne_zero.mpr ha.ne') (p.val,1)

theorem actualOriginalEndSlit_negativeBody (p : CapInteriorCore x d) :
    capCircularEndSlit x d a ha haw p = actualNegativeBodyTip x d a ha haw p := by
  apply Subtype.ext
  change capAngularNormalPoint x d p.val (capInwardSemicircle x d a ha haw 0).val =
    (angularBody x d (-a) (negative_ribbon_bound x d a ha haw) (neg_ne_zero.mpr ha.ne') (p.val,1)).val
  rw [capInwardSemicircle_value,angularBody_actual]
  simp [capAngularNormalPoint,angularRadialPoint]

theorem actualFullUpstairsStrip_negativeBody (n : ℕ) (e : CapSlitCoverFiber x d n)
    (p : CapInteriorCore x d) :
    actualFullUpstairsStrip x d a ha haw n e (1,p) =
    capCoverInclusion x d n (capSlitSheet x d n (capClockwiseSlitIndex x d n e)
      (actualNegativeBodyTip x d a ha haw p)) := by
  change capCoverInclusion x d n (actualUpstairsStrip x d a ha haw n e (1,p)) = _
  rw [actualUpstairsStrip_terminal,actualOriginalEndSlit_negativeBody]

def actualNegativeBodyPath (n : ℕ) (j : CapSlitCoverFiber x d n)
    (p : CapInteriorCore x d) : Path (capCoverInclusion x d n j.val)
      (capCoverInclusion x d n (capSlitSheet x d n j (actualNegativeBodyTip x d a ha haw p))) where
  toFun t := actualAngularBodySheet x d (-a) (negative_ribbon_bound x d a ha haw)
    (neg_ne_zero.mpr ha.ne') n j (p.val,t)
  continuous_toFun := (actualAngularBodySheet x d (-a) (negative_ribbon_bound x d a ha haw)
    (neg_ne_zero.mpr ha.ne') n j).continuous.comp (continuous_const.prodMk continuous_id)
  source' := by
    change capCoverInclusion x d n (capSlitSheet x d n j
      (angularBody x d (-a) (negative_ribbon_bound x d a ha haw) (neg_ne_zero.mpr ha.ne') (p.val,0))) = _
    rw [angularBody_origin,capSlitSheet_base]
  target' := rfl

def actualBodyStripOriginalTerminalPath (n : ℕ) (e : CapSlitCoverFiber x d n)
    (p : CapInteriorCore x d) : Path (capCoverInclusion x d n e.val)
      (capCoverInclusion x d n (capSlitSheet x d n (capClockwiseSlitIndex x d n e)
        (actualNegativeBodyTip x d a ha haw p))) := by
  rw [← actualFullUpstairsStrip_negativeBody]
  exact actualBodyThenStrip x d a ha haw n e p

def actualOriginalTwoBodyPath (n : ℕ) (e : CapSlitCoverFiber x d n)
    (p : CapInteriorCore x d) : Path (capCoverInclusion x d n e.val)
      (capCoverInclusion x d n (capClockwiseSlitIndex x d n e).val) :=
  (actualBodyStripOriginalTerminalPath x d a ha haw n e p).trans
    (actualNegativeBodyPath x d a ha haw n (capClockwiseSlitIndex x d n e) p).symm
#print axioms actualFullUpstairsStrip_negativeBody
#print axioms actualOriginalTwoBodyPath
end KnotHolonomy.ContractRevision20261117.SourceForward0306.MP05980
