import MP05976ActualUpstairsLiftV2
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.MP05976
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapNormalCharts SourceActualSeifertCap
open SourceCapAngularNormalBox SourceCapAngularMembrane SourceActualCapSlitSheets SourceActualCapCyclicCover
open SourceCapBranchedCarrier SourceCapBranchedTopology
open MP05970
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
variable (a : ℝ) (ha : 0<a) (haw : a≤capAngularBoxWidth x d)
variable (n : ℕ) (e : CapSlitCoverFiber x d n)
def actualBodyToStripPath (p : CapInteriorCore x d) :
    Path (capCoverInclusion x d n e.val) (actualFullUpstairsStrip x d a ha haw n e (0,p)) where
  toFun t := actualAngularBodySheet x d a (original_ribbon_bound x d a ha haw) ha.ne' n e (p.val,t)
  continuous_toFun := (actualAngularBodySheet x d a (original_ribbon_bound x d a ha haw) ha.ne' n e).continuous.comp
    (continuous_const.prodMk continuous_id)
  source' := by
    change capCoverInclusion x d n (capSlitSheet x d n e
      (angularBody x d a (original_ribbon_bound x d a ha haw) ha.ne' (p.val,0))) = _
    rw [angularBody_origin,capSlitSheet_base]
  target' := (actualFullUpstairsStrip_originalBodyTip x d a ha haw n e p).symm

def actualStripPath (p : CapInteriorCore x d) :
    Path (actualFullUpstairsStrip x d a ha haw n e (0,p))
      (actualFullUpstairsStrip x d a ha haw n e (1,p)) where
  toFun t := actualFullUpstairsStrip x d a ha haw n e (t,p)
  continuous_toFun := (actualFullUpstairsStrip x d a ha haw n e).continuous.comp
    (continuous_id.prodMk continuous_const)
  source' := rfl
  target' := rfl

/-- Genuine original body followed by the actual lifted half-strip; no guessed
terminal sheet is used to form this path. -/
def actualBodyThenStrip (p : CapInteriorCore x d) :
    Path (capCoverInclusion x d n e.val) (actualFullUpstairsStrip x d a ha haw n e (1,p)) :=
  (actualBodyToStripPath x d a ha haw n e p).trans (actualStripPath x d a ha haw n e p)

theorem actualBodyHomotopy_glues (hn : 0<n) (p : CapInteriorCore x d) :
    actualBodyHomotopy x d a (original_ribbon_bound x d a ha haw) ha.ne' n hn e (1,(p.val,1)) =
      actualFullUpstairsStrip x d a ha haw n e (0,p) :=
  ((actualBodyHomotopy x d a (original_ribbon_bound x d a ha haw) ha.ne' n hn e).map_one_left (p.val,1)).trans
    (actualFullUpstairsStrip_originalBodyTip x d a ha haw n e p).symm

theorem actualUpstairsStrip_two_radius_disjoint (h2a : 0<2*a) (h2aw : 2*a≤capAngularBoxWidth x d)
    (f : CapSlitCoverFiber x d n) (p q : CapInteriorCore x d) (t s : unitInterval) :
    actualUpstairsStrip x d a ha haw n e (t,p) ≠ actualUpstairsStrip x d (2*a) h2a h2aw n f (s,q) := by
  intro he
  have h := congrArg (capCyclicCoverProjection x d n) he
  rw [actualUpstairsStrip_projection,actualUpstairsStrip_projection] at h
  exact actual_base_halfstrips_disjoint x d a ha haw h2a h2aw p q t s h

theorem actualFullUpstairsStrip_two_radius_disjoint (h2a : 0<2*a) (h2aw : 2*a≤capAngularBoxWidth x d)
    (f : CapSlitCoverFiber x d n) (p q : CapInteriorCore x d) (t s : unitInterval) :
    actualFullUpstairsStrip x d a ha haw n e (t,p) ≠ actualFullUpstairsStrip x d (2*a) h2a h2aw n f (s,q) := by
  intro he
  exact actualUpstairsStrip_two_radius_disjoint x d a ha haw n e h2a h2aw f p q t s
    ((capCoverInclusion_isOpenEmbedding x d n).injective he)
#print axioms actualBodyThenStrip
#print axioms actualBodyHomotopy_glues
#print axioms actualFullUpstairsStrip_two_radius_disjoint
end KnotHolonomy.ContractRevision20261117.SourceForward0306.MP05976
