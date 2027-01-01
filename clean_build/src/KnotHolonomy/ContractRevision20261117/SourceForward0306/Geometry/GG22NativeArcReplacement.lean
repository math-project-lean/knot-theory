import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22NativeAxisFilling
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22LocalAxisAvoidance
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22
open KnotHolonomy.FullContracts20261013 FloerObjects KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapContractibleCharts SourceActualCapLocalNativeTube
open SourceCapBranchedCarrier SourceCapBranchedTopology
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22LocalAxisAvoidance
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem actualNativePuncturedArc (n : ℕ) (p : CapSurface x) (u : capContractibleChart x d p)
    (v w : ball (0:E2) (capLocalNativeRadius x d)) (hv : v.val≠0) (hw : w.val≠0) :
    ∃ gamma : Path v w, (∀ t, (gamma t).val≠0) ∧
      (∀ t, (gamma.map (actualAxisDiskMap x d n p u).continuous) t∉
        range (capBranchInclusion x d n)) ∧
      (∀ t, capBranchedProjection x d n
        ((gamma.map (actualAxisDiskMap x d n p u).continuous) t)=
        capLocalNativeTube x d p (capFullLocalProductCover x d n p (u,gamma t))) := by
  obtain ⟨g,hg⟩ := exists_nativeNormalDiskPath v.val w.val (capLocalNativeRadius x d) hv hw
    (by simpa only [mem_ball,dist_zero_right] using v.property)
    (by simpa only [mem_ball,dist_zero_right] using w.property)
  let gamma : Path v w :=
    { toFun := fun t => ⟨g t,(hg t).1⟩
      continuous_toFun := g.continuous.subtype_mk _
      source' := Subtype.ext g.source
      target' := Subtype.ext g.target }
  refine ⟨gamma,fun t => (hg t).2,?_,?_⟩
  · intro t h
    obtain ⟨q,hq⟩ := h
    have hn : (gamma t).val≠0 := (hg t).2
    change capBranchInclusion x d n q=capFullChartMap x d n p (u,gamma t) at hq
    unfold capFullChartMap at hq
    rw [dif_neg hn] at hq
    exact capCoverInclusion_ne_branch x d n _ q hq.symm
  · intro t
    exact capBranchedProjection_chart x d n p (u,gamma t)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22.actualNativePuncturedArc
