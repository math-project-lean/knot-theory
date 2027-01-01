import KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts SourceActualCapLocalNativeTube SourceActualCapContractibleCharts
open SourceCapBranchedCarrier SourceCapFullDiskTransition SourceCapNativeTubeDiffeomorph
open SourceCapFilledTubeDiffeomorph SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
theorem originalOutgoingFullChart_axis_iff (p : CapSurface x) (q : CapSmoothFullDomain x d p) :
    capFullChartMap x d n p q ∈ range (capBranchInclusion x d n) ↔ q.2.val=0 := by
  by_cases h : q.2.val=0
  · simp only [capFullChartMap,dif_pos h]
    exact ⟨fun _=>h,fun _=>⟨q.1.val,rfl⟩⟩
  · simp only [capFullChartMap,dif_neg h]
    constructor
    · rintro ⟨a,ha⟩
      exact False.elim (capCoverInclusion_ne_branch x d n _ a ha.symm)
    · exact fun bad=>False.elim (h bad)

theorem originalOutgoingFullChart_puncture_iff (p : CapSurface x) (q : CapSmoothFullDomain x d p) :
    capFullChartMap x d n p q ∉ range (capBranchInclusion x d n) ↔ q.2.val≠0 :=
  not_congr (originalOutgoingFullChart_axis_iff x d n p q)

theorem originalOutgoingTubeInverse_axis_iff (hn : 0<n) (p : CapSurface x)
    (y : capFilledSmoothTubeImage x d n hn p) :
    y.val ∈ range (capBranchInclusion x d n) ↔ ((capFilledSmoothTubeHomeomorph x d n hn p).symm y).2.val=0 := by
  have h := originalOutgoingFullChart_axis_iff x d n p ((capFilledSmoothTubeHomeomorph x d n hn p).symm y)
  have hi : capFullChartMap x d n p ((capFilledSmoothTubeHomeomorph x d n hn p).symm y)=y.val :=
    congrArg Subtype.val ((capFilledSmoothTubeHomeomorph x d n hn p).apply_symm_apply y)
  rwa [hi] at h

theorem originalOutgoingNormalTranslate_axis_iff (p : CapSurface x) (q : CapSmoothFullDomain x d p)
    (w : E2) (hw : q.2.val+w ∈ Metric.ball (0:E2) (capLocalNativeRadius x d)) :
    capFullChartMap x d n p (q.1,⟨q.2.val+w,hw⟩) ∈ range (capBranchInclusion x d n) ↔ q.2.val+w=0 :=
  originalOutgoingFullChart_axis_iff x d n p (q.1,⟨q.2.val+w,hw⟩)
#print axioms originalOutgoingFullChart_axis_iff
#print axioms originalOutgoingTubeInverse_axis_iff
#print axioms originalOutgoingNormalTranslate_axis_iff
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
