import GG02OriginalProjectedOrbitDistance
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
variable {X : Type*}
theorem preconnectedEMetric_finite [EMetricSpace X] [PreconnectedSpace X] (a b : X) : edist a b ≠ ⊤ := by
  let S : Set X := {y | edist a y < ⊤}
  have op : IsOpen S := isOpen_lt (continuous_const.edist continuous_id) continuous_const
  have co : IsOpen Sᶜ := by
    apply EMetric.isOpen_iff.mpr
    intro p hp
    refine ⟨1,by norm_num,?_⟩
    intro y hy hfinite
    apply hp
    exact (edist_triangle a y p).trans_lt (ENNReal.add_lt_top.mpr ⟨hfinite,hy.trans_le le_top⟩)
  have all : S=univ := (show IsClopen S from ⟨by simpa only [compl_compl] using co.isClosed_compl,op⟩).eq_univ ⟨a,by simp [S]⟩
  have hb : b∈S := all.symm ▸ mem_univ b
  exact (show edist a b < ⊤ from hb).ne

theorem compatibleEMetric_finite [T : TopologicalSpace X] [PreconnectedSpace X]
    (D : EMetricSpace X) (same : D.toPseudoEMetricSpace.toUniformSpace.toTopologicalSpace=T) (a b : X) : D.edist a b ≠ ⊤ := by
  have hconn : @PreconnectedSpace X T := inferInstance
  have hc : @PreconnectedSpace X D.toPseudoEMetricSpace.toUniformSpace.toTopologicalSpace := same.symm ▸ hconn
  exact @preconnectedEMetric_finite X D hc a b

open KnotHolonomy.Geometry.SeifertRadialPushIn
 theorem originalClosedBall_preconnected : PreconnectedSpace ClosedBall4 :=
  isPreconnected_iff_preconnectedSpace.mp (convex_closedBall (0:E4) (1:ℝ)).isPreconnected
 theorem originalClosedBall_compact : CompactSpace ClosedBall4 :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall (0:E4) (1:ℝ))
 theorem originalClosedBall_compatibleEMetric_finite (D : EMetricSpace ClosedBall4)
    (same : D.toPseudoEMetricSpace.toUniformSpace.toTopologicalSpace=(inferInstance : TopologicalSpace ClosedBall4)) (a b : ClosedBall4) : D.edist a b ≠ ⊤ := by
  letI := originalClosedBall_preconnected
  exact compatibleEMetric_finite D same a b
#print axioms preconnectedEMetric_finite
#print axioms compatibleEMetric_finite
#print axioms originalClosedBall_preconnected
#print axioms originalClosedBall_compact
#print axioms originalClosedBall_compatibleEMetric_finite
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
