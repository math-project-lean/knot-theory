import DG11R1002ChartBalls
noncomputable section
set_option autoImplicit false
open Set Metric
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG11R1002
open KnotHolonomy.Dots.SharedGeometry
/-- These are compact coordinate closed balls, not just disjoint arbitrary sets. -/
theorem chart_closedBall_compact {X:Type*} [TopologicalSpace X]
 (e:OpenPartialHomeomorph X E4) (c:E4) (r:ℝ)
 (h:closedBall c r⊆e.target) : IsCompact (e.symm '' closedBall c r) :=
 (isCompact_closedBall c r).image_of_continuousOn (e.symm.continuousOn.mono h)

/-- An actual nonzero boundary value follows at t=1 from the same derivative
homotopy. No local degree or Thom-class conclusion is inserted. -/
theorem homotopy_nonzero_on_sphere
 (H:E4→E4) (L:E4≃L[ℝ]E4) (c:E4) (r:ℝ) (hr:0<r)
 (hnon:∀u∈closedBall c r,u≠c→∀t:ℝ,t∈Icc (0:ℝ) 1→
   L (u-c)+t • (H u-L (u-c))≠0) :
 ∀u∈sphere c r,H u≠0 := by
 intro u hu
 have hd:dist u c=r:=mem_sphere.mp hu
 have hne:u≠c:=by intro h; subst u; simp at hd; linarith
 have ht:=hnon u (by change dist u c≤r; exact le_of_eq hd) hne 1 ⟨by norm_num,by norm_num⟩
 simpa using ht
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG11R1002
