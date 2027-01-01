import KnotHolonomy.ContractRevision20261109.SourceCapAngularNormalBox
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.MP05970
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapNormalCharts
open SourceCapAngularNormalBox SourceCapAngularCone
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
/-- The original normal box is globally injective on the specified small coordinates;
this uses actual source ribbon injectivity, not an assumed coordinate chart. -/
theorem actual_normal_point_injective (p q : CapSurface x) (w z : ℝ×ℝ)
    (hw1 : ‖w.1‖≤capAngularBoxWidth x d) (hw2 : ‖w.2‖≤capAngularBoxWidth x d)
    (hz1 : ‖z.1‖≤capAngularBoxWidth x d) (hz2 : ‖z.2‖≤capAngularBoxWidth x d)
    (he : capAngularNormalPoint x d p w = capAngularNormalPoint x d q z) :
    p=q ∧ w=z := by
  have h := angularRadialPoint_equal x d p q w.2 z.2 _ _
    (hw2.trans (capAngularBoxWidth_ribbon x d))
    (hz2.trans (capAngularBoxWidth_ribbon x d))
    (capAngularNormalPoint_radius_pos x d p w hw1)
    (capAngularNormalPoint_radius_pos x d q z hz1).le he
  refine ⟨h.2.1,Prod.ext ?_ h.2.2⟩
  rw [h.2.1] at h
  linarith [h.1]

/-- Distinct actual radii a and 2a in the same normal box have disjoint images,
including the endpoints of any half-circle parameters. -/
theorem actual_two_radius_disjoint (a : ℝ) (ha : 0<a) (p q : CapSurface x) (w z : ℝ×ℝ)
    (hw1 : ‖w.1‖≤capAngularBoxWidth x d) (hw2 : ‖w.2‖≤capAngularBoxWidth x d)
    (hz1 : ‖z.1‖≤capAngularBoxWidth x d) (hz2 : ‖z.2‖≤capAngularBoxWidth x d)
    (hw : w.1^2+w.2^2=a^2) (hz : z.1^2+z.2^2=(2*a)^2) :
    capAngularNormalPoint x d p w ≠ capAngularNormalPoint x d q z := by
  intro he
  have h := (actual_normal_point_injective x d p q w z hw1 hw2 hz1 hz2 he).2
  subst z
  nlinarith [sq_pos_of_pos ha]
#print axioms actual_normal_point_injective
#print axioms actual_two_radius_disjoint
end KnotHolonomy.ContractRevision20261117.SourceForward0306.MP05970
