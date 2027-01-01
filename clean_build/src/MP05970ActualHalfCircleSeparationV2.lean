import MP05970ActualNormalBoxInjectiveV3
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.MP05970
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapNormalCharts
open SourceCapAngularNormalBox
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
def halfCircleCoordinates (a : ℝ) (t : unitInterval) : ℝ×ℝ :=
  (a * Real.sin (Real.pi * t), a * Real.cos (Real.pi * t))
theorem halfCircleCoordinates_radius (a : ℝ) (t : unitInterval) :
    (halfCircleCoordinates a t).1^2 + (halfCircleCoordinates a t).2^2 = a^2 := by
  change (a * Real.sin (Real.pi * t))^2 + (a * Real.cos (Real.pi * t))^2 = _
  calc
    _ = a^2 * (Real.sin (Real.pi * t)^2 + Real.cos (Real.pi * t)^2) := by ring
    _ = a^2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
theorem halfCircleCoordinates_bounds (a : ℝ) (ha : 0<a) (t : unitInterval) :
    ‖(halfCircleCoordinates a t).1‖≤a ∧ ‖(halfCircleCoordinates a t).2‖≤a := by
  constructor
  · simpa only [halfCircleCoordinates, Real.norm_eq_abs, abs_mul, abs_of_pos ha, mul_one]
      using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (Real.pi * t)) ha.le
  · simpa only [halfCircleCoordinates, Real.norm_eq_abs, abs_mul, abs_of_pos ha, mul_one]
      using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (Real.pi * t)) ha.le

/-- The two literal outward semicircles in the actual normal source box
are disjoint at distinct radii; no intersection form is assumed. -/
theorem actual_halfcircles_disjoint (a : ℝ) (ha : 0<a)
    (haw : 2*a≤capAngularBoxWidth x d) (p q : CapSurface x) (t s : unitInterval) :
    capAngularNormalPoint x d p (halfCircleCoordinates a t) ≠
      capAngularNormalPoint x d q (halfCircleCoordinates (2*a) s) := by
  have ha' : a≤capAngularBoxWidth x d := by linarith
  have h2 : 0<2*a := mul_pos (by norm_num) ha
  exact actual_two_radius_disjoint x d a ha p q _ _
    ((halfCircleCoordinates_bounds a ha t).1.trans ha')
    ((halfCircleCoordinates_bounds a ha t).2.trans ha')
    ((halfCircleCoordinates_bounds (2*a) h2 s).1.trans haw)
    ((halfCircleCoordinates_bounds (2*a) h2 s).2.trans haw)
    (halfCircleCoordinates_radius a t) (halfCircleCoordinates_radius (2*a) s)
#print axioms actual_halfcircles_disjoint
end KnotHolonomy.ContractRevision20261117.SourceForward0306.MP05970
