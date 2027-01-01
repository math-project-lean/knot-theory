import MP05970ActualHalfCircleSeparationV2
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.MP05970
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapNormalCharts
open SourceActualSeifertCap
open SourceActualCapSlitContraction SourceCapAngularNormalBox
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem halfCircleCoordinates_ne_zero (a : ℝ) (ha : 0<a) (t : unitInterval) :
    halfCircleCoordinates a t ≠ 0 := by
  intro h
  have hr := halfCircleCoordinates_radius a t
  rw [h] at hr
  norm_num at hr
  nlinarith [sq_pos_of_pos ha]

theorem halfCircleCoordinates_continuous (a : ℝ) : Continuous (halfCircleCoordinates a) := by
  exact (continuous_const.mul (Real.continuous_sin.comp
    (continuous_const.mul continuous_subtype_val))).prodMk
    (continuous_const.mul (Real.continuous_cos.comp
      (continuous_const.mul continuous_subtype_val)))

def actualHalfStripParameters (a : ℝ) (ha : 0<a) (haw : a≤capAngularBoxWidth x d) :
    C(CapInteriorCore x d × unitInterval, CapInteriorCore x d × CapAngularPuncturedBox x d) where
  toFun q := (q.1,⟨halfCircleCoordinates a q.2,
    (halfCircleCoordinates_bounds a ha q.2).1.trans haw,
    (halfCircleCoordinates_bounds a ha q.2).2.trans haw,
    halfCircleCoordinates_ne_zero a ha q.2⟩)
  continuous_toFun := continuous_fst.prodMk
    (((halfCircleCoordinates_continuous a).comp continuous_snd).subtype_mk _)

def actualHalfStripBase (a : ℝ) (ha : 0<a) (haw : a≤capAngularBoxWidth x d) :
    C(CapInteriorCore x d × unitInterval, SourceCapComplement x d) :=
  (capAngularNormalBoxMap x d).comp (actualHalfStripParameters x d a ha haw)

theorem actualHalfStripBase_point (a : ℝ) (ha : 0<a) (haw : a≤capAngularBoxWidth x d)
    (p : CapInteriorCore x d) (t : unitInterval) :
    ((actualHalfStripBase x d a ha haw (p,t)).val).val =
      capAngularNormalPoint x d p.val (halfCircleCoordinates a t) := rfl

theorem actual_base_halfstrips_disjoint (a : ℝ) (ha : 0<a)
    (haw : a≤capAngularBoxWidth x d) (h2a : 0<2*a) (h2aw : 2*a≤capAngularBoxWidth x d)
    (p q : CapInteriorCore x d) (t s : unitInterval) :
    actualHalfStripBase x d a ha haw (p,t) ≠ actualHalfStripBase x d (2*a) h2a h2aw (q,s) := by
  intro he
  have h := congrArg (fun z : SourceCapComplement x d => z.val.val) he
  exact actual_halfcircles_disjoint x d a ha h2aw p.val q.val t s h

/-- The single common radius is internally available from the actual box. -/
theorem original_two_radius_available : ∃a:ℝ,0<a ∧ 2*a≤capAngularBoxWidth x d := by
  refine ⟨capAngularBoxWidth x d / 4,?_,?_⟩
  · exact div_pos (capAngularBoxWidth_pos x d) (by norm_num)
  · have h := capAngularBoxWidth_pos x d
    linarith
#print axioms actualHalfStripBase
#print axioms actual_base_halfstrips_disjoint
end KnotHolonomy.ContractRevision20261117.SourceForward0306.MP05970
