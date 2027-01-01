import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17Data
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21SmallMeridian
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverLift
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17

/-- The actual closed-normal-disk safe radius is no larger than half its
native-box radius. No alteration of the original normal-cover map is used. -/
theorem axisNormalRadius_le_half {r : ℝ} (hr : 0 < r) :
    axisNormalRadius r ≤ r / 2 := by
  have hn := norm_nonneg axisNormalClock
  have hd : 0 < 2 * (‖axisNormalClock‖ + 1) := by positivity
  have he : (2 * (‖axisNormalClock‖ + 1)) * axisNormalRadius r = r := by
    unfold axisNormalRadius
    field_simp
  have hp := axisNormalRadius_pos hr
  nlinarith

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  {S : ASDSetup.Raw.{u} d nu omega} {hS : S.GeometryConditions}
  {hAb : EndpointIndexContracts.AbelianBoundary S} {p : Completion.Surface d}
  {z : Model 4} {hz : z ∈ Geometry.GG13.actualStrictTail S p}
  {haxis : normalProjection z = 0}

/-- An arbitrarily small actual GG17 meridian packet. The radius and normal
vector are constructed internally, while the SAME original endpoint dictionary
is restricted to the smaller native box. In particular no desired linking or
positive-generator assertion is accepted as an input. -/
theorem exists_actual_small_meridian
    (D : GG17Data S hS hAb p z hz haxis) (ε : ℝ) (hε : 0 < ε) :
    ∃ D' : GG17Data S hS hAb p z hz haxis,
      D'.radius ≤ D.radius ∧ D'.radius ≤ ε ∧ ‖D'.normal‖ < ε := by
  let r : ℝ := min D.radius ε
  have hr : 0 < r := lt_min D.radius_pos hε
  have hrD : r ≤ D.radius := min_le_left _ _
  have hrε : r ≤ ε := min_le_right _ _
  obtain ⟨v, hv0, hv⟩ := exists_nonzero_small_normal hr
  let D' : GG17Data S hS hAb p z hz haxis := {
    radius := r
    radius_pos := hr
    radius_le := hrD.trans D.radius_le
    normal := v
    normal_ne := hv0
    normal_bound := hv
    endpoint := fun y hy γ hs he => D.endpoint y (fixedNativeBox_mono z hrD hy) γ hs he }
  refine ⟨D', hrD, hrε, ?_⟩
  change ‖v‖ < ε
  have hb := axisNormalRadius_le_half hr
  linarith

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21SmallMeridian
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21SmallMeridian.axisNormalRadius_le_half
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21SmallMeridian.exists_actual_small_meridian
