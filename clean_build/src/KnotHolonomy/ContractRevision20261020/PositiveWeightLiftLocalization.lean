import KnotHolonomy.ContractRevision20261020.PositiveWeightOrdinarySupply

/-!
Localization of the remaining regularity of the SAME explicit scalar lift.

The canonical lifted profile is smooth at every off-axis source point. It is
also smooth at every source point whose actual attached time is below 1/2,
because it is identically zero on a neighborhood of that point. Thus only
axis points with attached time at least 1/2 can obstruct full-source
smoothness. No tail is changed and no axis regularity is asserted as given.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Topology
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020.ASDDomains
universe u
variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)

/-- Continuity at every actual uniformizing-source point, including the axis.
This uses the original radius-preserving cover and the actual chart. -/
theorem actualUniformizingMap_continuousAt (nu : ℕ) (C : ASDGeometry.AdaptedNormalChart G)
    {z : Model 4} (hz : z ∈ ASDGeometry.uniformizingSource G nu C) :
    ContinuousAt (ASDGeometry.uniformizingMap G nu C) z := by
  exact (C.chart.continuousAt hz).comp
    (ASDGeometry.normalUniformizingCoordinates_continuous nu).continuousAt

/-- Ordinary smoothness of the quotient profile gives smoothness of its SAME
canonical lift at every off-axis source point. -/
theorem actualEndProfile_lift_contDiffAt_offAxis
    (reducible : Bool → Prop) (delta : Bool → ℝ)
    (nu : ℕ) (C : ASDGeometry.AdaptedNormalChart G)
    {z : Model 4} (hz : z ∈ ASDGeometry.uniformizingSource G nu C)
    (hn : ASDGeometry.normalProjection z ≠ 0) :
    ContDiffAt ℝ ∞
      (fun w => actualEndProfile d reducible delta (ASDGeometry.uniformizingMap G nu C w)) z := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact ((actualEndProfile_contMDiff G reducible delta).contMDiffAt.comp z
    (ASDGeometry.uniformizingMap_contMDiffAt G nu C hz hn)).contDiffAt

/-- The lift is locally zero below the original cutoff threshold, including
at axis points. No differentiability of the base cover at the axis is used. -/
theorem actualEndProfile_lift_eventually_zero_of_time_lt
    (reducible : Bool → Prop) (delta : Bool → ℝ)
    (nu : ℕ) (C : ASDGeometry.AdaptedNormalChart G)
    {z : Model 4} (hz : z ∈ ASDGeometry.uniformizingSource G nu C)
    (ht : actualAttachedTime d (ASDGeometry.uniformizingMap G nu C z) < 1 / 2) :
    (fun w => actualEndProfile d reducible delta (ASDGeometry.uniformizingMap G nu C w))
      =ᶠ[𝓝 z] (fun _ => 0) := by
  have hc : ContinuousAt
      (fun w => actualAttachedTime d (ASDGeometry.uniformizingMap G nu C w)) z :=
    (actualAttachedTime_continuous d).continuousAt.comp
      (actualUniformizingMap_continuousAt G nu C hz)
  have hnear := hc.eventually_lt continuousAt_const ht
  filter_upwards [hnear] with w hw
  exact actualEndProfile_eq_zero_of_time_le d reducible delta _ hw.le

theorem actualEndProfile_lift_contDiffAt_of_time_lt
    (reducible : Bool → Prop) (delta : Bool → ℝ)
    (nu : ℕ) (C : ASDGeometry.AdaptedNormalChart G)
    {z : Model 4} (hz : z ∈ ASDGeometry.uniformizingSource G nu C)
    (ht : actualAttachedTime d (ASDGeometry.uniformizingMap G nu C z) < 1 / 2) :
    ContDiffAt ℝ ∞
      (fun w => actualEndProfile d reducible delta (ASDGeometry.uniformizingMap G nu C w)) z :=
  (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    (actualEndProfile_lift_eventually_zero_of_time_lt G reducible delta nu C hz ht)

/-- Exact localization for this concrete candidate. Every omitted point is
covered by a theorem above; the right side is still an unproved axis duty. -/
theorem actualEndProfile_lift_contDiffOn_iff_axis
    (reducible : Bool → Prop) (delta : Bool → ℝ)
    (nu : ℕ) (C : ASDGeometry.AdaptedNormalChart G) :
    ContDiffOn ℝ ∞
      (fun w => actualEndProfile d reducible delta (ASDGeometry.uniformizingMap G nu C w))
      (ASDGeometry.uniformizingSource G nu C) ↔
      ∀ z ∈ ASDGeometry.uniformizingSource G nu C,
        ASDGeometry.normalProjection z = 0 →
        1 / 2 ≤ actualAttachedTime d (ASDGeometry.uniformizingMap G nu C z) →
        ContDiffAt ℝ ∞
          (fun w => actualEndProfile d reducible delta (ASDGeometry.uniformizingMap G nu C w)) z := by
  constructor
  · intro h z hz _hn _ht
    exact h.contDiffAt ((ASDGeometry.uniformizingSource_isOpen G nu C).mem_nhds hz)
  · intro h z hz
    apply ContDiffAt.contDiffWithinAt
    by_cases hn : ASDGeometry.normalProjection z = 0
    · by_cases ht : actualAttachedTime d (ASDGeometry.uniformizingMap G nu C z) < 1 / 2
      · exact actualEndProfile_lift_contDiffAt_of_time_lt G reducible delta nu C hz ht
      · exact h z hz hn (le_of_not_gt ht)
    · exact actualEndProfile_lift_contDiffAt_offAxis G reducible delta nu C hz hn

variable (E : ASDSectors.FramedSU2Bundle.{u} d G)
variable {nu : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E nu omega)

/-- A sufficient condition restricted to precisely the remaining axis region.
This theorem does not supply that condition from the geometric Input. -/
theorem actualEndWeight_regular_of_axis_regularity
    {reducible : Bool → Prop} {delta : Bool → ℝ}
    (hdelta : ∀ side, reducible side → 0 < delta side)
    (haxis : ∀ (s : Completion.Surface d)
      (z : Model 4), z ∈ ASDGeometry.uniformizingSource G nu (atlas.charts s).chart →
      ASDGeometry.normalProjection z = 0 →
      1 / 2 ≤ actualAttachedTime d
        (ASDGeometry.uniformizingMap G nu (atlas.charts s).chart z) →
      ContDiffAt ℝ ∞
        (fun w => actualEndProfile d reducible delta
          (ASDGeometry.uniformizingMap G nu (atlas.charts s).chart w)) z) :
    RegularEndRescalingCondition E atlas reducible delta (actualEndWeight G reducible delta) := by
  apply actualEndWeight_regular_of_lift_regularity G E atlas hdelta
  intro s
  exact (actualEndProfile_lift_contDiffOn_iff_axis G reducible delta nu
    (atlas.charts s).chart).mpr (haxis s)

end KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
