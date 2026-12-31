import KnotHolonomy.Handoff20261011.IntegralHurewiczSphereSouthChart

/-!
# A complete actual outward atlas calibrates the same native sphere class

The two explicit charts cover the original sphere. Their actual inverse
derivatives have positive outward determinants. Positivity of a global class
means its original normalized local map equals the independently fixed
positive plane class in these charts; this criterion uniquely characterizes
the already constructed equatorial class.
-/
noncomputable section
open CategoryTheory ContinuousMap Metric Set
open scoped Topology InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace KnotHolonomy.Handoff20261011.IntegralHurewiczSphereOutwardAtlas
open DifferentialGeometry.Topology
open IntegralSingularLoopClass IntegralHurewiczChartCoherence IntegralHurewiczSphereEquator
open IntegralHurewiczSphereLocalOrientation IntegralHurewiczSphereChartOrientation
open IntegralHurewiczSphereChartCoherence IntegralHurewiczSphereSouthChart
open TargetLinkingGaussMap (E3 Sphere2)

/-- The two actual charts, with their fixed positive coordinate order. -/
def sphereOutwardAtlasZ : Bool → OpenPartialHomeomorph Sphere2 NorthEquatorPlaneZ
  | false => northStereographicZ
  | true => southStereographicZ

/-- Their actual inverse maps in the original ambient Euclidean space. -/
def sphereOutwardInverseE3Z : Bool → NorthEquatorPlaneZ → E3
  | false => northChartInverseE3Z
  | true => southChartInverseE3Z

theorem sphereOutwardAtlasZ_inverse_coe (b : Bool) (w : NorthEquatorPlaneZ) :
    (((sphereOutwardAtlasZ b).symm w : Sphere2) : E3) = sphereOutwardInverseE3Z b w := by
  cases b <;> rfl

theorem sphereOutwardAtlasZ_cover (x : Sphere2) :
    ∃ b : Bool, x ∈ (sphereOutwardAtlasZ b).source := by
  by_cases hx : x = -standardNorthPoleZ
  · refine ⟨true, ?_⟩
    change x ∈ southStereographicZ.source
    rw [southStereographicZ_source]
    change x ≠ standardNorthPoleZ
    rw [hx]
    exact (unitSphere_ne_antipode standardNorthPoleZ).symm
  · exact ⟨false, hx⟩

theorem sphereOutwardAtlasZ_target (b : Bool) : (sphereOutwardAtlasZ b).target = univ := by
  cases b
  · exact northStereographicZ_target
  · exact southStereographicZ_target

theorem sphereOutwardAtlasZ_inverse_at_chart (b : Bool) (x : Sphere2)
    (hx : x ∈ (sphereOutwardAtlasZ b).source) :
    sphereOutwardInverseE3Z b (sphereOutwardAtlasZ b x) = (x : E3) := by
  cases b
  · exact northChartInverseE3Z_at_chart x hx
  · exact southChartInverseE3Z_at_chart x hx

/-- This frame uses the actual inverse derivative and the unchanged ambient coordinates. -/
def sphereOutwardFrameZ (b : Bool) (w : NorthEquatorPlaneZ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![fun i => sphereOutwardInverseE3Z b w i,
    fun i => fderiv ℝ (sphereOutwardInverseE3Z b) w (northEquatorVectorZ 0) i,
    fun i => fderiv ℝ (sphereOutwardInverseE3Z b) w (northEquatorVectorZ 1) i]

theorem sphereOutwardFrameZ_det (b : Bool) (w : NorthEquatorPlaneZ) :
    (sphereOutwardFrameZ b w).det = 16 / (‖w‖ ^ 2 + 4) ^ 2 := by
  cases b
  · exact northInverseOutwardFrameZ_det w
  · exact southInverseOutwardFrameZ_det w

theorem sphereOutwardFrameZ_det_pos (b : Bool) (w : NorthEquatorPlaneZ) :
    0 < (sphereOutwardFrameZ b w).det := by
  cases b
  · exact northInverseOutwardFrameZ_det_pos w
  · exact southInverseOutwardFrameZ_det_pos w

/-- An independent local calibration criterion on a complete actual outward atlas. -/
def IsSphereOutwardAtlasClassZ (a : HnZ 2 Sphere2) : Prop :=
  ∀ (b : Bool) (x : Sphere2) (hx : x ∈ (sphereOutwardAtlasZ b).source),
    chartZeroImageZ 2 (sphereOutwardAtlasZ b) x hx a = northPlanePositiveLocalZ

/-- The already constructed native class satisfies every actual chart in the complete atlas. -/
theorem sphere2EquatorGeneratorZ_outward_atlas : IsSphereOutwardAtlasClassZ sphere2EquatorGeneratorZ := by
  intro b x hx
  cases b
  · exact northChartZeroImageZ_generator_positive x hx
  · exact southChartZeroImageZ_generator_positive x hx

/-- The complete outward local criterion determines a unique original integral global class. -/
theorem isSphereOutwardAtlasClassZ_iff (a : HnZ 2 Sphere2) :
    IsSphereOutwardAtlasClassZ a ↔ a = sphere2EquatorGeneratorZ := by
  constructor
  · intro ha
    have h := ha false standardNorthPoleZ northStereographicZ_mem
    change chartZeroImageZ 2 northStereographicZ standardNorthPoleZ northStereographicZ_mem a = _ at h
    rw [northChartZeroImageZ_eq_local] at h
    have hl := sphereNorthLocalToPlaneZ.injective
      (h.trans sphere2EquatorGeneratorZ_local_positive.symm)
    exact sphereNorthGlobalToLocalZ.injective hl
  · rintro rfl
    exact sphere2EquatorGeneratorZ_outward_atlas

/-- Existence and uniqueness are proved from the actual maps, with no supplied fundamental-class premise. -/
theorem existsUnique_sphereOutwardAtlasClassZ : ∃! a : HnZ 2 Sphere2, IsSphereOutwardAtlasClassZ a := by
  exact ⟨sphere2EquatorGeneratorZ, sphere2EquatorGeneratorZ_outward_atlas,
    fun a ha => (isSphereOutwardAtlasClassZ_iff a).mp ha⟩

/-- Every actual sphere point has a positive native localization and actual outward-positive inverse frame. -/
theorem sphere2EquatorGeneratorZ_every_point_outward (x : Sphere2) :
    ∃ (b : Bool) (hx : x ∈ (sphereOutwardAtlasZ b).source),
      chartZeroImageZ 2 (sphereOutwardAtlasZ b) x hx sphere2EquatorGeneratorZ = northPlanePositiveLocalZ ∧
      sphereOutwardInverseE3Z b (sphereOutwardAtlasZ b x) = (x : E3) ∧
      0 < (sphereOutwardFrameZ b (sphereOutwardAtlasZ b x)).det := by
  obtain ⟨b, hx⟩ := sphereOutwardAtlasZ_cover x
  exact ⟨b, hx, sphere2EquatorGeneratorZ_outward_atlas b x hx,
    sphereOutwardAtlasZ_inverse_at_chart b x hx,
    sphereOutwardFrameZ_det_pos b (sphereOutwardAtlasZ b x)⟩

end KnotHolonomy.Handoff20261011.IntegralHurewiczSphereOutwardAtlas
