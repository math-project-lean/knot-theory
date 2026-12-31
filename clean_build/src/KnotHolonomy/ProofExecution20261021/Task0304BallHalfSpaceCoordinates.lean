import KnotHolonomy.Geometry.OrientedSphereChart
import Mathlib.Geometry.Euclidean.Inversion.Basic

/-!
Fixed Fin4-to-Fin3-times-real ball coordinates for the original bare sphere chart.
This is a development draft. Native execution waits for the Root model/contract
registration and resource admission. No Gauss vanishing or pushed geometry is
asserted here. The north pole is ambient coordinate zero, and the horizontal
factor four retains the actual Mathlib stereographic normalization.
-/

noncomputable section
open Set Function
open scoped Topology InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace KnotHolonomy.ProofExecution20261021.Task0304BallHalfSpaceCoordinates
open KnotHolonomy.Unknotting KnotHolonomy.Geometry

abbrev E4 := SphereChart.E4
abbrev E3 := SphereChart.E3
abbrev R3 := SphereChart.R3

/-- The actual omitted pole of the unchanged bare chart. -/
def north : E4 := (SphereChart.northPole : E4)

/-- Squared distance to that same fixed pole. -/
def denominator (x : E4) : ℝ := ‖x - north‖ ^ 2

/-- The exact signed raw complement coordinates of OrientedSphereChart. -/
def signedTail (x : E4) : E3 := WithLp.toLp 2 ![x 1, x 2, -x 3]

/-- Horizontal coordinates, with the actual bare-chart factor four. -/
def spatial (x : E4) : E3 := (4 / denominator x) • signedTail x

/-- Height is nonnegative on the actual closed unit ball. -/
def height (x : E4) : ℝ := (1 - ‖x‖ ^ 2) / denominator x

/-- One jointly defined map; only the omitted pole is excluded for continuity. -/
def coordinates (x : E4) : E3 × ℝ := (spatial x, height x)

abbrev NorthFree := {x : E4 // x ≠ north}
abbrev BallDomain := {x : E4 // x ∈ Metric.closedBall (0 : E4) 1 ∧ x ≠ north}
abbrev HalfSpace := {y : E3 × ℝ // 0 ≤ y.2}

@[simp] theorem north_zero : north 0 = 1 := by
  simp [north, SphereChart.northPole, EuclideanSpace.single]

@[simp] theorem north_one : north 1 = 0 := by
  simp [north, SphereChart.northPole, EuclideanSpace.single]

@[simp] theorem north_two : north 2 = 0 := by
  simp [north, SphereChart.northPole, EuclideanSpace.single]

@[simp] theorem north_three : north 3 = 0 := by
  simp [north, SphereChart.northPole, EuclideanSpace.single]

@[simp] theorem norm_north : ‖north‖ = 1 := by
  simp [north, SphereChart.northPole]

/-- The explicit denominator identity uses ambient coordinate zero. -/
theorem denominator_formula (x : E4) :
    denominator x = ‖x‖ ^ 2 - 2 * x 0 + 1 := by
  rw [denominator, norm_sub_sq_real]
  simp [north, SphereChart.northPole, EuclideanSpace.inner_single_right]

theorem denominator_pos {x : E4} (hx : x ≠ north) : 0 < denominator x := by
  exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx))

theorem denominator_ne_zero {x : E4} (hx : x ≠ north) : denominator x ≠ 0 :=
  ne_of_gt (denominator_pos hx)

theorem continuous_denominator : Continuous denominator := by
  exact (continuous_id.sub continuous_const).norm.pow 2

theorem continuous_signedTail : Continuous signedTail := by
  have hc : Continuous (fun x : E4 => ![x 1, x 2, -x 3]) := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 1
    · exact PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 2
    · exact (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 3).neg
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp hc

theorem continuousOn_spatial : ContinuousOn spatial {x : E4 | x ≠ north} := by
  have hs : ContinuousOn (fun x : E4 => (4 : ℝ) / denominator x)
      {x : E4 | x ≠ north} :=
    continuous_const.continuousOn.div continuous_denominator.continuousOn
      (fun x hx => denominator_ne_zero hx)
  exact hs.smul continuous_signedTail.continuousOn

theorem continuousOn_height : ContinuousOn height {x : E4 | x ≠ north} := by
  have hn : Continuous (fun x : E4 => (1 : ℝ) - ‖x‖ ^ 2) :=
    continuous_const.sub (continuous_id.norm.pow 2)
  exact hn.continuousOn.div continuous_denominator.continuousOn
    (fun x hx => denominator_ne_zero hx)

theorem continuousOn_coordinates :
    ContinuousOn coordinates {x : E4 | x ≠ north} :=
  continuousOn_spatial.prodMk continuousOn_height

/-- Continuous coordinates on the whole punctured ambient space. -/
def northFreeMap : C(NorthFree, E3 × ℝ) where
  toFun x := coordinates x.1
  continuous_toFun := continuousOn_coordinates.domRestrict

theorem height_nonneg_of_norm_le_one {x : E4} (hx : ‖x‖ ≤ 1) :
    0 ≤ height x := by
  have hsq : ‖x‖ ^ 2 ≤ 1 := (sq_le_one_iff₀ (norm_nonneg x)).2 hx
  exact div_nonneg (sub_nonneg.mpr hsq) (sq_nonneg _)

theorem height_nonneg_of_mem_closedBall {x : E4}
    (hx : x ∈ Metric.closedBall (0 : E4) 1) : 0 ≤ height x := by
  apply height_nonneg_of_norm_le_one
  simpa only [Metric.mem_closedBall, dist_zero_right] using hx

theorem height_eq_zero_of_norm_eq_one {x : E4} (hx : ‖x‖ = 1) :
    height x = 0 := by
  simp [height, hx]

theorem height_eq_zero_of_mem_sphere {x : E4}
    (hx : x ∈ Metric.sphere (0 : E4) 1) : height x = 0 := by
  apply height_eq_zero_of_norm_eq_one
  simpa only [Metric.mem_sphere, dist_zero_right] using hx

/-- No choice of a complement basis occurs in the boundary recovery formula. -/
theorem embedding_norm (p : R3) :
    ‖(OrientedSphereChart.embedding p : E4)‖ = 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using
    (OrientedSphereChart.embedding p).property

theorem denominator_embedding (p : R3) :
    denominator (OrientedSphereChart.embedding p : E4) =
      16 / (OrientedSphereChart.squaredRadius p + 4) := by
  have hzero : (OrientedSphereChart.embedding p : E4) 0 =
      (OrientedSphereChart.squaredRadius p - 4) /
        (OrientedSphereChart.squaredRadius p + 4) := by
    change OrientedSphereChart.ambientMap p 0 = _
    rw [OrientedSphereChart.ambientMap_formula]
    rfl
  rw [denominator_formula, embedding_norm, hzero]
  field_simp [ne_of_gt (OrientedSphereChart.denominator_pos p)]
  <;> ring

theorem embedding_ne_north (p : R3) :
    (OrientedSphereChart.embedding p : E4) ≠ north := by
  have hp : 0 < denominator (OrientedSphereChart.embedding p : E4) := by
    rw [denominator_embedding]
    exact div_pos (by norm_num) (OrientedSphereChart.denominator_pos p)
  intro heq
  rw [heq] at hp
  simpa [denominator] using hp

/-- WithLp.toLp 2 p is exactly the existing r3ToE3 p coordinate formula. -/
theorem spatial_embedding (p : R3) :
    spatial (OrientedSphereChart.embedding p : E4) = WithLp.toLp 2 p := by
  have hf := OrientedSphereChart.ambientMap_formula p
  change (OrientedSphereChart.embedding p : E4) =
    WithLp.toLp 2
      ![(OrientedSphereChart.squaredRadius p - 4) /
          (OrientedSphereChart.squaredRadius p + 4),
        4 * p 0 / (OrientedSphereChart.squaredRadius p + 4),
        4 * p 1 / (OrientedSphereChart.squaredRadius p + 4),
        -4 * p 2 / (OrientedSphereChart.squaredRadius p + 4)] at hf
  rw [spatial, denominator_embedding, hf]
  ext i
  fin_cases i <;> simp [signedTail, PiLp.smul_apply, smul_eq_mul]
  <;> field_simp [ne_of_gt (OrientedSphereChart.denominator_pos p)]
  <;> ring

theorem height_embedding (p : R3) :
    height (OrientedSphereChart.embedding p : E4) = 0 :=
  height_eq_zero_of_norm_eq_one (embedding_norm p)

theorem coordinates_embedding (p : R3) :
    coordinates (OrientedSphereChart.embedding p : E4) = (WithLp.toLp 2 p, 0) :=
  Prod.ext (spatial_embedding p) (height_embedding p)

/-- Unit inversion after translation, using Mathlib's actual global inversion. -/
def translatedInversion (x : E4) : E4 :=
  EuclideanGeometry.inversion (0 : E4) 1 (x - north)

theorem translatedInversion_eq (x : E4) :
    translatedInversion x = (denominator x)⁻¹ • (x - north) := by
  simp [translatedInversion, EuclideanGeometry.inversion,
    denominator, dist_eq_norm, div_pow]

/-- The spatial part recovers all three signed tail coordinates of inversion. -/
theorem spatial_eq_inversion (x : E4) :
    spatial x = (4 : ℝ) • signedTail (translatedInversion x) := by
  ext i
  fin_cases i <;>
    simp [spatial, signedTail, translatedInversion_eq,
      north, SphereChart.northPole, EuclideanSpace.single,
      PiLp.smul_apply, PiLp.sub_apply, div_eq_mul_inv]
  <;> ring

/-- The fourth inversion coordinate is recovered affinely from the height. -/
theorem height_eq_inversion {x : E4} (hx : x ≠ north) :
    height x = -2 * translatedInversion x 0 - 1 := by
  rw [height, translatedInversion_eq]
  simp only [PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, north_zero]
  field_simp [denominator_ne_zero hx]
  nlinarith [denominator_formula x]

/-- The fixed affine recovery followed by global inversion proves injectivity. -/
theorem coordinates_injOn : Set.InjOn coordinates {x : E4 | x ≠ north} := by
  intro x hx y hy hxy
  have hs : spatial x = spatial y := congrArg Prod.fst hxy
  have hh : height x = height y := congrArg Prod.snd hxy
  rw [spatial_eq_inversion, spatial_eq_inversion] at hs
  rw [height_eq_inversion hx, height_eq_inversion hy] at hh
  have hi : translatedInversion x = translatedInversion y := by
    ext i
    fin_cases i
    · change translatedInversion x 0 = translatedInversion y 0
      linarith
    · change translatedInversion x 1 = translatedInversion y 1
      have hc := congrArg (fun z : E3 => z 0) hs
      change 4 * translatedInversion x 1 = 4 * translatedInversion y 1 at hc
      linarith
    · change translatedInversion x 2 = translatedInversion y 2
      have hc := congrArg (fun z : E3 => z 1) hs
      change 4 * translatedInversion x 2 = 4 * translatedInversion y 2 at hc
      linarith
    · change translatedInversion x 3 = translatedInversion y 3
      have hc := congrArg (fun z : E3 => z 2) hs
      change 4 * (-translatedInversion x 3) = 4 * (-translatedInversion y 3) at hc
      linarith
  have ht : x - north = y - north :=
    EuclideanGeometry.inversion_injective (0 : E4) (by norm_num : (1 : ℝ) ≠ 0) hi
  calc
    x = (x - north) + north := (sub_add_cancel x north).symm
    _ = (y - north) + north := congrArg (fun z : E4 => z + north) ht
    _ = y := sub_add_cancel y north

theorem coordinates_ne_of_ne {x y : E4} (hx : x ≠ north) (hy : y ≠ north)
    (hxy : x ≠ y) : coordinates x ≠ coordinates y :=
  fun h => hxy (coordinates_injOn hx hy h)

theorem northFreeMap_injective : Function.Injective northFreeMap := by
  intro x y hxy
  apply Subtype.ext
  exact coordinates_injOn x.property y.property hxy

/-- Literal inclusion of closedBall-minus-north into the punctured ambient space. -/
def ballNorthFreeInclusion : C(BallDomain, NorthFree) where
  toFun x := ⟨x.1, x.property.2⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

/-- The actual closed unit ball, with the pole deleted, maps continuously to h>=0. -/
def ballHalfSpaceMap : C(BallDomain, HalfSpace) where
  toFun x := ⟨coordinates x.1, height_nonneg_of_mem_closedBall x.property.1⟩
  continuous_toFun :=
    (northFreeMap.continuous.comp ballNorthFreeInclusion.continuous).subtype_mk _

@[simp] theorem ballHalfSpaceMap_coe (x : BallDomain) :
    (ballHalfSpaceMap x : E3 × ℝ) = coordinates x.1 := rfl

theorem ballHalfSpaceMap_injective : Function.Injective ballHalfSpaceMap := by
  intro x y hxy
  apply Subtype.ext
  exact coordinates_injOn x.property.2 y.property.2
    (congrArg (fun z : HalfSpace => (z : E3 × ℝ)) hxy)

end KnotHolonomy.ProofExecution20261021.Task0304BallHalfSpaceCoordinates