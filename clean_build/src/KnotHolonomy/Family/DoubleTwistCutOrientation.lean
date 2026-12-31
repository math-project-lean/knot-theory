import KnotHolonomy.Family.OrientedDoubleTwistEmbedding
import KnotHolonomy.Family.DoubleTwistComplementCover
import KnotHolonomy.Family.DoubleTwistProjectionRegular
import KnotHolonomy.Family.KnotTubeOrientation

/-! Actual outward-first determinant signs of the literal cut disks in the
positive sphere-chart representative. This is a derivative/orientation result;
it does not identify based planar loops with knot meridians. -/

noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff InnerProductSpace BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace KnotHolonomy.Family.DoubleTwistCutOrientation
open KnotHolonomy.Unknotting KnotHolonomy.Geometry
open SmoothTwistBox DoubleTwistLayout DoubleTwistCurve DoubleTwistComplementCover
open KnotNormalFrame KnotNormalOrientation

abbrev DiskCoordinates := Fin 2 → ℝ
abbrev sourceClockScale := DoubleTwistProjectionRegular.clockScale

local instance : Fact (Module.finrank ℝ SphereChart.E4 = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

def cutDirection : Fin 4 → ℝ := ![1, -1, 1, -1]

def cutSource (m : ℕ) (j : Fin 4) : Circle :=
  Circle.exp (2 * Real.pi / period m * cutClock m j)

theorem sourceClockScale_pos (m : ℕ) : 0 < sourceClockScale m :=
  div_pos (period_pos m) (mul_pos (by norm_num) Real.pi_pos)

theorem cutSource_position (m : ℕ) (j : Fin 4) :
    OrientedDoubleTwistEmbedding.actualRepresentative m (cutSource m j) =
      OrientedSphereChart.embedding (cutPoint m j) := by
  rw [OrientedDoubleTwistEmbedding.actualRepresentative_apply, cutSource,
    circleCurve_scaled_exp m _ (cutClock_mem_Ico m j), rawCurve_cutClock]

/-- Fixed source disk order is (+y,+z), the planar CCW coordinate order. -/
def cutDiskCoordinates (m : ℕ) (j : Fin 4) (q : DiskCoordinates) : Space :=
  cutPoint m j + q 0 • Pi.single 1 1 + q 1 • Pi.single 2 1

theorem cutDiskCoordinates_literal (m : ℕ) (j : Fin 4) (q : DiskCoordinates) :
    cutDiskCoordinates m j q = ![cutAxis m, cutY j + q 0, q 1] := by
  ext i
  fin_cases i <;> simp [cutDiskCoordinates, cutPoint, Matrix.vecHead, Matrix.vecTail, Pi.smul_apply]

@[simp] theorem cutDiskCoordinates_zero (m : ℕ) (j : Fin 4) :
    cutDiskCoordinates m j 0 = cutPoint m j := by simp [cutDiskCoordinates]

/-- Literal two-parameter cut disk in the actual positive-chart sphere. -/
def cutDisk (m : ℕ) (j : Fin 4) (q : DiskCoordinates) : SphereChart.S3 :=
  OrientedSphereChart.embedding (cutDiskCoordinates m j q)

def cutDiskAmbient (m : ℕ) (j : Fin 4) (q : DiskCoordinates) : SphereChart.E4 := cutDisk m j q

@[simp] theorem cutDisk_zero (m : ℕ) (j : Fin 4) :
    cutDisk m j 0 = OrientedDoubleTwistEmbedding.actualRepresentative m (cutSource m j) := by
  rw [cutSource_position]
  simp [cutDisk]

/-- These are actual partial derivatives of the literal disk map. -/
def cutDiskYDerivative (m : ℕ) (j : Fin 4) : SphereChart.E4 :=
  deriv (fun a : ℝ => cutDiskAmbient m j ![a, 0]) 0

def cutDiskZDerivative (m : ℕ) (j : Fin 4) : SphereChart.E4 :=
  deriv (fun b : ℝ => cutDiskAmbient m j ![0, b]) 0

theorem cutDiskY_hasDerivAt (m : ℕ) (j : Fin 4) :
    HasDerivAt (fun a : ℝ => cutDiskAmbient m j ![a, 0])
      (fderiv ℝ OrientedSphereChart.ambientMap (cutPoint m j) (Pi.single 1 1)) 0 := by
  have hl : HasDerivAt (fun a : ℝ => cutPoint m j + a • (Pi.single 1 1 : Space))
      (Pi.single 1 1 : Space) 0 := by
    convert! (hasDerivAt_const (0 : ℝ) (cutPoint m j)).add
      ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single 1 1 : Space)) using 1
    simp
  have hd := (OrientedSphereChart.hasFDerivAt_ambientMap (cutPoint m j)).comp_hasDerivAt_of_eq
    (0 : ℝ) hl (by simp)
  convert! hd using 1 <;>
    simp [cutDiskAmbient, cutDisk, cutDiskCoordinates, OrientedSphereChart.fderiv_ambientMap, Function.comp_def]
  rfl

theorem cutDiskZ_hasDerivAt (m : ℕ) (j : Fin 4) :
    HasDerivAt (fun b : ℝ => cutDiskAmbient m j ![0, b])
      (fderiv ℝ OrientedSphereChart.ambientMap (cutPoint m j) (Pi.single 2 1)) 0 := by
  have hl : HasDerivAt (fun b : ℝ => cutPoint m j + b • (Pi.single 2 1 : Space))
      (Pi.single 2 1 : Space) 0 := by
    convert! (hasDerivAt_const (0 : ℝ) (cutPoint m j)).add
      ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single 2 1 : Space)) using 1
    simp
  have hd := (OrientedSphereChart.hasFDerivAt_ambientMap (cutPoint m j)).comp_hasDerivAt_of_eq
    (0 : ℝ) hl (by simp)
  convert! hd using 1 <;>
    simp [cutDiskAmbient, cutDisk, cutDiskCoordinates, OrientedSphereChart.fderiv_ambientMap, Function.comp_def]
  rfl

@[simp] theorem cutDiskYDerivative_eq (m : ℕ) (j : Fin 4) :
    cutDiskYDerivative m j = fderiv ℝ OrientedSphereChart.ambientMap (cutPoint m j) (Pi.single 1 1) :=
  (cutDiskY_hasDerivAt m j).deriv

@[simp] theorem cutDiskZDerivative_eq (m : ℕ) (j : Fin 4) :
    cutDiskZDerivative m j = fderiv ℝ OrientedSphereChart.ambientMap (cutPoint m j) (Pi.single 2 1) :=
  (cutDiskZ_hasDerivAt m j).deriv

/-- Actual angular source-clock chain rule before sphere transport. -/
theorem spatialAngular_hasDerivAt (m : ℕ) (t : ℝ) (ht : t ∈ Ico 0 (period m)) :
    HasDerivAt (fun θ : ℝ => circleCurve m
      (Circle.exp (2 * Real.pi / period m * t) * Circle.exp θ))
        (sourceClockScale m • deriv (rawCurve m) t) 0 := by
  have hmod : toIcoMod (period_pos m) 0 t = t :=
    (toIcoMod_eq_self (period_pos m)).mpr (by simpa only [zero_add] using ht)
  have hdΓ : HasDerivAt (periodicCurve m) (deriv (rawCurve m) t) t := by
    convert! PeriodicCircleCurve.periodize_hasDerivAt (period_pos m)
      (rawCurve_smooth m) radius_pos (rawCurve_seam m) t using 1
    simp only [hmod]
  have hclock : HasDerivAt (fun θ : ℝ => t + sourceClockScale m * θ) (sourceClockScale m) 0 := by
    convert (hasDerivAt_const (0 : ℝ) t).add
      ((hasDerivAt_id (0 : ℝ)).const_mul (sourceClockScale m)) using 1 <;> first | rfl | simp
  have hd : HasDerivAt (fun θ : ℝ => periodicCurve m (t + sourceClockScale m * θ))
      (sourceClockScale m • deriv (rawCurve m) t) 0 :=
    hdΓ.scomp_of_eq 0 hclock (by simp)
  have he : (fun θ : ℝ => circleCurve m
      (Circle.exp (2 * Real.pi / period m * t) * Circle.exp θ)) =
      (fun θ : ℝ => periodicCurve m (t + sourceClockScale m * θ)) := by
    funext θ
    rw [circleCurve, ← Circle.exp_add, PeriodicCircleCurve.descend_exp]
    congr 1
    dsimp [sourceClockScale, DoubleTwistProjectionRegular.clockScale]
    field_simp [(period_pos m).ne', Real.pi_ne_zero]
  rw [he]
  exact hd

/-- Actual positive sphere-knot tangent, not a diagram tangent substitute. -/
theorem positiveAngularTangent_cut (m : ℕ) (j : Fin 4) :
    angularTangent (OrientedDoubleTwistEmbedding.actualRepresentative m) (cutSource m j) =
      fderiv ℝ OrientedSphereChart.ambientMap (cutPoint m j)
        (sourceClockScale m • deriv (rawCurve m) (cutClock m j)) := by
  have hs := spatialAngular_hasDerivAt m (cutClock m j) (cutClock_mem_Ico m j)
  have hz : cutPoint m j = circleCurve m
      (Circle.exp (2 * Real.pi / period m * cutClock m j) * Circle.exp (0 : ℝ)) := by
    simp only [Circle.exp_zero, mul_one]
    rw [circleCurve_scaled_exp m _ (cutClock_mem_Ico m j), rawCurve_cutClock]
  have hd := (OrientedSphereChart.hasFDerivAt_ambientMap (cutPoint m j)).comp_hasDerivAt_of_eq
    (0 : ℝ) hs hz
  change deriv (fun θ : ℝ => OrientedSphereChart.ambientMap
    (circleCurve m (Circle.exp (2 * Real.pi / period m * cutClock m j) * Circle.exp θ))) 0 = _
  simpa only [Function.comp_def, OrientedSphereChart.fderiv_ambientMap] using hd.deriv

private theorem derivative_coordinate_decomposition (x v : Space) :
    fderiv ℝ OrientedSphereChart.ambientMap x v =
      v 0 • fderiv ℝ OrientedSphereChart.ambientMap x (Pi.single 0 1) +
      v 1 • fderiv ℝ OrientedSphereChart.ambientMap x (Pi.single 1 1) +
      v 2 • fderiv ℝ OrientedSphereChart.ambientMap x (Pi.single 2 1) := by
  have hv : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 + v 2 • Pi.single 2 1 := by
    ext i
    fin_cases i <;> simp
  calc
    _ = fderiv ℝ OrientedSphereChart.ambientMap x
      (v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 + v 2 • Pi.single 2 1) := congrArg _ hv
    _ = _ := by simp

/-- Row replacement by the actual differential of v fixes the exact transverse sign. -/
theorem positiveChart_transverseFrame_det (x v : Space) :
    (rowFrame (OrientedSphereChart.ambientMap x) (fderiv ℝ OrientedSphereChart.ambientMap x v)
      (fderiv ℝ OrientedSphereChart.ambientMap x (Pi.single 1 1))
      (fderiv ℝ OrientedSphereChart.ambientMap x (Pi.single 2 1))).det =
        v 0 * (4 / (OrientedSphereChart.squaredRadius x + 4)) ^ 3 := by
  let A := OrientedSphereChart.outwardFirstFrame x
  let c : Fin 4 → ℝ := ![0, v 0, v 1, v 2]
  have hm : rowFrame (OrientedSphereChart.ambientMap x) (fderiv ℝ OrientedSphereChart.ambientMap x v)
      (fderiv ℝ OrientedSphereChart.ambientMap x (Pi.single 1 1))
      (fderiv ℝ OrientedSphereChart.ambientMap x (Pi.single 2 1)) =
      A.updateRow 1 (∑ k, c k • A k) := by
    ext i j
    fin_cases i <;> simp [A, c, rowFrame, OrientedSphereChart.outwardFirstFrame,
      Matrix.updateRow_apply, Fin.sum_univ_succ]
    simpa [add_assoc] using congrArg (fun w : SphereChart.E4 => w j) (derivative_coordinate_decomposition x v)
  rw [hm, Matrix.det_updateRow_sum]
  simpa [A, c, smul_eq_mul] using congrArg (fun d => v 0 * d) (OrientedSphereChart.outwardFirstFrame_det x)

/-- Literal frame: outward S3 position, positive actual angular knot tangent,
then the two actual (+y,+z) cut-disk derivatives. -/
def cutDiskFrame (m : ℕ) (j : Fin 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  rowFrame (ambientPosition (OrientedDoubleTwistEmbedding.actualRepresentative m) (cutSource m j))
    (angularTangent (OrientedDoubleTwistEmbedding.actualRepresentative m) (cutSource m j))
      (cutDiskYDerivative m j) (cutDiskZDerivative m j)

def cutDiskFrameDet (m : ℕ) (j : Fin 4) : ℝ := (cutDiskFrame m j).det

/-- Exact determinant, including the genuine period/(2pi) angular speed factor. -/
theorem cutDiskFrameDet_eq (m : ℕ) (j : Fin 4) :
    cutDiskFrameDet m j = sourceClockScale m * cutDirection j *
      (4 / (OrientedSphereChart.squaredRadius (cutPoint m j) + 4)) ^ 3 := by
  have hp : ambientPosition (OrientedDoubleTwistEmbedding.actualRepresentative m) (cutSource m j) =
      OrientedSphereChart.ambientMap (cutPoint m j) := congrArg Subtype.val (cutSource_position m j)
  rw [cutDiskFrameDet, cutDiskFrame, hp, positiveAngularTangent_cut,
    cutDiskYDerivative_eq, cutDiskZDerivative_eq, positiveChart_transverseFrame_det]
  simp only [Pi.smul_apply, smul_eq_mul, rawCurve_deriv_cutClock, cutDirection]

theorem cutDiskFrameDet_pos_iff (m : ℕ) (j : Fin 4) :
    0 < cutDiskFrameDet m j ↔ 0 < cutDirection j := by
  have hc := sourceClockScale_pos m
  have hf : 0 < (4 / (OrientedSphereChart.squaredRadius (cutPoint m j) + 4)) ^ 3 :=
    pow_pos (div_pos (by norm_num) (OrientedSphereChart.denominator_pos _)) 3
  rw [cutDiskFrameDet_eq, mul_pos_iff_of_pos_right hf, mul_pos_iff_of_pos_left hc]

theorem cutDiskFrameDet_neg_iff (m : ℕ) (j : Fin 4) :
    cutDiskFrameDet m j < 0 ↔ cutDirection j < 0 := by
  have hc := sourceClockScale_pos m
  have hf : 0 < (4 / (OrientedSphereChart.squaredRadius (cutPoint m j) + 4)) ^ 3 :=
    pow_pos (div_pos (by norm_num) (OrientedSphereChart.denominator_pos _)) 3
  rw [cutDiskFrameDet_eq]
  calc
    sourceClockScale m * cutDirection j * (4 / (OrientedSphereChart.squaredRadius (cutPoint m j) + 4)) ^ 3 < 0 ↔
      sourceClockScale m * cutDirection j * (4 / (OrientedSphereChart.squaredRadius (cutPoint m j) + 4)) ^ 3 <
        0 * (4 / (OrientedSphereChart.squaredRadius (cutPoint m j) + 4)) ^ 3 := by rw [zero_mul]
    _ ↔ sourceClockScale m * cutDirection j < 0 := mul_lt_mul_iff_left₀ hf
    _ ↔ sourceClockScale m * cutDirection j < sourceClockScale m * 0 := by rw [mul_zero]
    _ ↔ cutDirection j < 0 := mul_lt_mul_iff_right₀ hc

theorem cutDiskFrameDet_sign_table (m : ℕ) :
    0 < cutDiskFrameDet m 0 ∧ cutDiskFrameDet m 1 < 0 ∧
    0 < cutDiskFrameDet m 2 ∧ cutDiskFrameDet m 3 < 0 := by
  simp [cutDiskFrameDet_pos_iff, cutDiskFrameDet_neg_iff, cutDirection]

/-- The comparison tube frame is the existing actual positive meridian coordinate
frame, proved positive throughout its already fixed closed tube radius. -/
theorem positiveTubeFrameDet_pos (m : ℕ) (j : Fin 4) (v : KnotNormalTwoFrame.E2)
    (hv : ‖v‖ ≤ KnotTubularNeighborhood.tubeRadius (OrientedDoubleTwistEmbedding.actualRepresentative m)) :
    0 < KnotTubeOrientation.tubeFrameDet (OrientedDoubleTwistEmbedding.actualRepresentative m) (cutSource m j) v :=
  KnotTubeOrientation.tubeFrameDet_pos _ _ _ hv

/-- Actual normal-plane signs agree for +x traversal and reverse for -x traversal;
this is an explicit determinant comparison, not a based meridian-class theorem. -/
theorem cut_disk_and_tube_frame_signs (m : ℕ) (j : Fin 4) :
    0 < KnotTubeOrientation.tubeFrameDet (OrientedDoubleTwistEmbedding.actualRepresentative m) (cutSource m j) 0 ∧
      (0 < cutDiskFrameDet m j ↔ 0 < cutDirection j) ∧
      (cutDiskFrameDet m j < 0 ↔ cutDirection j < 0) := by
  refine ⟨positiveTubeFrameDet_pos m j 0 (by simpa using (KnotTubularNeighborhood.tubeRadius_pos _).le),
    cutDiskFrameDet_pos_iff m j, cutDiskFrameDet_neg_iff m j⟩

end KnotHolonomy.Family.DoubleTwistCutOrientation





