import KnotHolonomy.Dots.Development.ImmersedCobordism.TautologicalUnitaryClutching
import KnotHolonomy.Dots.Development.ChernSimonsFunctional.CircleTraceWindingHomotopy

/-!
# Actual tautological equatorial clutching and its lifted degree

The coordinate change is north-to-south.  The unit-frame change expresses the
south frame in the north frame, hence has the inverse phase.  Both maps below
are identified with the existing actual bundle maps before their degree is
computed using the actual exponential path lift.

The circle parametrization is the positive complex circle.  These statements
do not yet identify that circle with an oriented boundary in a proper-normal
gluing theorem, and assert no relative Euler number or normal defect.

The final statements prove invariance under actual continuous homotopies of
frame changes; maps extending to the closed disk admit an explicit radial
nullhomotopy.  No winding or extension conclusion is assumed as structure data.
-/

noncomputable section
open Set Function Topology Bundle unitInterval
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.ChernSimonsFunctional

-- The type gates deliberately assert no proofs.
#check C(Circle, Circle)

def tautologicalEquatorCoordinateMap : C(Circle, Circle) := ContinuousMap.id Circle

#check C(Circle, Circle)

def tautologicalEquatorUnitFrameMap : C(Circle, Circle) := (ContinuousMap.id Circle)⁻¹

#check (∀ z : Circle,
  tautologicalTransitionCoefficient false true (northSphere (z : ℂ)) =
    (tautologicalEquatorCoordinateMap z : ℂ))

theorem tautologicalEquatorCoordinateMap_actual_coefficient (z : Circle) :
    tautologicalTransitionCoefficient false true (northSphere (z : ℂ)) =
      (tautologicalEquatorCoordinateMap z : ℂ) := by
  simp [tautologicalTransitionCoefficient, tautologicalEquatorCoordinateMap]

#check (∀ z : Circle,
  northSphere (z : ℂ) ∈
    (tautologicalTrivialization false).baseSet ∩ (tautologicalTrivialization true).baseSet)

theorem tautologicalEquator_mem_overlap (z : Circle) :
    northSphere (z : ℂ) ∈
      (tautologicalTrivialization false).baseSet ∩ (tautologicalTrivialization true).baseSet := by
  constructor
  · exact northSphere_height_ne_neg_one (z : ℂ)
  · exact fun h => Circle.coe_ne_zero z ((northSphere_height_eq_one_iff (z : ℂ)).mp h)

#check (∀ (z : Circle) (v : ℂ),
  (tautologicalTrivialization false).coordChangeL ℂ (tautologicalTrivialization true)
      (northSphere (z : ℂ)) v = (tautologicalEquatorCoordinateMap z : ℂ) * v)

theorem tautologicalEquatorCoordinateMap_actual_coordChange (z : Circle) (v : ℂ) :
    (tautologicalTrivialization false).coordChangeL ℂ (tautologicalTrivialization true)
        (northSphere (z : ℂ)) v = (tautologicalEquatorCoordinateMap z : ℂ) * v := by
  have h := congrArg (fun L : ℂ →L[ℂ] ℂ => L v)
    (tautological_coordChangeL false true (northSphere (z : ℂ)) (tautologicalEquator_mem_overlap z))
  change (tautologicalTrivialization false).coordChangeL ℂ (tautologicalTrivialization true)
      (northSphere (z : ℂ)) v = tautologicalTransitionCoefficient false true (northSphere (z : ℂ)) * v at h
  rw [tautologicalEquatorCoordinateMap_actual_coefficient] at h
  exact h

#check (∀ z : Circle,
  tautologicalUnitFramePhase (z : ℂ) = (tautologicalEquatorUnitFrameMap z : ℂ))

theorem tautologicalEquatorUnitFrameMap_actual_phase (z : Circle) :
    tautologicalUnitFramePhase (z : ℂ) = (tautologicalEquatorUnitFrameMap z : ℂ) := by
  change tautologicalUnitFramePhase (z : ℂ) = ((z⁻¹ : Circle) : ℂ)
  exact tautological_unit_frame_phase_equator (z : ℂ) (Circle.norm_coe z)

#check (∀ z : Circle,
  tautologicalSouthUnitValue (z : ℂ)⁻¹ =
    (tautologicalEquatorUnitFrameMap z : ℂ) • tautologicalNorthUnitValue (z : ℂ))

theorem tautologicalEquatorUnitFrameMap_actual_frames (z : Circle) :
    tautologicalSouthUnitValue (z : ℂ)⁻¹ =
      (tautologicalEquatorUnitFrameMap z : ℂ) • tautologicalNorthUnitValue (z : ℂ) := by
  rw [← tautologicalEquatorUnitFrameMap_actual_phase]
  exact tautological_unit_frames_transition (z : ℂ) (Circle.coe_ne_zero z)

#check (∀ f : C(Circle, Circle), circleTraceWinding f⁻¹ = -circleTraceWinding f)

theorem actualClutchingWinding_inv (f : C(Circle, Circle)) :
    circleTraceWinding f⁻¹ = -circleTraceWinding f := by
  have h := circleTraceWinding_mul f f⁻¹
  rw [mul_inv_cancel, circleTraceWinding_one] at h
  omega

#check (circleTraceWinding tautologicalEquatorCoordinateMap = 1)

theorem tautologicalEquatorCoordinateMap_degree :
    circleTraceWinding tautologicalEquatorCoordinateMap = 1 :=
  circleTraceWinding_id

#check (circleTraceWinding tautologicalEquatorUnitFrameMap = -1)

theorem tautologicalEquatorUnitFrameMap_degree :
    circleTraceWinding tautologicalEquatorUnitFrameMap = -1 := by
  rw [tautologicalEquatorUnitFrameMap, actualClutchingWinding_inv, circleTraceWinding_id]

#check (∀ (g : C(Circle, Circle)),
  ContinuousMap.Homotopy tautologicalEquatorUnitFrameMap g → circleTraceWinding g = -1)

theorem tautologicalEquatorUnitFrameMap_degree_of_homotopy (g : C(Circle, Circle))
    (H : ContinuousMap.Homotopy tautologicalEquatorUnitFrameMap g) :
    circleTraceWinding g = -1 :=
  (circleTraceWinding_homotopy H).symm.trans tautologicalEquatorUnitFrameMap_degree

#check (∀ (gN gS : C(Circle, Circle)) (z : Circle),
  (gS z : ℂ) • tautologicalSouthUnitValue (z : ℂ)⁻¹ =
    ((gS * tautologicalEquatorUnitFrameMap * gN⁻¹) z : ℂ) •
      ((gN z : ℂ) • tautologicalNorthUnitValue (z : ℂ)))

theorem tautologicalEquatorUnitFrameMap_changed_frames (gN gS : C(Circle, Circle)) (z : Circle) :
    (gS z : ℂ) • tautologicalSouthUnitValue (z : ℂ)⁻¹ =
      ((gS * tautologicalEquatorUnitFrameMap * gN⁻¹) z : ℂ) •
        ((gN z : ℂ) • tautologicalNorthUnitValue (z : ℂ)) := by
  rw [tautologicalEquatorUnitFrameMap_actual_frames]
  change (gS z : ℂ) • ((tautologicalEquatorUnitFrameMap z : ℂ) • tautologicalNorthUnitValue (z : ℂ)) =
    (((gS z : ℂ) * (tautologicalEquatorUnitFrameMap z : ℂ)) * (gN z : ℂ)⁻¹) •
      ((gN z : ℂ) • tautologicalNorthUnitValue (z : ℂ))
  simp only [smul_smul, mul_assoc, inv_mul_cancel₀ (Circle.coe_ne_zero (gN z)), mul_one]

#check (∀ (gN gS : C(Circle, Circle)),
  ContinuousMap.Homotopy gN 1 → ContinuousMap.Homotopy gS 1 →
    circleTraceWinding (gS * tautologicalEquatorUnitFrameMap * gN⁻¹) = -1)

theorem tautologicalEquatorUnitFrameMap_degree_independent (gN gS : C(Circle, Circle))
    (HN : ContinuousMap.Homotopy gN 1) (HS : ContinuousMap.Homotopy gS 1) :
    circleTraceWinding (gS * tautologicalEquatorUnitFrameMap * gN⁻¹) = -1 := by
  have hn : circleTraceWinding gN = 0 := (circleTraceWinding_homotopy HN).trans circleTraceWinding_one
  have hs : circleTraceWinding gS = 0 := (circleTraceWinding_homotopy HS).trans circleTraceWinding_one
  rw [circleTraceWinding_mul, circleTraceWinding_mul, actualClutchingWinding_inv,
    hn, hs, tautologicalEquatorUnitFrameMap_degree]
  norm_num

#check {z : ℂ // z ∈ Metric.closedBall (0 : ℂ) 1}

abbrev ClutchingClosedDisk := {z : ℂ // z ∈ Metric.closedBall (0 : ℂ) 1}

#check C(Circle, ClutchingClosedDisk)

def clutchingDiskBoundary : C(Circle, ClutchingClosedDisk) where
  toFun z := ⟨(z : ℂ), by simp⟩
  continuous_toFun := by fun_prop

#check C(I × Circle, ClutchingClosedDisk)

def clutchingDiskContraction : C(I × Circle, ClutchingClosedDisk) where
  toFun p := ⟨(1 - (p.1 : ℝ)) • (p.2 : ℂ), by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr p.1.property.2), Circle.norm_coe, mul_one]
    linarith [p.1.property.1]⟩
  continuous_toFun := by fun_prop

#check (C(ClutchingClosedDisk, Circle) → C(Circle, Circle))

def clutchingDiskTrace (F : C(ClutchingClosedDisk, Circle)) : C(Circle, Circle) :=
  F.comp clutchingDiskBoundary

#check (∀ F : C(ClutchingClosedDisk, Circle),
  ContinuousMap.Homotopy (clutchingDiskTrace F) (ContinuousMap.const Circle (F ⟨0, by simp⟩)))

def clutchingDiskTraceNullhomotopy (F : C(ClutchingClosedDisk, Circle)) :
    ContinuousMap.Homotopy (clutchingDiskTrace F) (ContinuousMap.const Circle (F ⟨0, by simp⟩)) where
  toFun p := F (clutchingDiskContraction p)
  continuous_toFun := F.continuous.comp clutchingDiskContraction.continuous
  map_zero_left z := by
    change F (clutchingDiskContraction (0, z)) = F (clutchingDiskBoundary z)
    congr 1
    apply Subtype.ext
    simp [clutchingDiskContraction, clutchingDiskBoundary]
  map_one_left z := by
    change F (clutchingDiskContraction (1, z)) = F ⟨0, by simp⟩
    congr 1
    apply Subtype.ext
    simp [clutchingDiskContraction]

#check (∀ F : C(ClutchingClosedDisk, Circle), circleTraceWinding (clutchingDiskTrace F) = 0)

theorem clutchingDiskTrace_degree_zero (F : C(ClutchingClosedDisk, Circle)) :
    circleTraceWinding (clutchingDiskTrace F) = 0 :=
  (circleTraceWinding_homotopy (clutchingDiskTraceNullhomotopy F)).trans
    (circleTraceWinding_const (F ⟨0, by simp⟩))

#check (∀ FN FS : C(ClutchingClosedDisk, Circle),
  circleTraceWinding (clutchingDiskTrace FS * tautologicalEquatorUnitFrameMap * (clutchingDiskTrace FN)⁻¹) = -1)

theorem tautologicalEquatorUnitFrameMap_degree_disk_changes (FN FS : C(ClutchingClosedDisk, Circle)) :
    circleTraceWinding (clutchingDiskTrace FS * tautologicalEquatorUnitFrameMap * (clutchingDiskTrace FN)⁻¹) = -1 := by
  rw [circleTraceWinding_mul, circleTraceWinding_mul, actualClutchingWinding_inv,
    clutchingDiskTrace_degree_zero, clutchingDiskTrace_degree_zero, tautologicalEquatorUnitFrameMap_degree]
  norm_num

end KnotHolonomy.Dots.Development.ImmersedCobordism
