import KnotHolonomy.FullContracts20261013.Completion
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Constructions
import Mathlib.Topology.Constructions.SumProd

/- Exact original non-import body 1. -/
section

/-!
The original compact punctured source, with BOTH original boundary angles.

For the actual center a and actual radius r chosen by punctureGeometry d,
the circle at t in [0,1] has center (1-t)a and radius r+(1-r)t.
The original strict inequality norm(a)+r<1 makes these circles strictly
nested. An intermediate-value argument and strict monotonicity give the
unique circle through every actual source point. No source-annulus or
completed-cylinder certificate is an input.

Only the original topological SourceAnnulusGoal is concluded. Smoothness
of this inverse, a cylinder chart for the completed surface, and a relative
rank-one projection in an arbitrary ambient SU(2) bundle are separate tasks.
This candidate has not been executed.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Topology
open scoped Topology
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 Completion

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulus.actualSourceAnnulusRadius,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulus.actualSourceAnnulusRadius_pos,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulus.actualSourceAnnulusPoint,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulus.actualSourceAnnulusPoint_mem,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulus.actualSourceAnnulusResidual,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulus.actualSourceAnnulusResidual_continuous,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulus.actualSourceAnnulusResidual_strictAnti,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulus.actualSourceAnnulusResidual_point,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulus.actualSourceAnnulusResidual_exists_zero,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulus.actualSourceAnnulusParametrization,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulus.actualSourceAnnulusParametrization_continuous,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulus.actualSourceAnnulusParametrization_injective,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulus.actualSourceAnnulusParametrization_surjective,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulus.actualSourceAnnulusParametrization_outer,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulus.actualSourceAnnulusParametrization_inner,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulus.actualSourceAnnulusParametrizationHomeomorph,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulus.actualSourceAnnulusParametrizationHomeomorph_apply,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulus.actualSourceAnnulusHomeomorph,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulus.actualSourceAnnulusHomeomorph_outer,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulus.actualSourceAnnulusHomeomorph_inner,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulus.actualOriginalSourceAnnulusGoal
  ] do
    if env.contains name then
      throwError "Actual original source-annulus declaration already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulus

variable {K : Representative}

/-- The actual interpolating radius; t=0 is the original inner circle. -/
def actualSourceAnnulusRadius (d : ImmersedDisk K) (t : ℝ) : ℝ :=
  (punctureGeometry d).radius + (1 - (punctureGeometry d).radius) * t

theorem actualSourceAnnulusRadius_pos (d : ImmersedDisk K) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : 0 < actualSourceAnnulusRadius d t := by
  have hr := (punctureGeometry d).radius_pos
  have hstep : 0 < 1 - (punctureGeometry d).radius := by
    linarith [(punctureGeometry d).margin, norm_nonneg (punctureGeometry d).center]
  dsimp only [actualSourceAnnulusRadius]
  nlinarith [mul_nonneg hstep.le ht.1]

/-- A literal point of the nested original source-plane circles. -/
def actualSourceAnnulusPoint (d : ImmersedDisk K) (c : Circle) (t : ℝ) : E2 :=
  (1 - t) • (punctureGeometry d).center +
    actualSourceAnnulusRadius d t • circlePoint c

theorem actualSourceAnnulusPoint_mem (d : ImmersedDisk K) (c : Circle)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    actualSourceAnnulusPoint d c t ∈ PuncturedSource d := by
  have hR := actualSourceAnnulusRadius_pos d ht
  have hgap : 0 < 1 - (punctureGeometry d).radius -
      ‖(punctureGeometry d).center‖ := by
    linarith [(punctureGeometry d).margin]
  have hu : ‖actualSourceAnnulusPoint d c t‖ ≤
      (1 - t) * ‖(punctureGeometry d).center‖ + actualSourceAnnulusRadius d t := by
    simpa only [actualSourceAnnulusPoint, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_pos hR,
      circlePoint_norm, mul_one] using
      norm_add_le ((1 - t) • (punctureGeometry d).center)
        (actualSourceAnnulusRadius d t • circlePoint c)
  have hout : ‖actualSourceAnnulusPoint d c t‖ ≤ 1 := by
    dsimp only [actualSourceAnnulusRadius] at hu
    nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) hgap.le]
  have heq : actualSourceAnnulusRadius d t • circlePoint c -
      t • (punctureGeometry d).center =
      actualSourceAnnulusPoint d c t - (punctureGeometry d).center := by
    dsimp only [actualSourceAnnulusPoint]
    module
  have hl := norm_sub_norm_le (actualSourceAnnulusRadius d t • circlePoint c)
    (t • (punctureGeometry d).center)
  rw [heq] at hl
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hR,
    abs_of_nonneg ht.1, circlePoint_norm, mul_one] at hl
  have hin : (punctureGeometry d).radius ≤
      ‖actualSourceAnnulusPoint d c t - (punctureGeometry d).center‖ := by
    dsimp only [actualSourceAnnulusRadius] at hl
    nlinarith [mul_nonneg ht.1 hgap.le]
  change actualSourceAnnulusPoint d c t ∈ closedD2 ∧
    actualSourceAnnulusPoint d c t ∉ Metric.ball (punctureGeometry d).center
      (punctureGeometry d).radius
  constructor
  · simpa only [closedD2, Metric.mem_closedBall, dist_zero_right] using hout
  · simpa only [Metric.mem_ball, dist_eq_norm, not_lt] using hin

/-- Signed distance to the actual moving circle. -/
def actualSourceAnnulusResidual (d : ImmersedDisk K) (x : E2) (t : ℝ) : ℝ :=
  ‖x - (1 - t) • (punctureGeometry d).center‖ - actualSourceAnnulusRadius d t

theorem actualSourceAnnulusResidual_continuous (d : ImmersedDisk K) (x : E2) :
    Continuous (actualSourceAnnulusResidual d x) := by
  unfold actualSourceAnnulusResidual actualSourceAnnulusRadius
  exact (continuous_const.sub ((continuous_const.sub continuous_id).smul
    continuous_const)).norm.sub
      (continuous_const.add (continuous_const.mul continuous_id))

/-- The original strict source margin proves uniqueness, even on all real t. -/
theorem actualSourceAnnulusResidual_strictAnti (d : ImmersedDisk K) (x : E2) :
    StrictAnti (actualSourceAnnulusResidual d x) := by
  intro s t hst
  have hgap : 0 < 1 - (punctureGeometry d).radius -
      ‖(punctureGeometry d).center‖ := by
    linarith [(punctureGeometry d).margin]
  have hnorm := norm_sub_norm_le
    (x - (1 - t) • (punctureGeometry d).center)
    (x - (1 - s) • (punctureGeometry d).center)
  have heq : (x - (1 - t) • (punctureGeometry d).center) -
      (x - (1 - s) • (punctureGeometry d).center) =
      (t - s) • (punctureGeometry d).center := by module
  rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hst)] at hnorm
  dsimp only [actualSourceAnnulusResidual, actualSourceAnnulusRadius]
  nlinarith [mul_pos (sub_pos.mpr hst) hgap]

theorem actualSourceAnnulusResidual_point (d : ImmersedDisk K) (c : Circle)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    actualSourceAnnulusResidual d (actualSourceAnnulusPoint d c t) t = 0 := by
  have hR := actualSourceAnnulusRadius_pos d ht
  simp only [actualSourceAnnulusResidual, actualSourceAnnulusPoint,
    add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hR,
    circlePoint_norm, mul_one, sub_self]

/-- The exact source inequalities provide the two IVT endpoint signs. -/
theorem actualSourceAnnulusResidual_exists_zero (d : ImmersedDisk K)
    (x : PuncturedSource d) :
    ∃ t ∈ Icc (0 : ℝ) 1, actualSourceAnnulusResidual d (x : E2) t = 0 := by
  have hxout : ‖(x : E2)‖ ≤ 1 := by
    simpa only [closedD2, Metric.mem_closedBall, dist_zero_right] using x.property.1
  have hxin : (punctureGeometry d).radius ≤
      ‖(x : E2) - (punctureGeometry d).center‖ := by
    simpa only [Metric.mem_ball, dist_eq_norm, not_lt] using x.property.2
  have h0 : 0 ≤ actualSourceAnnulusResidual d (x : E2) 0 := by
    simp only [actualSourceAnnulusResidual, actualSourceAnnulusRadius,
      sub_zero, one_smul, mul_zero, add_zero]
    linarith
  have h1 : actualSourceAnnulusResidual d (x : E2) 1 ≤ 0 := by
    simp only [actualSourceAnnulusResidual, actualSourceAnnulusRadius,
      sub_self, zero_smul, sub_zero, mul_one]
    linarith
  have hv := intermediate_value_Icc' (show (0 : ℝ) ≤ 1 by norm_num)
    (actualSourceAnnulusResidual_continuous d (x : E2)).continuousOn
    (show (0 : ℝ) ∈ Icc (actualSourceAnnulusResidual d (x : E2) 1)
      (actualSourceAnnulusResidual d (x : E2) 0) from ⟨h1, h0⟩)
  exact hv

/-- The fixed compact source itself, not a replacement annulus type. -/
def actualSourceAnnulusParametrization (d : ImmersedDisk K)
    (z : Circle × ClosedAnnulusTime) : PuncturedSource d :=
  ⟨actualSourceAnnulusPoint d z.1 (z.2 : ℝ),
    actualSourceAnnulusPoint_mem d z.1 z.2.property⟩

theorem actualSourceAnnulusParametrization_continuous (d : ImmersedDisk K) :
    Continuous (actualSourceAnnulusParametrization d) := by
  have ht : Continuous (fun z : Circle × ClosedAnnulusTime => (z.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have hc : Continuous (fun z : Circle × ClosedAnnulusTime => circlePoint z.1) :=
    KnotHolonomy.Family.KnotBoundaryTorus.circleCoordinates_contMDiff.continuous.comp
      continuous_fst
  apply Continuous.subtype_mk
  change Continuous (fun z : Circle × ClosedAnnulusTime =>
    (1 - (z.2 : ℝ)) • (punctureGeometry d).center +
      ((punctureGeometry d).radius + (1 - (punctureGeometry d).radius) *
        (z.2 : ℝ)) • circlePoint z.1)
  exact ((continuous_const.sub ht).smul continuous_const).add
    ((continuous_const.add (continuous_const.mul ht)).smul hc)

theorem actualSourceAnnulusParametrization_injective (d : ImmersedDisk K) :
    Injective (actualSourceAnnulusParametrization d) := by
  rintro ⟨c, t⟩ ⟨e, s⟩ h
  have hv : actualSourceAnnulusPoint d c (t : ℝ) =
      actualSourceAnnulusPoint d e (s : ℝ) := congrArg Subtype.val h
  have htime : (t : ℝ) = (s : ℝ) := by
    apply (actualSourceAnnulusResidual_strictAnti d
      (actualSourceAnnulusPoint d c (t : ℝ))).injective
    calc
      actualSourceAnnulusResidual d (actualSourceAnnulusPoint d c (t : ℝ))
          (t : ℝ) = 0 := actualSourceAnnulusResidual_point d c t.property
      _ = actualSourceAnnulusResidual d (actualSourceAnnulusPoint d c (t : ℝ))
          (s : ℝ) := by
        rw [hv]
        exact (actualSourceAnnulusResidual_point d e s.property).symm
  have hts : t = s := Subtype.ext htime
  subst s
  have hce : c = e := by
    apply KnotHolonomy.Family.KnotBoundaryTorus.circleCoordinates_injective
    apply smul_right_injective E2 (actualSourceAnnulusRadius_pos d t.property).ne'
    exact add_left_cancel hv
  exact Prod.ext hce rfl

theorem actualSourceAnnulusParametrization_surjective (d : ImmersedDisk K) :
    Surjective (actualSourceAnnulusParametrization d) := by
  intro x
  obtain ⟨t, ht, hzero⟩ := actualSourceAnnulusResidual_exists_zero d x
  have hR := actualSourceAnnulusRadius_pos d ht
  have hnorm : ‖(x : E2) - (1 - t) • (punctureGeometry d).center‖ =
      actualSourceAnnulusRadius d t := sub_eq_zero.mp hzero
  have hunit : ‖(actualSourceAnnulusRadius d t)⁻¹ •
      ((x : E2) - (1 - t) • (punctureGeometry d).center)‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hR, hnorm]
    exact inv_mul_cancel₀ hR.ne'
  obtain ⟨c, hc⟩ := exists_circlePoint_of_norm_eq_one _ hunit
  refine ⟨(c, ⟨t, ht⟩), Subtype.ext ?_⟩
  change actualSourceAnnulusPoint d c t = (x : E2)
  rw [actualSourceAnnulusPoint, hc, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  abel

theorem actualSourceAnnulusParametrization_outer (d : ImmersedDisk K) (c : Circle) :
    actualSourceAnnulusParametrization d (c, closedAnnulusTimeOne) =
      outerSourceCircle d c := by
  apply Subtype.ext
  simp [actualSourceAnnulusParametrization, actualSourceAnnulusPoint,
    actualSourceAnnulusRadius, closedAnnulusTimeOne, outerSourceCircle]

theorem actualSourceAnnulusParametrization_inner (d : ImmersedDisk K) (c : Circle) :
    actualSourceAnnulusParametrization d (c, closedAnnulusTimeZero) =
      innerSourceCircle d c := by
  apply Subtype.ext
  simp [actualSourceAnnulusParametrization, actualSourceAnnulusPoint,
    actualSourceAnnulusRadius, closedAnnulusTimeZero, innerSourceCircle, innerSource]

/-- Compactness is used only for the continuous inverse of this proved bijection. -/
def actualSourceAnnulusParametrizationHomeomorph (d : ImmersedDisk K) :
    (Circle × ClosedAnnulusTime) ≃ₜ PuncturedSource d :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (actualSourceAnnulusParametrization d)
      ⟨actualSourceAnnulusParametrization_injective d,
        actualSourceAnnulusParametrization_surjective d⟩)
    (actualSourceAnnulusParametrization_continuous d)

theorem actualSourceAnnulusParametrizationHomeomorph_apply (d : ImmersedDisk K)
    (z : Circle × ClosedAnnulusTime) :
    actualSourceAnnulusParametrizationHomeomorph d z =
      actualSourceAnnulusParametrization d z := rfl

def actualSourceAnnulusHomeomorph (d : ImmersedDisk K) :
    PuncturedSource d ≃ₜ (Circle × ClosedAnnulusTime) :=
  (actualSourceAnnulusParametrizationHomeomorph d).symm

theorem actualSourceAnnulusHomeomorph_outer (d : ImmersedDisk K) (c : Circle) :
    actualSourceAnnulusHomeomorph d (outerSourceCircle d c) =
      (c, closedAnnulusTimeOne) := by
  change (actualSourceAnnulusParametrizationHomeomorph d).symm
    (outerSourceCircle d c) = (c, closedAnnulusTimeOne)
  apply (actualSourceAnnulusParametrizationHomeomorph d).injective
  rw [Homeomorph.apply_symm_apply, actualSourceAnnulusParametrizationHomeomorph_apply]
  exact (actualSourceAnnulusParametrization_outer d c).symm

theorem actualSourceAnnulusHomeomorph_inner (d : ImmersedDisk K) (c : Circle) :
    actualSourceAnnulusHomeomorph d (innerSourceCircle d c) =
      (c, closedAnnulusTimeZero) := by
  change (actualSourceAnnulusParametrizationHomeomorph d).symm
    (innerSourceCircle d c) = (c, closedAnnulusTimeZero)
  apply (actualSourceAnnulusParametrizationHomeomorph d).injective
  rw [Homeomorph.apply_symm_apply, actualSourceAnnulusParametrizationHomeomorph_apply]
  exact (actualSourceAnnulusParametrization_inner d c).symm

/-- The original quantified source-annulus output, with both literal boundaries. -/
theorem actualOriginalSourceAnnulusGoal : Completion.SourceAnnulusGoal := by
  intro K d
  exact ⟨actualSourceAnnulusHomeomorph d,
    actualSourceAnnulusHomeomorph_outer d,
    actualSourceAnnulusHomeomorph_inner d⟩

end KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulus

end
end

/- Exact original non-import body 2. -/
section

/-!
An actual topological cylinder on the original completed surface quotient.

The compact source coordinates are supplied by NativeActualSourceAnnulus,
not by assuming SourceAnnulusGoal. On the original attached ends the real
coordinate is -t on the inner end and 1+t on the outer end. Both statements
include the original time zero. The inverse is glued over the THREE closed
regions y<=0, 0<=y<=1, and 1<=y using the literal quotient seam identities.

The given smooth structure G is not used or replaced. No smoothness of this
homeomorphism, no ambient bundle trivialization, and no NormalReduction is
claimed. The imported source-annulus candidate must be qualified, or included
byte-for-byte in an approved common owner, before this candidate is executed.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Topology
open scoped Topology
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 Completion
open KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulus

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261026.NativeActualCompletedSurfaceCylinder.actualSourceBoundary_cases,
    `KnotHolonomy.ContractRevision20261026.NativeActualCompletedSurfaceCylinder.actualCompletedCylinderPieces,
    `KnotHolonomy.ContractRevision20261026.NativeActualCompletedSurfaceCylinder.actualCompletedCylinderPieces_respects,
    `KnotHolonomy.ContractRevision20261026.NativeActualCompletedSurfaceCylinder.actualCompletedSurfaceCoordinates,
    `KnotHolonomy.ContractRevision20261026.NativeActualCompletedSurfaceCylinder.actualCompletedSurfaceCoordinates_core,
    `KnotHolonomy.ContractRevision20261026.NativeActualCompletedSurfaceCylinder.actualCompletedSurfaceCoordinates_outerEnd,
    `KnotHolonomy.ContractRevision20261026.NativeActualCompletedSurfaceCylinder.actualCompletedSurfaceCoordinates_innerEnd,
    `KnotHolonomy.ContractRevision20261026.NativeActualCompletedSurfaceCylinder.actualCompletedCylinderPieces_continuous,
    `KnotHolonomy.ContractRevision20261026.NativeActualCompletedSurfaceCylinder.actualCompletedSurfaceCoordinates_continuous,
    `KnotHolonomy.ContractRevision20261026.NativeActualCompletedSurfaceCylinder.actualCylinderNonnegativeTime,
    `KnotHolonomy.ContractRevision20261026.NativeActualCompletedSurfaceCylinder.actualCylinderNonnegativeTime_continuous,
    `KnotHolonomy.ContractRevision20261026.NativeActualCompletedSurfaceCylinder.actualCylinderCompactTime,
    `KnotHolonomy.ContractRevision20261026.NativeActualCompletedSurfaceCylinder.actualCylinderCompactTime_continuous,
    `KnotHolonomy.ContractRevision20261026.NativeActualCompletedSurfaceCylinder.actualCylinderCompactTime_of_mem,
    `KnotHolonomy.ContractRevision20261026.NativeActualCompletedSurfaceCylinder.actualCylinderInnerBranch,
    `KnotHolonomy.ContractRevision20261026.NativeActualCompletedSurfaceCylinder.actualCylinderCoreBranch,
    `KnotHolonomy.ContractRevision20261026.NativeActualCompletedSurfaceCylinder.actualCylinderOuterBranch,
    `KnotHolonomy.ContractRevision20261026.NativeActualCompletedSurfaceCylinder.actualCylinderBranches_continuous,
    `KnotHolonomy.ContractRevision20261026.NativeActualCompletedSurfaceCylinder.actualCylinder_inner_seam,
    `KnotHolonomy.ContractRevision20261026.NativeActualCompletedSurfaceCylinder.actualCylinder_outer_seam,
    `KnotHolonomy.ContractRevision20261026.NativeActualCompletedSurfaceCylinder.actualCompletedSurfaceInverse,
    `KnotHolonomy.ContractRevision20261026.NativeActualCompletedSurfaceCylinder.actualCompletedSurfaceInverse_inner,
    `KnotHolonomy.ContractRevision20261026.NativeActualCompletedSurfaceCylinder.actualCompletedSurfaceInverse_middle,
    `KnotHolonomy.ContractRevision20261026.NativeActualCompletedSurfaceCylinder.actualCompletedSurfaceInverse_outer,
    `KnotHolonomy.ContractRevision20261026.NativeActualCompletedSurfaceCylinder.actualCompletedSurfaceInverse_continuous,
    `KnotHolonomy.ContractRevision20261026.NativeActualCompletedSurfaceCylinder.actualCompletedSurfaceInverse_core,
    `KnotHolonomy.ContractRevision20261026.NativeActualCompletedSurfaceCylinder.actualCompletedSurfaceInverse_outerEnd,
    `KnotHolonomy.ContractRevision20261026.NativeActualCompletedSurfaceCylinder.actualCompletedSurfaceInverse_innerEnd,
    `KnotHolonomy.ContractRevision20261026.NativeActualCompletedSurfaceCylinder.actualCompletedSurfaceInverse_coordinates,
    `KnotHolonomy.ContractRevision20261026.NativeActualCompletedSurfaceCylinder.actualCompletedSurfaceCoordinates_inverse,
    `KnotHolonomy.ContractRevision20261026.NativeActualCompletedSurfaceCylinder.actualCompletedSurfaceCylinder,
    `KnotHolonomy.ContractRevision20261026.NativeActualCompletedSurfaceCylinder.actualCompletedSurfaceCylinder_core,
    `KnotHolonomy.ContractRevision20261026.NativeActualCompletedSurfaceCylinder.actualCompletedSurfaceCylinder_outerEnd,
    `KnotHolonomy.ContractRevision20261026.NativeActualCompletedSurfaceCylinder.actualCompletedSurfaceCylinder_innerEnd
  ] do
    if env.contains name then
      throwError "Actual completed-surface-cylinder declaration already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261026.NativeActualCompletedSurfaceCylinder

variable {K : Representative}

/-- The actual intrinsic boundary consists of the two original parametrizations. -/
theorem actualSourceBoundary_cases (d : ImmersedDisk K) (a : SourceBoundary d) :
    (∃ c : Circle, a = outerSourceBoundary d c) ∨
      (∃ c : Circle, a = innerSourceBoundary d c) := by
  have ha : a.val ∈ range (outerSourceCircle d) ∪ range (innerSourceCircle d) := by
    rw [source_boundary_parametrizations]
    exact a.property
  rcases ha with ⟨c, hc⟩ | ⟨c, hc⟩
  · exact Or.inl ⟨c, Subtype.ext hc.symm⟩
  · exact Or.inr ⟨c, Subtype.ext hc.symm⟩

/-- On a boundary point its compact coordinate u is 0 or 1; the polynomial
u+(2u-1)t simultaneously gives the two literal attached end coordinates. -/
def actualCompletedCylinderPieces (d : ImmersedDisk K) :
    Pieces (PuncturedSource d) (SourceBoundary d) → Circle × ℝ
  | Sum.inl p =>
      ((actualSourceAnnulusHomeomorph d p).1,
        ((actualSourceAnnulusHomeomorph d p).2 : ℝ))
  | Sum.inr z =>
      ((actualSourceAnnulusHomeomorph d z.1.val).1,
        ((actualSourceAnnulusHomeomorph d z.1.val).2 : ℝ) +
          (2 * ((actualSourceAnnulusHomeomorph d z.1.val).2 : ℝ) - 1) *
            (z.2 : ℝ))

theorem actualCompletedCylinderPieces_respects (d : ImmersedDisk K)
    {x y : Pieces (PuncturedSource d) (SourceBoundary d)}
    (h : Relation.EqvGen (seam (SourceBoundary d)) x y) :
    actualCompletedCylinderPieces d x = actualCompletedCylinderPieces d y := by
  induction h with
  | rel x y h =>
      obtain ⟨a, rfl, rfl⟩ := h
      simp only [actualCompletedCylinderPieces, endTimeZero, mul_zero, add_zero]
  | refl x => rfl
  | symm x y h ih => exact ih.symm
  | trans x y z hxy hyz ihxy ihyz => exact ihxy.trans ihyz

def actualCompletedSurfaceCoordinates (d : ImmersedDisk K) : Surface d → Circle × ℝ :=
  Quotient.lift (actualCompletedCylinderPieces d)
    (fun _ _ h => actualCompletedCylinderPieces_respects d h)

theorem actualCompletedSurfaceCoordinates_core (d : ImmersedDisk K)
    (p : PuncturedSource d) :
    actualCompletedSurfaceCoordinates d (surfaceCore d p) =
      ((actualSourceAnnulusHomeomorph d p).1,
        ((actualSourceAnnulusHomeomorph d p).2 : ℝ)) := rfl

theorem actualCompletedSurfaceCoordinates_outerEnd (d : ImmersedDisk K)
    (c : Circle) (t : EndTime) :
    actualCompletedSurfaceCoordinates d (outerSurfaceEnd d (c, t)) =
      (c, 1 + (t : ℝ)) := by
  change ((actualSourceAnnulusHomeomorph d (outerSourceCircle d c)).1,
    ((actualSourceAnnulusHomeomorph d (outerSourceCircle d c)).2 : ℝ) +
      (2 * ((actualSourceAnnulusHomeomorph d (outerSourceCircle d c)).2 : ℝ) - 1) *
        (t : ℝ)) = _
  rw [actualSourceAnnulusHomeomorph_outer]
  change (c, (1 : ℝ) + (2 * (1 : ℝ) - 1) * (t : ℝ)) = (c, 1 + (t : ℝ))
  apply Prod.ext
  · rfl
  · ring

theorem actualCompletedSurfaceCoordinates_innerEnd (d : ImmersedDisk K)
    (c : Circle) (t : EndTime) :
    actualCompletedSurfaceCoordinates d (innerSurfaceEnd d (c, t)) =
      (c, -(t : ℝ)) := by
  change ((actualSourceAnnulusHomeomorph d (innerSourceCircle d c)).1,
    ((actualSourceAnnulusHomeomorph d (innerSourceCircle d c)).2 : ℝ) +
      (2 * ((actualSourceAnnulusHomeomorph d (innerSourceCircle d c)).2 : ℝ) - 1) *
        (t : ℝ)) = _
  rw [actualSourceAnnulusHomeomorph_inner]
  simp [closedAnnulusTimeZero]

theorem actualCompletedCylinderPieces_continuous (d : ImmersedDisk K) :
    Continuous (actualCompletedCylinderPieces d) := by
  apply continuous_sum_dom.mpr
  constructor
  · change Continuous (fun p : PuncturedSource d =>
      ((actualSourceAnnulusHomeomorph d p).1,
        ((actualSourceAnnulusHomeomorph d p).2 : ℝ)))
    exact (actualSourceAnnulusHomeomorph d).continuous.fst.prodMk
      (continuous_subtype_val.comp (actualSourceAnnulusHomeomorph d).continuous.snd)
  · have he : Continuous (fun z : SourceBoundary d × EndTime =>
        actualSourceAnnulusHomeomorph d z.1.val) :=
      (actualSourceAnnulusHomeomorph d).continuous.comp
        (continuous_subtype_val.comp continuous_fst)
    have hu : Continuous (fun z : SourceBoundary d × EndTime =>
        ((actualSourceAnnulusHomeomorph d z.1.val).2 : ℝ)) :=
      continuous_subtype_val.comp he.snd
    have ht : Continuous (fun z : SourceBoundary d × EndTime => (z.2 : ℝ)) :=
      continuous_subtype_val.comp continuous_snd
    change Continuous (fun z : SourceBoundary d × EndTime =>
      ((actualSourceAnnulusHomeomorph d z.1.val).1,
        ((actualSourceAnnulusHomeomorph d z.1.val).2 : ℝ) +
          (2 * ((actualSourceAnnulusHomeomorph d z.1.val).2 : ℝ) - 1) *
            (z.2 : ℝ)))
    exact he.fst.prodMk (hu.add (((continuous_const.mul hu).sub continuous_const).mul ht))

theorem actualCompletedSurfaceCoordinates_continuous (d : ImmersedDisk K) :
    Continuous (actualCompletedSurfaceCoordinates d) :=
  (actualCompletedCylinderPieces_continuous d).quotient_lift
    (fun _ _ h => actualCompletedCylinderPieces_respects d h)

/-- A total clamping map used only to give globally continuous representatives
of each branch; it does not change any literal end or compact coordinate. -/
def actualCylinderNonnegativeTime (t : ℝ) : EndTime :=
  ⟨max 0 t, by
    change (0 : ℝ) ≤ max 0 t
    exact le_max_left _ _⟩

theorem actualCylinderNonnegativeTime_continuous :
    Continuous actualCylinderNonnegativeTime := by
  apply Continuous.subtype_mk
  exact (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ))).max
    (continuous_id : Continuous (fun t : ℝ => t))

def actualCylinderCompactTime (t : ℝ) : ClosedAnnulusTime :=
  ⟨max 0 (min 1 t), le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem actualCylinderCompactTime_continuous : Continuous actualCylinderCompactTime := by
  apply Continuous.subtype_mk
  exact continuous_const.max (continuous_const.min continuous_id)

theorem actualCylinderCompactTime_of_mem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    actualCylinderCompactTime t = ⟨t, ht⟩ := by
  apply Subtype.ext
  change max 0 (min 1 t) = t
  rw [min_eq_right ht.2, max_eq_right ht.1]

def actualCylinderInnerBranch (d : ImmersedDisk K) (z : Circle × ℝ) : Surface d :=
  innerSurfaceEnd d (z.1, actualCylinderNonnegativeTime (-z.2))

def actualCylinderCoreBranch (d : ImmersedDisk K) (z : Circle × ℝ) : Surface d :=
  surfaceCore d ((actualSourceAnnulusHomeomorph d).symm (z.1, actualCylinderCompactTime z.2))

def actualCylinderOuterBranch (d : ImmersedDisk K) (z : Circle × ℝ) : Surface d :=
  outerSurfaceEnd d (z.1, actualCylinderNonnegativeTime (z.2 - 1))

theorem actualCylinderBranches_continuous (d : ImmersedDisk K) :
    Continuous (actualCylinderInnerBranch d) ∧
      Continuous (actualCylinderCoreBranch d) ∧ Continuous (actualCylinderOuterBranch d) := by
  have hbInner : Continuous (innerSourceBoundary d) := by
    apply Continuous.subtype_mk
    exact (innerSourceCircle_smooth d).continuous
  have hbOuter : Continuous (outerSourceBoundary d) := by
    apply Continuous.subtype_mk
    exact (outerSourceCircle_smooth d).continuous
  have hInner : Continuous (innerSurfaceEnd d) :=
    (endMap_continuous (SourceBoundary d)).comp
      ((hbInner.comp continuous_fst).prodMk continuous_snd)
  have hOuter : Continuous (outerSurfaceEnd d) :=
    (endMap_continuous (SourceBoundary d)).comp
      ((hbOuter.comp continuous_fst).prodMk continuous_snd)
  refine ⟨?_, ?_, ?_⟩
  · exact hInner.comp (continuous_fst.prodMk
      (actualCylinderNonnegativeTime_continuous.comp continuous_snd.neg))
  · exact (core_continuous (SourceBoundary d)).comp
      ((actualSourceAnnulusHomeomorph d).symm.continuous.comp
        (continuous_fst.prodMk (actualCylinderCompactTime_continuous.comp continuous_snd)))
  · exact hOuter.comp (continuous_fst.prodMk
      (actualCylinderNonnegativeTime_continuous.comp (continuous_snd.sub continuous_const)))

theorem actualCylinder_inner_seam (d : ImmersedDisk K) (c : Circle) :
    actualCylinderInnerBranch d (c, 0) = actualCylinderCoreBranch d (c, 0) := by
  have hc : (actualSourceAnnulusHomeomorph d).symm (c, closedAnnulusTimeZero) =
      innerSourceCircle d c := by
    change actualSourceAnnulusParametrizationHomeomorph d (c, closedAnnulusTimeZero) = _
    rw [actualSourceAnnulusParametrizationHomeomorph_apply,
      actualSourceAnnulusParametrization_inner]
  have ht : actualCylinderNonnegativeTime (-(0 : ℝ)) = endTimeZero := by
    apply Subtype.ext
    simp [actualCylinderNonnegativeTime, endTimeZero]
  have hu : actualCylinderCompactTime (0 : ℝ) = closedAnnulusTimeZero := by
    apply Subtype.ext
    simp [actualCylinderCompactTime, closedAnnulusTimeZero]
  change innerSurfaceEnd d (c, actualCylinderNonnegativeTime (-(0 : ℝ))) =
    surfaceCore d ((actualSourceAnnulusHomeomorph d).symm (c, actualCylinderCompactTime 0))
  rw [ht, hu, hc]
  exact (core_eq_end_zero (SourceBoundary d) (innerSourceBoundary d c)).symm

theorem actualCylinder_outer_seam (d : ImmersedDisk K) (c : Circle) :
    actualCylinderCoreBranch d (c, 1) = actualCylinderOuterBranch d (c, 1) := by
  have hc : (actualSourceAnnulusHomeomorph d).symm (c, closedAnnulusTimeOne) =
      outerSourceCircle d c := by
    change actualSourceAnnulusParametrizationHomeomorph d (c, closedAnnulusTimeOne) = _
    rw [actualSourceAnnulusParametrizationHomeomorph_apply,
      actualSourceAnnulusParametrization_outer]
  have ht : actualCylinderNonnegativeTime ((1 : ℝ) - 1) = endTimeZero := by
    apply Subtype.ext
    simp [actualCylinderNonnegativeTime, endTimeZero]
  have hu : actualCylinderCompactTime (1 : ℝ) = closedAnnulusTimeOne := by
    apply Subtype.ext
    simp [actualCylinderCompactTime, closedAnnulusTimeOne]
  change surfaceCore d ((actualSourceAnnulusHomeomorph d).symm (c, actualCylinderCompactTime 1)) =
    outerSurfaceEnd d (c, actualCylinderNonnegativeTime ((1 : ℝ) - 1))
  rw [ht, hu, hc]
  exact core_eq_end_zero (SourceBoundary d) (outerSourceBoundary d c)

def actualCompletedSurfaceInverse (d : ImmersedDisk K) (z : Circle × ℝ) : Surface d :=
  if z.2 ≤ 0 then actualCylinderInnerBranch d z
  else if z.2 ≤ 1 then actualCylinderCoreBranch d z
  else actualCylinderOuterBranch d z

theorem actualCompletedSurfaceInverse_inner (d : ImmersedDisk K)
    (z : Circle × ℝ) (hz : z.2 ≤ 0) :
    actualCompletedSurfaceInverse d z = actualCylinderInnerBranch d z := by
  rw [actualCompletedSurfaceInverse, if_pos hz]

theorem actualCompletedSurfaceInverse_middle (d : ImmersedDisk K)
    (z : Circle × ℝ) (hz : z.2 ∈ Icc (0 : ℝ) 1) :
    actualCompletedSurfaceInverse d z = actualCylinderCoreBranch d z := by
  by_cases h0 : z.2 ≤ 0
  · rw [actualCompletedSurfaceInverse_inner d z h0]
    have hy : z.2 = 0 := le_antisymm h0 hz.1
    rcases z with ⟨c, y⟩
    dsimp only at hy
    subst y
    exact actualCylinder_inner_seam d c
  · rw [actualCompletedSurfaceInverse, if_neg h0, if_pos hz.2]

theorem actualCompletedSurfaceInverse_outer (d : ImmersedDisk K)
    (z : Circle × ℝ) (hz : 1 ≤ z.2) :
    actualCompletedSurfaceInverse d z = actualCylinderOuterBranch d z := by
  have h0 : ¬z.2 ≤ 0 := by linarith
  rw [actualCompletedSurfaceInverse, if_neg h0]
  by_cases h1 : z.2 ≤ 1
  · rw [if_pos h1]
    have hy : z.2 = 1 := le_antisymm h1 hz
    rcases z with ⟨c, y⟩
    dsimp only at hy
    subst y
    exact actualCylinder_outer_seam d c
  · rw [if_neg h1]

/-- Continuity uses closed pasting at BOTH original quotient seams. -/
theorem actualCompletedSurfaceInverse_continuous (d : ImmersedDisk K) :
    Continuous (actualCompletedSurfaceInverse d) := by
  let A : Set (Circle × ℝ) := {z | z.2 ≤ 0}
  let B : Set (Circle × ℝ) := {z | 0 ≤ z.2 ∧ z.2 ≤ 1}
  let C : Set (Circle × ℝ) := {z | 1 ≤ z.2}
  have hA : IsClosed A := isClosed_le continuous_snd continuous_const
  have hB : IsClosed B :=
    (isClosed_le continuous_const continuous_snd).inter
      (isClosed_le continuous_snd continuous_const)
  have hC : IsClosed C := isClosed_le continuous_const continuous_snd
  have ha : ContinuousOn (actualCompletedSurfaceInverse d) A :=
    (actualCylinderBranches_continuous d).1.continuousOn.congr
      (fun z hz => actualCompletedSurfaceInverse_inner d z hz)
  have hb : ContinuousOn (actualCompletedSurfaceInverse d) B :=
    (actualCylinderBranches_continuous d).2.1.continuousOn.congr
      (fun z hz => actualCompletedSurfaceInverse_middle d z hz)
  have hc : ContinuousOn (actualCompletedSurfaceInverse d) C :=
    (actualCylinderBranches_continuous d).2.2.continuousOn.congr
      (fun z hz => actualCompletedSurfaceInverse_outer d z hz)
  have hcover : (A ∪ B) ∪ C = univ := by
    apply Set.eq_univ_of_forall
    intro z
    by_cases h0 : z.2 ≤ 0
    · exact Or.inl (Or.inl h0)
    · by_cases h1 : z.2 ≤ 1
      · exact Or.inl (Or.inr ⟨le_of_lt (lt_of_not_ge h0), h1⟩)
      · exact Or.inr (le_of_lt (lt_of_not_ge h1))
  have h := (ha.union_of_isClosed hb hA hB).union_of_isClosed hc (hA.union hB) hC
  rw [hcover] at h
  exact continuousOn_univ.mp h

theorem actualCompletedSurfaceInverse_core (d : ImmersedDisk K) (p : PuncturedSource d) :
    actualCompletedSurfaceInverse d
      ((actualSourceAnnulusHomeomorph d p).1,
        ((actualSourceAnnulusHomeomorph d p).2 : ℝ)) = surfaceCore d p := by
  rw [actualCompletedSurfaceInverse_middle d _ (actualSourceAnnulusHomeomorph d p).2.property]
  change surfaceCore d ((actualSourceAnnulusHomeomorph d).symm
    ((actualSourceAnnulusHomeomorph d p).1,
      actualCylinderCompactTime ((actualSourceAnnulusHomeomorph d p).2 : ℝ))) = _
  have ht : actualCylinderCompactTime ((actualSourceAnnulusHomeomorph d p).2 : ℝ) =
      (actualSourceAnnulusHomeomorph d p).2 :=
    actualCylinderCompactTime_of_mem _ (actualSourceAnnulusHomeomorph d p).2.property
  rw [ht]
  change surfaceCore d ((actualSourceAnnulusHomeomorph d).symm
    (actualSourceAnnulusHomeomorph d p)) = _
  rw [Homeomorph.symm_apply_apply]

theorem actualCompletedSurfaceInverse_outerEnd (d : ImmersedDisk K)
    (c : Circle) (t : EndTime) :
    actualCompletedSurfaceInverse d (c, 1 + (t : ℝ)) = outerSurfaceEnd d (c, t) := by
  rw [actualCompletedSurfaceInverse_outer d _ (by dsimp; linarith [t.property])]
  change outerSurfaceEnd d (c, actualCylinderNonnegativeTime (1 + (t : ℝ) - 1)) = _
  have ht : actualCylinderNonnegativeTime (1 + (t : ℝ) - 1) = t := by
    apply Subtype.ext
    change max 0 (1 + (t : ℝ) - 1) = (t : ℝ)
    rw [show 1 + (t : ℝ) - 1 = (t : ℝ) by ring, max_eq_right t.property]
  rw [ht]

theorem actualCompletedSurfaceInverse_innerEnd (d : ImmersedDisk K)
    (c : Circle) (t : EndTime) :
    actualCompletedSurfaceInverse d (c, -(t : ℝ)) = innerSurfaceEnd d (c, t) := by
  rw [actualCompletedSurfaceInverse_inner d _ (neg_nonpos.mpr t.property)]
  change innerSurfaceEnd d (c, actualCylinderNonnegativeTime (-(-(t : ℝ)))) = _
  have ht : actualCylinderNonnegativeTime (-(-(t : ℝ))) = t := by
    apply Subtype.ext
    change max 0 (-(-(t : ℝ))) = (t : ℝ)
    rw [neg_neg, max_eq_right t.property]
  rw [ht]

theorem actualCompletedSurfaceInverse_coordinates (d : ImmersedDisk K) (p : Surface d) :
    actualCompletedSurfaceInverse d (actualCompletedSurfaceCoordinates d p) = p := by
  refine Quotient.inductionOn p ?_
  intro x
  cases x with
  | inl p =>
      change actualCompletedSurfaceInverse d
        (actualCompletedSurfaceCoordinates d (surfaceCore d p)) = surfaceCore d p
      rw [actualCompletedSurfaceCoordinates_core]
      exact actualCompletedSurfaceInverse_core d p
  | inr z =>
      rcases z with ⟨a, t⟩
      rcases actualSourceBoundary_cases d a with ⟨c, rfl⟩ | ⟨c, rfl⟩
      · change actualCompletedSurfaceInverse d
          (actualCompletedSurfaceCoordinates d (outerSurfaceEnd d (c, t))) =
          outerSurfaceEnd d (c, t)
        rw [actualCompletedSurfaceCoordinates_outerEnd]
        exact actualCompletedSurfaceInverse_outerEnd d c t
      · change actualCompletedSurfaceInverse d
          (actualCompletedSurfaceCoordinates d (innerSurfaceEnd d (c, t))) =
          innerSurfaceEnd d (c, t)
        rw [actualCompletedSurfaceCoordinates_innerEnd]
        exact actualCompletedSurfaceInverse_innerEnd d c t

theorem actualCompletedSurfaceCoordinates_inverse (d : ImmersedDisk K) (z : Circle × ℝ) :
    actualCompletedSurfaceCoordinates d (actualCompletedSurfaceInverse d z) = z := by
  by_cases h0 : z.2 ≤ 0
  · rw [actualCompletedSurfaceInverse_inner d z h0]
    change actualCompletedSurfaceCoordinates d
      (innerSurfaceEnd d (z.1, actualCylinderNonnegativeTime (-z.2))) = z
    rw [actualCompletedSurfaceCoordinates_innerEnd]
    apply Prod.ext
    · rfl
    · change -max 0 (-z.2) = z.2
      rw [max_eq_right (neg_nonneg.mpr h0), neg_neg]
  · by_cases h1 : z.2 ≤ 1
    · have hmid : z.2 ∈ Icc (0 : ℝ) 1 := ⟨le_of_lt (lt_of_not_ge h0), h1⟩
      rw [actualCompletedSurfaceInverse_middle d z hmid]
      change actualCompletedSurfaceCoordinates d
        (surfaceCore d ((actualSourceAnnulusHomeomorph d).symm
          (z.1, actualCylinderCompactTime z.2))) = z
      rw [actualCompletedSurfaceCoordinates_core, Homeomorph.apply_symm_apply]
      apply Prod.ext
      · rfl
      · change max 0 (min 1 z.2) = z.2
        rw [min_eq_right h1, max_eq_right hmid.1]
    · rw [actualCompletedSurfaceInverse_outer d z (le_of_lt (lt_of_not_ge h1))]
      change actualCompletedSurfaceCoordinates d
        (outerSurfaceEnd d (z.1, actualCylinderNonnegativeTime (z.2 - 1))) = z
      rw [actualCompletedSurfaceCoordinates_outerEnd]
      apply Prod.ext
      · rfl
      · change 1 + max 0 (z.2 - 1) = z.2
        rw [max_eq_right (by linarith : 0 ≤ z.2 - 1)]
        ring

/-- The same completed quotient is homeomorphic to a cylinder with the two
original end parametrizations; no claim about G's smooth charts is made. -/
def actualCompletedSurfaceCylinder (d : ImmersedDisk K) : Surface d ≃ₜ (Circle × ℝ) where
  toFun := actualCompletedSurfaceCoordinates d
  invFun := actualCompletedSurfaceInverse d
  left_inv := actualCompletedSurfaceInverse_coordinates d
  right_inv := actualCompletedSurfaceCoordinates_inverse d
  continuous_toFun := actualCompletedSurfaceCoordinates_continuous d
  continuous_invFun := actualCompletedSurfaceInverse_continuous d

theorem actualCompletedSurfaceCylinder_core (d : ImmersedDisk K) (p : PuncturedSource d) :
    actualCompletedSurfaceCylinder d (surfaceCore d p) =
      ((actualSourceAnnulusHomeomorph d p).1,
        ((actualSourceAnnulusHomeomorph d p).2 : ℝ)) := rfl

theorem actualCompletedSurfaceCylinder_outerEnd (d : ImmersedDisk K)
    (c : Circle) (t : EndTime) :
    actualCompletedSurfaceCylinder d (outerSurfaceEnd d (c, t)) =
      (c, 1 + (t : ℝ)) := actualCompletedSurfaceCoordinates_outerEnd d c t

theorem actualCompletedSurfaceCylinder_innerEnd (d : ImmersedDisk K)
    (c : Circle) (t : EndTime) :
    actualCompletedSurfaceCylinder d (innerSurfaceEnd d (c, t)) =
      (c, -(t : ℝ)) := actualCompletedSurfaceCoordinates_innerEnd d c t

end KnotHolonomy.ContractRevision20261026.NativeActualCompletedSurfaceCylinder

end
end
