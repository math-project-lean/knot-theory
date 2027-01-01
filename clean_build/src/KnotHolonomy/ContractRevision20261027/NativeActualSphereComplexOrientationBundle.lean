import KnotHolonomy.ProofContracts20261013.ClassicalPairing
import KnotHolonomy.Topology.CircleAngleWinding
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import KnotHolonomy.FullContracts20261013.ExceptionalPairing
import KnotHolonomy.ContractRevision20261026.NativeActualSourceFundamentalCycleBundle

/-!
The ORIGINAL square winding and physical SphereComplexOrientationGoal.

Four exact individually SOURCE-checked bodies retain the original punctured
square radial map and all four edge clocks, both original physical complex
sphere charts at every center, the literal signed north-plane cube and one
actual global integral two-cycle with its actual relative three-chain at
both charts and every complex center. The radius is the original positive
r=1/2 construction, with every original permutation and simplex point.

The qualified SourceFundamentalCycleBundle stays external as one owner;
none of its existing 67-public or older59-public bodies are copied here.
Creation-time status comments in each exact body are historical. The raw
SOURCE receipts, not these historical comments, control input status.
This assembled owner still requires its own whole SOURCE, all-owned audit,
same-source strict, actual external restoration and separate adoption.

Ambient fundamental four-chains, full original PD/cap/Q, Thom/normal/ambient
characteristic Euler, signature, final intersection, full03.06 and full6-10
remain separate obligations. No winding or orientation premise is added.
-/

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261026.NativeActualSquareBoundaryPositiveWinding.squareRadialVector_real,
    `KnotHolonomy.ContractRevision20261026.NativeActualSquareBoundaryPositiveWinding.squareRadialVector_imag,
    `KnotHolonomy.ContractRevision20261026.NativeActualSquareBoundaryPositiveWinding.actualSquareRadialVector_ne_zero,
    `KnotHolonomy.ContractRevision20261026.NativeActualSquareBoundaryPositiveWinding.actualSquareRadialVector_continuous,
    `KnotHolonomy.ContractRevision20261026.NativeActualSquareBoundaryPositiveWinding.actualSquareRadialMap,
    `KnotHolonomy.ContractRevision20261026.NativeActualSquareBoundaryPositiveWinding.actualSquareRadialMap_coe,
    `KnotHolonomy.ContractRevision20261026.NativeActualSquareBoundaryPositiveWinding.actualSquareRadialMap_exp_arg,
    `KnotHolonomy.ContractRevision20261026.NativeActualSquareBoundaryPositiveWinding.actualSquareBoundaryAngleLift,
    `KnotHolonomy.ContractRevision20261026.NativeActualSquareBoundaryPositiveWinding.actualSquareBoundaryAngleLift_exp,
    `KnotHolonomy.ContractRevision20261026.NativeActualSquareBoundaryPositiveWinding.actualSquareBoundaryPositiveWinding,
    `KnotHolonomy.ContractRevision20261027.NativeActualComplexSphereOutwardCharts.originalComplexSphereOutwardCoordinate,
    `KnotHolonomy.ContractRevision20261027.NativeActualComplexSphereOutwardCharts.originalComplexSphereOutwardCoordinate_norm_sq,
    `KnotHolonomy.ContractRevision20261027.NativeActualComplexSphereOutwardCharts.originalComplexSphereOutwardCoordinate_coordinates,
    `KnotHolonomy.ContractRevision20261027.NativeActualComplexSphereOutwardCharts.originalNorthSphere_outwardInverse,
    `KnotHolonomy.ContractRevision20261027.NativeActualComplexSphereOutwardCharts.originalSphereFlip_eq_halfTurn,
    `KnotHolonomy.ContractRevision20261027.NativeActualComplexSphereOutwardCharts.originalComplexSphereChart_outwardInverse,
    `KnotHolonomy.ContractRevision20261027.NativeActualComplexSphereOutwardCharts.originalComplexSphereChart_outwardSource,
    `KnotHolonomy.ContractRevision20261027.NativeActualComplexSphereOutwardCharts.originalComplexSphereChart_outwardCoordinate,
    `KnotHolonomy.ContractRevision20261027.NativeActualComplexSphereOutwardCharts.originalComplexSpherePoint_outwardClass,
    `KnotHolonomy.ContractRevision20261027.NativeActualNorthPlaneCubeOrientation.originalSquareMidpoint,
    `KnotHolonomy.ContractRevision20261027.NativeActualNorthPlaneCubeOrientation.originalSquareMidpoint_interior,
    `KnotHolonomy.ContractRevision20261027.NativeActualNorthPlaneCubeOrientation.originalOrderedPlaneToNorth,
    `KnotHolonomy.ContractRevision20261027.NativeActualNorthPlaneCubeOrientation.originalNorthSquareMap,
    `KnotHolonomy.ContractRevision20261027.NativeActualNorthPlaneCubeOrientation.originalNorthSquareMap_radial,
    `KnotHolonomy.ContractRevision20261027.NativeActualNorthPlaneCubeOrientation.originalNorthSquareMap_punctured_mapsTo,
    `KnotHolonomy.ContractRevision20261027.NativeActualNorthPlaneCubeOrientation.originalNorthSquareMap_radial_circle,
    `KnotHolonomy.ContractRevision20261027.NativeActualNorthPlaneCubeOrientation.originalNorthSquareRelativeClass,
    `KnotHolonomy.ContractRevision20261027.NativeActualNorthPlaneCubeOrientation.originalNorthSquareRelativeClass_coordinates,
    `KnotHolonomy.ContractRevision20261027.NativeActualNorthPlaneCubeOrientation.originalNorthSquareRelativeClass_positive,
    `KnotHolonomy.ContractRevision20261027.NativeActualNorthPlaneCubeOrientation.originalSquareLocalChain_boundary_supported,
    `KnotHolonomy.ContractRevision20261027.NativeActualNorthPlaneCubeOrientation.originalSquareLocalTwoClass_eq,
    `KnotHolonomy.ContractRevision20261027.NativeActualNorthPlaneCubeOrientation.originalNorthCubeSimplex,
    `KnotHolonomy.ContractRevision20261027.NativeActualNorthPlaneCubeOrientation.originalNorthCubeSimplex_apply,
    `KnotHolonomy.ContractRevision20261027.NativeActualNorthPlaneCubeOrientation.originalNorthSquareMap_chain,
    `KnotHolonomy.ContractRevision20261027.NativeActualNorthPlaneCubeOrientation.originalNorthCubeChain_boundary_supported,
    `KnotHolonomy.ContractRevision20261027.NativeActualNorthPlaneCubeOrientation.originalNorthCubeChain_local_positive,
    `KnotHolonomy.ContractRevision20261027.NativeActualSphereComplexOrientation.originalAbsoluteTwoCycle_class_represents,
    `KnotHolonomy.ContractRevision20261027.NativeActualSphereComplexOrientation.originalAbsoluteTwoCycle_relative_class,
    `KnotHolonomy.ContractRevision20261027.NativeActualSphereComplexOrientation.originalSphereCenteredInverse,
    `KnotHolonomy.ContractRevision20261027.NativeActualSphereComplexOrientation.originalSphereCenteredInverse_coordinate,
    `KnotHolonomy.ContractRevision20261027.NativeActualSphereComplexOrientation.originalSphereCenteredInverse_center,
    `KnotHolonomy.ContractRevision20261027.NativeActualSphereComplexOrientation.originalSphereCenteredInverse_punctured_mapsTo,
    `KnotHolonomy.ContractRevision20261027.NativeActualSphereComplexOrientation.originalSphereLocalNormalization,
    `KnotHolonomy.ContractRevision20261027.NativeActualSphereComplexOrientation.originalSphereLocalNormalization_injective,
    `KnotHolonomy.ContractRevision20261027.NativeActualSphereComplexOrientation.originalSphereCenteredInverse_normalization,
    `KnotHolonomy.ContractRevision20261027.NativeActualSphereComplexOrientation.originalSphereComplexCube,
    `KnotHolonomy.ContractRevision20261027.NativeActualSphereComplexOrientation.originalSphereComplexCube_apply,
    `KnotHolonomy.ContractRevision20261027.NativeActualSphereComplexOrientation.originalSphereComplexCube_boundary_supported,
    `KnotHolonomy.ContractRevision20261027.NativeActualSphereComplexOrientation.originalSphereComplexCube_normalized,
    `KnotHolonomy.ContractRevision20261027.NativeActualSphereComplexOrientation.actualOriginalSphereComplexOrientation
  ] do
    if env.contains name then
      throwError "Existing declaration cannot be replaced: {name}"

section SphereOrientationExactBody01

/-!
Candidate actual independent positive winding of the ORIGINAL square boundary.
The normalized map is fixed by the original ordered x+iy vector.  The literal
lower/right/reversed-upper/reversed-left paths retain their original clocks.
Their actual real-angle lift starts at the lower-left argument and ends exactly
2*pi higher.  A displayed circle rotation homotopy and the ALREADY PROVED
actual angle-covering theorem compare its integer H1 class with the existing
positive loop.  No proved angle-covering result is reproved here.

This file has no winding, local-degree, orientation or fundamental-class input.
Until this exact source has its own receipts it is an UNEXECUTED candidate.
It does not supply the separate SphereComplexOrientation or Thom/Euler goals.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 500000

open Set Function CategoryTheory ContinuousMap
open scoped Topology
open KnotHolonomy.ProofContracts20261013.Classical
open KnotHolonomy.Handoff20261011.IntegralHurewiczTorusLocalCycle
open KnotHolonomy.Handoff20261011.IntegralHurewiczTorusBoundaryLoop
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open KnotHolonomy.Handoff20261011.IntegralHurewiczCircle
open KnotHolonomy.Topology.CircleFundamentalGroup

namespace KnotHolonomy.ContractRevision20261026.NativeActualSquareBoundaryPositiveWinding

@[simp] theorem squareRadialVector_real (p : SquareZ)
    (q : ({p}ᶜ : Set SquareZ)) :
    (squareRadialVector p q).re = (q.1.1 : ℝ) - (p.1 : ℝ) := by
  simp [squareRadialVector]

@[simp] theorem squareRadialVector_imag (p : SquareZ)
    (q : ({p}ᶜ : Set SquareZ)) :
    (squareRadialVector p q).im = (q.1.2 : ℝ) - (p.2 : ℝ) := by
  simp [squareRadialVector]

theorem actualSquareRadialVector_ne_zero (p : SquareZ)
    (q : ({p}ᶜ : Set SquareZ)) : squareRadialVector p q ≠ 0 := by
  intro h
  apply q.2
  apply Prod.ext <;> apply Subtype.ext
  · have he := congrArg Complex.re h
    simpa only [squareRadialVector_real, Complex.zero_re, sub_eq_zero] using he
  · have he := congrArg Complex.im h
    simpa only [squareRadialVector_imag, Complex.zero_im, sub_eq_zero] using he

theorem actualSquareRadialVector_continuous (p : SquareZ) :
    Continuous (squareRadialVector p) := by
  unfold squareRadialVector
  fun_prop

/-- The prescribed actual normalized radial map on the entire punctured square. -/
def actualSquareRadialMap (p : SquareZ) : C(({p}ᶜ : Set SquareZ), Circle) where
  toFun q := ⟨‖squareRadialVector p q‖⁻¹ • squareRadialVector p q, by
    simpa [Submonoid.unitSphere, mem_sphere_zero_iff_norm] using
      (norm_smul_inv_norm (𝕜 := ℝ) (actualSquareRadialVector_ne_zero p q))⟩
  continuous_toFun :=
    (((actualSquareRadialVector_continuous p).norm.inv₀
      (fun q => norm_ne_zero_iff.mpr (actualSquareRadialVector_ne_zero p q))).smul
      (actualSquareRadialVector_continuous p)).subtype_mk _

@[simp] theorem actualSquareRadialMap_coe (p : SquareZ)
    (q : ({p}ᶜ : Set SquareZ)) :
    (actualSquareRadialMap p q : ℂ) =
      ‖squareRadialVector p q‖⁻¹ • squareRadialVector p q := rfl

private theorem coe_exp_arg_normalization (z : ℂ) (hz : z ≠ 0) :
    (Circle.exp z.arg : ℂ) = ‖z‖⁻¹ • z := by
  have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
  rw [Circle.coe_exp, Complex.real_smul, Complex.ofReal_inv]
  calc
    Complex.exp (z.arg * Complex.I) =
        (‖z‖ : ℂ)⁻¹ * ((‖z‖ : ℂ) * Complex.exp (z.arg * Complex.I)) := by
      rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]
    _ = (‖z‖ : ℂ)⁻¹ * z := by rw [Complex.norm_mul_exp_arg_mul_I]

theorem actualSquareRadialMap_exp_arg (p : SquareZ)
    (q : ({p}ᶜ : Set SquareZ)) :
    Circle.exp (squareRadialVector p q).arg = actualSquareRadialMap p q := by
  apply Circle.ext
  exact coe_exp_arg_normalization _ (actualSquareRadialVector_ne_zero p q)

private def cornerAngle (p : SquareZ) (hp : squareInteriorZ p)
    (right top : Bool) : ℝ :=
  (squareRadialVector p (squareCornerZ p hp right top)).arg

private theorem bottom_im_negative (p : SquareZ) (hp : squareInteriorZ p)
    (t : unitInterval) :
    (squareRadialVector p (squareHorizontalPathZ p hp false t)).im < 0 := by
  simpa [squareHorizontalPathZ] using (neg_lt_zero.mpr hp.2.1)

private theorem right_re_positive (p : SquareZ) (hp : squareInteriorZ p)
    (t : unitInterval) :
    0 < (squareRadialVector p (squareVerticalPathZ p hp true t)).re := by
  simpa [squareVerticalPathZ] using (sub_pos.mpr hp.1.2)

private theorem top_im_positive (p : SquareZ) (hp : squareInteriorZ p)
    (t : unitInterval) :
    0 < (squareRadialVector p ((squareHorizontalPathZ p hp true).symm t)).im := by
  simpa [squareHorizontalPathZ, Path.symm_apply] using (sub_pos.mpr hp.2.2)

private theorem neg_left_re_positive (p : SquareZ) (hp : squareInteriorZ p)
    (t : unitInterval) :
    0 < (-squareRadialVector p ((squareVerticalPathZ p hp false).symm t)).re := by
  simpa [squareVerticalPathZ, Path.symm_apply] using hp.1.1

private def bottomAnglePath (p : SquareZ) (hp : squareInteriorZ p) :
    Path (cornerAngle p hp false false) (cornerAngle p hp true false) where
  toFun t := (squareRadialVector p (squareHorizontalPathZ p hp false t)).arg
  continuous_toFun := continuous_iff_continuousAt.mpr fun t =>
    (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.mpr
      (Or.inr (ne_of_lt (bottom_im_negative p hp t))))).comp
      (f := fun s : unitInterval => squareRadialVector p (squareHorizontalPathZ p hp false s))
      (x := t)
      (((actualSquareRadialVector_continuous p).comp
        (squareHorizontalPathZ p hp false).continuous).continuousAt)
  source' := by simp [cornerAngle]
  target' := by simp [cornerAngle]

private def rightAnglePath (p : SquareZ) (hp : squareInteriorZ p) :
    Path (cornerAngle p hp true false) (cornerAngle p hp true true) where
  toFun t := (squareRadialVector p (squareVerticalPathZ p hp true t)).arg
  continuous_toFun := continuous_iff_continuousAt.mpr fun t =>
    (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.mpr
      (Or.inl (right_re_positive p hp t)))).comp
      (f := fun s : unitInterval => squareRadialVector p (squareVerticalPathZ p hp true s))
      (x := t)
      (((actualSquareRadialVector_continuous p).comp
        (squareVerticalPathZ p hp true).continuous).continuousAt)
  source' := by simp [cornerAngle]
  target' := by simp [cornerAngle]

private def topAnglePath (p : SquareZ) (hp : squareInteriorZ p) :
    Path (cornerAngle p hp true true) (cornerAngle p hp false true) where
  toFun t := (squareRadialVector p ((squareHorizontalPathZ p hp true).symm t)).arg
  continuous_toFun := continuous_iff_continuousAt.mpr fun t =>
    (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.mpr
      (Or.inr (ne_of_gt (top_im_positive p hp t))))).comp
      (f := fun s : unitInterval => squareRadialVector p ((squareHorizontalPathZ p hp true).symm s))
      (x := t)
      (((actualSquareRadialVector_continuous p).comp
        (squareHorizontalPathZ p hp true).symm.continuous).continuousAt)
  source' := by simp [cornerAngle]
  target' := by simp [cornerAngle]

/-- The negative-real-axis cut is crossed only here, using arg(-v)+pi. -/
private def leftAnglePath (p : SquareZ) (hp : squareInteriorZ p) :
    Path (cornerAngle p hp false true)
      (cornerAngle p hp false false + 2 * Real.pi) where
  toFun t := (-squareRadialVector p ((squareVerticalPathZ p hp false).symm t)).arg +
    Real.pi
  continuous_toFun := (continuous_iff_continuousAt.mpr fun t =>
    (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.mpr
      (Or.inl (neg_left_re_positive p hp t)))).comp
      (f := fun s : unitInterval => -squareRadialVector p ((squareVerticalPathZ p hp false).symm s))
      (x := t)
      ((((actualSquareRadialVector_continuous p).comp
        (squareVerticalPathZ p hp false).symm.continuous).neg).continuousAt)).add
    continuous_const
  source' := by
    simp only [Path.source]
    rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos (by
      simpa [squareCornerZ] using (sub_pos.mpr hp.2.2))]
    dsimp [cornerAngle]
    ring
  target' := by
    simp only [Path.target]
    rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg (by
      simpa [squareCornerZ] using (neg_lt_zero.mpr hp.2.1))]
    dsimp [cornerAngle]
    ring

/-- A displayed angle lift of exactly the original four-edge concatenation. -/
def actualSquareBoundaryAngleLift (p : SquareZ) (hp : squareInteriorZ p) :
    Path (cornerAngle p hp false false)
      (cornerAngle p hp false false + 2 * Real.pi) :=
  (bottomAnglePath p hp).trans
    ((rightAnglePath p hp).trans ((topAnglePath p hp).trans (leftAnglePath p hp)))

private theorem leftAnglePath_exp (p : SquareZ) (hp : squareInteriorZ p)
    (t : unitInterval) :
    Circle.exp (leftAnglePath p hp t) =
      actualSquareRadialMap p ((squareVerticalPathZ p hp false).symm t) := by
  simp only [leftAnglePath, Path.coe_mk_mk]
  rw [Circle.exp_add]
  apply Circle.ext
  rw [Circle.coe_mul,
    coe_exp_arg_normalization _ (neg_ne_zero.mpr (actualSquareRadialVector_ne_zero p _)),
    Circle.coe_exp, Complex.exp_pi_mul_I, actualSquareRadialMap_coe]
  simp

private theorem exp_trans_pointwise
    {a b c : ℝ} {X : Type} [TopologicalSpace X] {x y z : X}
    (P : Path a b) (Q : Path b c) (γ : Path x y) (δ : Path y z)
    (f : X → Circle)
    (hP : ∀ t, Circle.exp (P t) = f (γ t))
    (hQ : ∀ t, Circle.exp (Q t) = f (δ t)) :
    ∀ t, Circle.exp ((P.trans Q) t) = f ((γ.trans δ) t) := by
  intro t
  simp only [Path.trans_apply]
  split_ifs
  · exact hP _
  · exact hQ _

theorem actualSquareBoundaryAngleLift_exp (p : SquareZ) (hp : squareInteriorZ p) :
    ∀ t, Circle.exp (actualSquareBoundaryAngleLift p hp t) =
      actualSquareRadialMap p (squareBoundaryLoopZ p hp t) := by
  apply exp_trans_pointwise
  · intro t
    rw [show bottomAnglePath p hp t =
      (squareRadialVector p (squareHorizontalPathZ p hp false t)).arg from rfl]
    exact actualSquareRadialMap_exp_arg p (squareHorizontalPathZ p hp false t)
  · apply exp_trans_pointwise
    · intro t
      rw [show rightAnglePath p hp t =
        (squareRadialVector p (squareVerticalPathZ p hp true t)).arg from rfl]
      exact actualSquareRadialMap_exp_arg p (squareVerticalPathZ p hp true t)
    · apply exp_trans_pointwise
      · intro t
        rw [show topAnglePath p hp t =
          (squareRadialVector p ((squareHorizontalPathZ p hp true).symm t)).arg from rfl]
        exact actualSquareRadialMap_exp_arg p ((squareHorizontalPathZ p hp true).symm t)
      · exact leftAnglePath_exp p hp

private theorem loopClassZ_pointwise {X : Type} [TopologicalSpace X]
    {x y : X} (γ : Path x x) (δ : Path y y) (h : ∀ t, γ t = δ t) :
    loopClassZ γ = loopClassZ δ := by
  have hxy : x = y := by simpa only [Path.source] using h 0
  subst y
  have hpath : γ = δ := by ext t; exact h t
  rw [hpath]

private def circleRotation (a : ℝ) : C(Circle, Circle) :=
  ⟨fun z => Circle.exp (-a) * z, continuous_const.mul continuous_id⟩

private def circleRotationHomotopy (a : ℝ) :
    ContinuousMap.Homotopy (circleRotation a) (ContinuousMap.id Circle) where
  toFun st := Circle.exp (-(1 - (st.1 : ℝ)) * a) * st.2
  continuous_toFun :=
    (Circle.exp.continuous.comp (by fun_prop)).mul continuous_snd
  map_zero_left z := by simp [circleRotation]
  map_one_left z := by simp

private def shiftedLiftLoop (a : ℝ) (P : Path a (a + 2 * Real.pi)) :
    Path (1 : Circle) 1 where
  toFun t := Circle.exp (P t - a)
  continuous_toFun := Circle.exp.continuous.comp (P.continuous.sub continuous_const)
  source' := by simp
  target' := by simp

private theorem actualLiftLoop_positive (a : ℝ) (P : Path a (a + 2 * Real.pi))
    {x : Circle} (γ : Path x x) (hP : ∀ t, Circle.exp (P t) = γ t) :
    circleH1CoordinatesZ (loopClassZ γ) = 1 := by
  have hrot : ((HnFunctorZ 1).map (TopCat.ofHom (circleRotation a))).hom
      (loopClassZ γ) = loopClassZ γ := by
    have hm := Hn_map_eq_of_homotopy 1 (circleRotationHomotopy a)
    rw [hm]
    change ((HnFunctorZ 1).map (𝟙 (TopCat.of Circle))).hom (loopClassZ γ) = _
    rw [(HnFunctorZ 1).map_id]
    rfl
  have heq : loopClassZ ((γ.map (circleRotation a).continuous)) =
      loopClassZ (shiftedLiftLoop a P) := by
    apply loopClassZ_pointwise
    intro t
    change Circle.exp (-a) * γ t = Circle.exp (P t - a)
    rw [← hP t, ← Circle.exp_add]
    congr 1
    ring
  have hpositive : loopClassZ (shiftedLiftLoop a P) = loopClassZ positiveLoop := by
    let θ : C(unitInterval, ℝ) :=
      ⟨fun t => P t - a, P.continuous.sub continuous_const⟩
    have hzero : θ 0 = 0 := by simp [θ]
    have hend : θ 1 = (1 : ℤ) • (2 * Real.pi) := by simp [θ]
    have hc := KnotHolonomy.Topology.CircleAngleWinding.angleClass_eq_positive_zpow
      (1 : ℤ) θ hzero hend
    rw [zpow_one] at hc
    have hh := congrArg (fundamentalGroupLoopClassZ (1 : Circle)) hc
    change Multiplicative.ofAdd (loopClassZ (shiftedLiftLoop a P)) =
      Multiplicative.ofAdd (loopClassZ positiveLoop) at hh
    exact congrArg Multiplicative.toAdd hh
  have hclass : loopClassZ γ = loopClassZ positiveLoop := by
    calc
      loopClassZ γ = ((HnFunctorZ 1).map (TopCat.ofHom (circleRotation a))).hom
          (loopClassZ γ) := hrot.symm
      _ = loopClassZ (γ.map (circleRotation a).continuous) := loopClassZ_map _ _
      _ = loopClassZ (shiftedLiftLoop a P) := heq
      _ = loopClassZ positiveLoop := hpositive
  rw [hclass]
  exact circleH1CoordinatesZ_positive

/-- The independent original winding goal has an actual normalized map and +1 class. -/
theorem actualSquareBoundaryPositiveWinding : SquareBoundaryPositiveWindingGoal := by
  intro p hp
  refine ⟨actualSquareRadialMap p, fun q => rfl, ?_⟩
  exact actualLiftLoop_positive (cornerAngle p hp false false)
    (actualSquareBoundaryAngleLift p hp)
    ((squareBoundaryLoopZ p hp).map (actualSquareRadialMap p).continuous)
    (actualSquareBoundaryAngleLift_exp p hp)

end KnotHolonomy.ContractRevision20261026.NativeActualSquareBoundaryPositiveWinding
end
end SphereOrientationExactBody01

section SphereOrientationExactBody02

/-!
Literal equality of the ORIGINAL north/south complex sphere parametrizations
with the existing complete outward atlas, at every complex chart point.
The conversion is exactly +2 times the fixed real/imaginary equatorial
isometry. The original south negative imaginary coordinate is retained as
the same determinant-one half-turn already used by the outward atlas.

UNEXECUTED candidate. The independently normalized literal cube class and
its original relative singular three-chain comparison are still required
for SphereComplexOrientationGoal. No fundamental-cycle or winding input
is assumed, and no ambient PD/Q/Euler/signature conclusion is asserted.
-/

noncomputable section
open Set Function CategoryTheory ContinuousMap
open scoped Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

namespace KnotHolonomy.ContractRevision20261027.NativeActualComplexSphereOutwardCharts

open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.Handoff20261011
open IntegralHurewiczSphereEquator IntegralHurewiczSphereLocalOrientation
open IntegralHurewiczSphereChartOrientation IntegralHurewiczSphereChartCoherence
open IntegralHurewiczSphereHalfTurn IntegralHurewiczSphereSouthChart
open IntegralHurewiczSphereOutwardAtlas IntegralHurewiczChartCoherence
open TargetLinkingGaussMap (E3 Sphere2)

/-- The actual conversion has the literal positive factor 2 in both ordered directions. -/
def originalComplexSphereOutwardCoordinate (a : ℂ) : NorthEquatorPlaneZ :=
  (2 : ℝ) • complexNorthEquatorIsometryZ a

theorem originalComplexSphereOutwardCoordinate_norm_sq (a : ℂ) :
    ‖originalComplexSphereOutwardCoordinate a‖ ^ 2 = 4 * Complex.normSq a := by
  unfold originalComplexSphereOutwardCoordinate
  rw [norm_smul, complexNorthEquatorIsometryZ.norm_map, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_pow, Complex.sq_norm]
  norm_num

theorem originalComplexSphereOutwardCoordinate_coordinates (a : ℂ) (i : Fin 3) :
    ((originalComplexSphereOutwardCoordinate a : NorthEquatorPlaneZ) : E3) i =
      2 * ![a.re, a.im, 0] i := by
  change 2 * ((complexNorthEquatorIsometryZ a : NorthEquatorPlaneZ) : E3) i = _
  rw [complexNorthEquatorIsometryZ_coordinates]

/-- Every ORIGINAL north complex chart point, not just its pole or derivative. -/
theorem originalNorthSphere_outwardInverse (a : ℂ) :
    (northSphere a).val = northChartInverseE3Z (originalComplexSphereOutwardCoordinate a) := by
  have hd : 1 + Complex.normSq a ≠ 0 := (sphere_chart_denominator_pos a).ne'
  have hd4 : 4 * Complex.normSq a + 4 ≠ 0 := by
    nlinarith [Complex.normSq_nonneg a]
  ext i
  rw [northChartInverseE3Z_coordinate,
    originalComplexSphereOutwardCoordinate_norm_sq,
    originalComplexSphereOutwardCoordinate_coordinates]
  fin_cases i <;>
    norm_num [northSphere, northSphereVector, standardNorthPoleZ,
      EuclideanSpace.basisFun_apply] <;>
    field_simp [hd, hd4] <;> ring_nf <;> field_simp [hd] <;> ring

/-- The SAME south imaginary sign is the original outward half-turn. -/
theorem originalSphereFlip_eq_halfTurn (s : BlowupSphere) :
    sphereFlip s = sphereHalfTurnZ s := by
  apply Subtype.ext
  rfl

/-- The literal original parametrization equals the matching original outward inverse
at the displayed +2 equatorial coordinate, for BOTH charts and ALL complex points. -/
theorem originalComplexSphereChart_outwardInverse (south : Bool) (a : ℂ) :
    sphereComplexChartValue south a =
      (sphereOutwardAtlasZ south).symm (originalComplexSphereOutwardCoordinate a) := by
  cases south
  · apply Subtype.ext
    exact originalNorthSphere_outwardInverse a
  · apply Subtype.ext
    change (sphereFlip (northSphere a)).val =
      southChartInverseE3Z (originalComplexSphereOutwardCoordinate a)
    rw [originalSphereFlip_eq_halfTurn, sphereHalfTurnZ_coe, southChartInverseE3Z,
      originalNorthSphere_outwardInverse]

theorem originalComplexSphereChart_outwardSource (south : Bool) (a : ℂ) :
    sphereComplexChartValue south a ∈ (sphereOutwardAtlasZ south).source := by
  rw [originalComplexSphereChart_outwardInverse]
  apply (sphereOutwardAtlasZ south).map_target
  rw [sphereOutwardAtlasZ_target]
  exact mem_univ _

theorem originalComplexSphereChart_outwardCoordinate (south : Bool) (a : ℂ) :
    sphereOutwardAtlasZ south (sphereComplexChartValue south a) =
      originalComplexSphereOutwardCoordinate a := by
  rw [originalComplexSphereChart_outwardInverse]
  apply (sphereOutwardAtlasZ south).right_inv
  rw [sphereOutwardAtlasZ_target]
  exact mem_univ _

/-- Reuse the already proved original equator class at these SAME actual complex-chart points.
This is still an outward local class statement, not the remaining cube/three-chain comparison. -/
theorem originalComplexSpherePoint_outwardClass (south : Bool) (a : ℂ) :
    chartZeroImageZ 2 (sphereOutwardAtlasZ south) (sphereComplexChartValue south a)
      (originalComplexSphereChart_outwardSource south a) sphere2EquatorGeneratorZ =
        northPlanePositiveLocalZ :=
  sphere2EquatorGeneratorZ_outward_atlas south (sphereComplexChartValue south a)
    (originalComplexSphereChart_outwardSource south a)

end KnotHolonomy.ContractRevision20261027.NativeActualComplexSphereOutwardCharts
end
end SphereOrientationExactBody02

section SphereOrientationExactBody03

/-!
The literal signed two-dimensional cube in the original north equatorial
plane has the ORIGINAL positive local integral homology class.  Its square
representative is the original B-minus-A chain.  The connecting map is the
original four-edge loop, its radial normalization is the actual normalized
x+iy map, and its +1 integer winding is supplied by the independent actual
winding construction.  No local-degree or orientation premise is added.

The factor +2 converts the original unit square to the literal [-1,1] cube.
It cancels in the same radial normalization without changing coordinate
order, permutation signs, or the original boundary-loop clocks.

UNEXECUTED candidate.  Its qualified source-fundamental dependency is the
single whole-bundle owner qualified by strict90.  The winding dependency
must first acquire its own successful SOURCE receipt.  This file alone
does not assert SphereComplexOrientation, ambient PD/Q or Thom/Euler.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function CategoryTheory CategoryTheory.Limits ContinuousMap
open scoped Topology
open DifferentialGeometry.Topology
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.ProofContracts20261013.Classical
open KnotHolonomy.Handoff20261011
open IntegralSingularLoopClass IntegralHurewiczCircle IntegralTorusGaussCycle IntegralHurewiczTorusLocalCycle
open IntegralHurewiczTorusBoundaryLoop IntegralHurewiczSphereEquator
open IntegralHurewiczSphereLocalOrientation
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeTwoChainRepresentatives
open KnotHolonomy.ContractRevision20261026.NativeActualSourceLocalSquare
open KnotHolonomy.ContractRevision20261026.NativeActualOriginalCubeChainTransport
open KnotHolonomy.ContractRevision20261026.NativeActualSquareBoundaryPositiveWinding

namespace KnotHolonomy.ContractRevision20261027.NativeActualNorthPlaneCubeOrientation

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The original square midpoint, strictly inside all four original edges. -/
def originalSquareMidpoint : SquareZ :=
  (⟨1 / 2, by norm_num⟩, ⟨1 / 2, by norm_num⟩)

theorem originalSquareMidpoint_interior : squareInteriorZ originalSquareMidpoint := by
  norm_num [squareInteriorZ, originalSquareMidpoint]

/-- The original ordered real/imaginary coordinates in the actual north plane. -/
def originalOrderedPlaneToNorth : C(Plane, NorthEquatorPlaneZ) where
  toFun v := complexNorthEquatorIsometryZ ((v 0 : ℂ) + (v 1 : ℂ) * Complex.I)
  continuous_toFun := complexNorthEquatorIsometryZ.continuous.comp (by fun_prop)

/-- The SAME original unit square, sent onto the literal signed cube. -/
def originalNorthSquareMap : C(SquareZ, NorthEquatorPlaneZ) :=
  originalOrderedPlaneToNorth.comp (originalPlaneSquareMap 0 1)

theorem originalNorthSquareMap_radial (q : ({originalSquareMidpoint}ᶜ : Set SquareZ)) :
    originalNorthSquareMap q.val =
      (2 : ℝ) • complexNorthEquatorIsometryZ (squareRadialVector originalSquareMidpoint q) := by
  rw [← complexNorthEquatorIsometryZ.map_smul]
  apply congrArg complexNorthEquatorIsometryZ
  apply Complex.ext <;>
    simp [originalNorthSquareMap, originalOrderedPlaneToNorth, originalPlaneSquareMap,
      squareRadialVector, originalSquareMidpoint, PiLp.smul_apply] <;> ring

theorem originalNorthSquareMap_punctured_mapsTo :
    MapsTo originalNorthSquareMap ({originalSquareMidpoint}ᶜ : Set SquareZ)
      ({0}ᶜ : Set NorthEquatorPlaneZ) := by
  intro q hq
  change originalNorthSquareMap q ≠ 0
  rw [originalNorthSquareMap_radial (⟨q, hq⟩ : ({originalSquareMidpoint}ᶜ : Set SquareZ))]
  apply smul_ne_zero (by norm_num : (2 : ℝ) ≠ 0)
  intro hz
  apply actualSquareRadialVector_ne_zero originalSquareMidpoint ⟨q, hq⟩
  apply complexNorthEquatorIsometryZ.injective
  simpa only [map_zero] using hz

/-- The actual north-plane retraction, in the literal complex circle coordinate,
is exactly the independently fixed normalized square radial map. -/
theorem originalNorthSquareMap_radial_circle
    (q : ({originalSquareMidpoint}ᶜ : Set SquareZ)) :
    northEquatorCircleHomeomorphZ.symm
        ((puncturedSpaceSphereHomotopyEquiv NorthEquatorPlaneZ).toFun
          (singularPairRestriction originalNorthSquareMap
            originalNorthSquareMap_punctured_mapsTo q)) =
      actualSquareRadialMap originalSquareMidpoint q := by
  apply northEquatorCircleHomeomorphZ.injective
  rw [Homeomorph.apply_symm_apply]
  apply Subtype.ext
  rw [puncturedSpaceSphereHomotopyEquiv_apply]
  change ‖originalNorthSquareMap q.val‖⁻¹ • originalNorthSquareMap q.val =
    complexNorthEquatorIsometryZ
      (‖squareRadialVector originalSquareMidpoint q‖⁻¹ •
        squareRadialVector originalSquareMidpoint q)
  rw [originalNorthSquareMap_radial, norm_smul, complexNorthEquatorIsometryZ.norm_map,
    Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    complexNorthEquatorIsometryZ.map_smul, smul_smul]
  congr 1
  have hn : ‖squareRadialVector originalSquareMidpoint q‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (actualSquareRadialVector_ne_zero originalSquareMidpoint q)
  field_simp

/-- Original relative H2 of the SAME square cycle, under that SAME actual map. -/
def originalNorthSquareRelativeClass : integralLocalHomology 2 (0 : NorthEquatorPlaneZ) :=
  integralRelativeHomologyMap 2 originalNorthSquareMap
    originalNorthSquareMap_punctured_mapsTo
    (squareRelative2ClassZ originalSquareMidpoint originalSquareMidpoint_interior)

theorem originalNorthSquareRelativeClass_coordinates :
    northPlaneLocalCoordinatesZ originalNorthSquareRelativeClass = 1 := by
  let R := (puncturedSpaceSphereHomotopyEquiv NorthEquatorPlaneZ).toFun
  let C : C(Metric.sphere (0 : NorthEquatorPlaneZ) 1, Circle) :=
    ⟨northEquatorCircleHomeomorphZ.symm, northEquatorCircleHomeomorphZ.symm.continuous⟩
  let F := singularPairRestriction originalNorthSquareMap
    originalNorthSquareMap_punctured_mapsTo
  have hF : C.comp (R.comp F) = actualSquareRadialMap originalSquareMidpoint := by
    apply ContinuousMap.ext
    intro q
    exact originalNorthSquareMap_radial_circle q
  have hnat := LinearMap.congr_fun
    (integralRelativeConnecting_natural 1 originalNorthSquareMap
      originalNorthSquareMap_punctured_mapsTo)
    (squareRelative2ClassZ originalSquareMidpoint originalSquareMidpoint_interior)
  change integralSingularHomologyMap 1 F
      (integralRelativeConnecting 1 ({originalSquareMidpoint}ᶜ : Set SquareZ)
        (squareRelative2ClassZ originalSquareMidpoint originalSquareMidpoint_interior)) =
    integralRelativeConnecting 1 ({0}ᶜ : Set NorthEquatorPlaneZ)
      originalNorthSquareRelativeClass at hnat
  change circleH1CoordinatesZ (integralSingularHomologyMap 1 C
    (integralSingularHomologyMap 1 R
      (integralRelativeConnecting 1 ({0}ᶜ : Set NorthEquatorPlaneZ)
        originalNorthSquareRelativeClass))) = 1
  rw [← hnat, squareRelative2ClassZ_connecting_loop]
  have hcomp := LinearMap.congr_fun (integralSingularHomologyMap_comp 1 F R)
    (loopClassZ (squareBoundaryLoopZ originalSquareMidpoint originalSquareMidpoint_interior))
  have hcomp' := LinearMap.congr_fun (integralSingularHomologyMap_comp 1 (R.comp F) C)
    (loopClassZ (squareBoundaryLoopZ originalSquareMidpoint originalSquareMidpoint_interior))
  change integralSingularHomologyMap 1 (R.comp F) _ =
    integralSingularHomologyMap 1 R (integralSingularHomologyMap 1 F _) at hcomp
  change integralSingularHomologyMap 1 (C.comp (R.comp F)) _ =
    integralSingularHomologyMap 1 C (integralSingularHomologyMap 1 (R.comp F) _) at hcomp'
  rw [← hcomp, ← hcomp', hF]
  change circleH1CoordinatesZ (((HnFunctorZ 1).map
    (TopCat.ofHom (actualSquareRadialMap originalSquareMidpoint))).hom
      (loopClassZ (squareBoundaryLoopZ originalSquareMidpoint originalSquareMidpoint_interior))) = 1
  rw [loopClassZ_map]
  obtain ⟨ρ, hρ, hw⟩ := actualSquareBoundaryPositiveWinding
    originalSquareMidpoint originalSquareMidpoint_interior
  have hρeq : ρ = actualSquareRadialMap originalSquareMidpoint := by
    apply ContinuousMap.ext
    intro q
    apply Circle.ext
    exact hρ q
  subst ρ
  exact hw

theorem originalNorthSquareRelativeClass_positive :
    originalNorthSquareRelativeClass = northPlanePositiveLocalZ := by
  apply northPlaneLocalCoordinatesZ.injective
  rw [originalNorthSquareRelativeClass_coordinates, northPlaneLocalCoordinatesZ_positive]

/-- The original square cycle's boundary really lies in the SAME point complement. -/
theorem originalSquareLocalChain_boundary_supported (p : SquareZ) (hp : squareInteriorZ p) :
    SupportedIn 1 ({p}ᶜ : Set SquareZ) ((integralSingularChains SquareZ).d 2 1
      (square2ChainZ (ULift.up (1 : ℤ)))) := by
  apply (originalRelativeProjection_eq_zero_iff 1 ({p}ᶜ : Set SquareZ) _).mp
  have hzero := congrArg (fun k : integerCoefficient ⟶
    (integralRelativeChains ({p}ᶜ : Set SquareZ)).X 1 => k (ULift.up (1 : ℤ)))
    (squareRelative2ChainZ_boundary p hp)
  have hcomm := congrArg (fun k : (integralSingularChains SquareZ).X 2 ⟶
    (integralRelativeChains ({p}ᶜ : Set SquareZ)).X 1 => k (square2ChainZ (ULift.up (1 : ℤ))))
    ((integralRelativeChainSequence ({p}ᶜ : Set SquareZ)).g.comm 2 1)
  exact hcomm.symm.trans hzero

/-- Identification of two existing constructions of the class of the SAME
B-minus-A chain; it does not replace its original orientation. -/
theorem originalSquareLocalTwoClass_eq (p : SquareZ) (hp : squareInteriorZ p) :
    originalRelativeTwoClass ({p}ᶜ : Set SquareZ) (square2ChainZ (ULift.up (1 : ℤ)))
      (originalSquareLocalChain_boundary_supported p hp) = squareRelative2ClassZ p hp := by
  let C := integralRelativeChains ({p}ᶜ : Set SquareZ)
  let c := originalRelativeTwoCycle ({p}ᶜ : Set SquareZ)
    (square2ChainZ (ULift.up (1 : ℤ))) (originalSquareLocalChain_boundary_supported p hp)
  have he : (C.sc 2).moduleCatCyclesIso.inv c =
      squareRelative2CycleZ p hp (ULift.up (1 : ℤ)) := by
    apply (ModuleCat.mono_iff_injective (C.sc 2).iCycles).mp inferInstance
    have hleft := congrArg (fun f : (C.sc 2).moduleCatLeftHomologyData.K ⟶ (C.sc 2).X₂ => f c)
      (C.sc 2).moduleCatCyclesIso_inv_iCycles
    have hright := congrArg (fun f : integerCoefficient ⟶ C.X 2 => f (ULift.up (1 : ℤ)))
      (squareRelative2CycleZ_iCycles p hp)
    exact hleft.trans hright.symm
  change C.homologyπ 2 ((C.sc 2).moduleCatCyclesIso.inv c) =
    C.homologyπ 2 (squareRelative2CycleZ p hp (ULift.up (1 : ℤ)))
  rw [he]

/-- Literal cube simplex in the actual north equatorial plane. -/
def originalNorthCubeSimplex (π : Equiv.Perm (Fin 2)) :
    C(Convexity.StdSimplex ℝ (Fin 3), NorthEquatorPlaneZ) :=
  originalOrderedPlaneToNorth.comp (originalPlaneCubeSimplex 0 1 π)

theorem originalNorthCubeSimplex_apply (π : Equiv.Perm (Fin 2))
    (t : Convexity.StdSimplex ℝ (Fin 3)) :
    originalNorthCubeSimplex π t = complexNorthEquatorIsometryZ
      ((cubeSimplexValue 2 π t 0 : ℂ) + (cubeSimplexValue 2 π t 1 : ℂ) * Complex.I) := by
  simp [originalNorthCubeSimplex, originalOrderedPlaneToNorth, originalPlaneCubeSimplex]

theorem originalNorthSquareMap_chain :
    (integralSingularChainMap originalNorthSquareMap).f 2
      (square2ChainZ (ULift.up (1 : ℤ))) = cubeChain 2 originalNorthCubeSimplex := by
  rw [originalNorthSquareMap, integralSingularChainMap_comp]
  change (integralSingularChainMap originalOrderedPlaneToNorth).f 2
    ((integralSingularChainMap (originalPlaneSquareMap 0 1)).f 2
      (square2ChainZ (ULift.up (1 : ℤ)))) = _
  rw [originalSquareChain_mapsTo_cubeChain, originalCubeChain_two_map]
  rfl

theorem originalNorthCubeChain_boundary_supported :
    SupportedIn 1 ({0}ᶜ : Set NorthEquatorPlaneZ)
      ((integralSingularChains NorthEquatorPlaneZ).d 2 1 (cubeChain 2 originalNorthCubeSimplex)) := by
  have h := originalRelativeTwoChain_map_boundary_supported originalNorthSquareMap
    originalNorthSquareMap_punctured_mapsTo (square2ChainZ (ULift.up (1 : ℤ)))
    (originalSquareLocalChain_boundary_supported originalSquareMidpoint originalSquareMidpoint_interior)
  rwa [originalNorthSquareMap_chain] at h

/-- The actual positively signed cube is the independently fixed positive
local integral class, with no winding or degree hypothesis left as input. -/
theorem originalNorthCubeChain_local_positive :
    originalRelativeTwoClass ({0}ᶜ : Set NorthEquatorPlaneZ)
      (cubeChain 2 originalNorthCubeSimplex) originalNorthCubeChain_boundary_supported =
        northPlanePositiveLocalZ := by
  have h := originalRelativeTwoClass_map originalNorthSquareMap
    originalNorthSquareMap_punctured_mapsTo (square2ChainZ (ULift.up (1 : ℤ)))
    (originalSquareLocalChain_boundary_supported originalSquareMidpoint originalSquareMidpoint_interior)
  rw [originalSquareLocalTwoClass_eq originalSquareMidpoint originalSquareMidpoint_interior] at h
  have he :
      originalRelativeTwoClass ({0}ᶜ : Set NorthEquatorPlaneZ)
        ((integralSingularChainMap originalNorthSquareMap).f 2
          (square2ChainZ (ULift.up (1 : ℤ))))
        (originalRelativeTwoChain_map_boundary_supported originalNorthSquareMap
          originalNorthSquareMap_punctured_mapsTo (square2ChainZ (ULift.up (1 : ℤ)))
          (originalSquareLocalChain_boundary_supported originalSquareMidpoint originalSquareMidpoint_interior)) =
      originalRelativeTwoClass ({0}ᶜ : Set NorthEquatorPlaneZ)
        (cubeChain 2 originalNorthCubeSimplex) originalNorthCubeChain_boundary_supported := by
    apply congrArg (moduleHomologyClass ((integralRelativeChains ({0}ᶜ : Set NorthEquatorPlaneZ)).sc 2))
    apply Subtype.ext
    exact congrArg ((integralRelativeChainSequence ({0}ᶜ : Set NorthEquatorPlaneZ)).g.f 2)
      originalNorthSquareMap_chain
  exact he.symm.trans (h.symm.trans originalNorthSquareRelativeClass_positive)

end KnotHolonomy.ContractRevision20261027.NativeActualNorthPlaneCubeOrientation
end
end SphereOrientationExactBody03

section SphereOrientationExactBody04

/-!
Candidate direct supplier of the ORIGINAL SphereComplexOrientationGoal.
One actual integral singular two-cycle represents the original independently
normalized sphere2EquatorGeneratorZ.  At BOTH original complex charts and
EVERY complex center, the literal positively signed cube with radius 1/2 is
compared to that SAME cycle by an actual relative singular three-chain.

The original outward atlas, its original local excision map, the actual
independent square winding, and the literal north-plane cube normalization
are reused.  The south chart retains its original negative imaginary sign.
No winding, local degree, orientation, or fundamental cycle is an input.

UNEXECUTED candidate.  All three new source dependencies must first obtain
their own successful SOURCE receipts; strict90 is the single qualified
source-fundamental owner.  A successful future check would settle this one
original sphere-chain obligation, not ambient fundamental cycles, full
PD/Q, normal/ambient Euler, signature, final intersection or full03.06.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function CategoryTheory CategoryTheory.Limits ContinuousMap
open scoped Topology
open DifferentialGeometry.Topology
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Handoff20261011
open IntegralHurewiczSphereEquator IntegralHurewiczSphereLocalOrientation
open IntegralHurewiczSphereOutwardAtlas IntegralHurewiczChartCoherence
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeTwoChainRepresentatives
open KnotHolonomy.ContractRevision20261026.NativeActualOriginalCubeChainTransport
open KnotHolonomy.ContractRevision20261027.NativeActualNorthPlaneCubeOrientation
open KnotHolonomy.ContractRevision20261027.NativeActualComplexSphereOutwardCharts

namespace KnotHolonomy.ContractRevision20261027.NativeActualSphereComplexOrientation

universe u

private theorem originalAbsoluteTwoCycle_boundary {X : Type u} [TopologicalSpace X]
    (c : LinearMap.ker ((integralSingularChains X).sc 2).g.hom) :
    (integralSingularChains X).d 2 1 c.val = 0 := by
  have h := c.property
  change (integralSingularChains X).d 2 ((ComplexShape.down ℕ).next 2) c.val = 0 at h
  rw [ChainComplex.next_nat_succ 1] at h
  exact h

private theorem originalAbsoluteTwoCycle_supported {X : Type u} [TopologicalSpace X]
    (A : Set X) (c : LinearMap.ker ((integralSingularChains X).sc 2).g.hom) :
    SupportedIn 1 A ((integralSingularChains X).d 2 1 c.val) := by
  rw [originalAbsoluteTwoCycle_boundary c]
  exact Submodule.zero_mem _

/-- The actual abstract cycle class has the SAME original concrete integral
cycle representative under the pinned cycles-mod-boundaries equivalence. -/
theorem originalAbsoluteTwoCycle_class_represents {X : Type u} [TopologicalSpace X]
    (c : LinearMap.ker ((integralSingularChains X).sc 2).g.hom) :
    RepresentsH2 c.val (moduleHomologyClass ((integralSingularChains X).sc 2) c) := by
  refine ⟨originalAbsoluteTwoCycle_boundary c, ?_⟩
  change ((integralSingularChains X).sc' 3 2 1).moduleCatHomologyIso.hom
    (ShortComplex.homologyMap
      ((integralSingularChains X).isoSc' 3 2 1 (by simp) (by simp)).hom
      (moduleHomologyClass ((integralSingularChains X).sc 2) c)) = _
  rw [moduleHomologyClass_map, moduleHomologyClass_quotient]
  rfl

/-- Projection of the SAME original absolute cycle produces the SAME
original relative class, with its boundary support supplied, not assumed. -/
theorem originalAbsoluteTwoCycle_relative_class {X : Type u} [TopologicalSpace X]
    (A : Set X) (c : LinearMap.ker ((integralSingularChains X).sc 2).g.hom) :
    integralAbsoluteToRelative 2 A
      (moduleHomologyClass ((integralSingularChains X).sc 2) c) =
        originalRelativeTwoClass A c.val (originalAbsoluteTwoCycle_supported A c) := by
  let φ : (integralSingularChains X).sc 2 ⟶ (integralRelativeChains A).sc 2 :=
    (HomologicalComplex.shortComplexFunctor (ModuleCat.{u} ℤ) (ComplexShape.down ℕ) 2).map
      (integralRelativeChainSequence A).g
  change ShortComplex.homologyMap φ
    (moduleHomologyClass ((integralSingularChains X).sc 2) c) = _
  refine (moduleHomologyClass_map φ c).trans ?_
  apply congrArg (moduleHomologyClass ((integralRelativeChains A).sc 2))
  apply Subtype.ext
  rfl

private theorem originalSphereInverse_continuous (south : Bool) :
    Continuous ((sphereOutwardAtlasZ south).symm : NorthEquatorPlaneZ → BlowupSphere) := by
  have h := (sphereOutwardAtlasZ south).symm.continuousOn
  rw [show (sphereOutwardAtlasZ south).symm.source = Set.univ from
    sphereOutwardAtlasZ_target south] at h
  exact continuousOn_univ.mp h

/-- The literal original outward inverse, centered at the SAME actual chart point. -/
def originalSphereCenteredInverse (south : Bool) (a : ℂ) :
    C(NorthEquatorPlaneZ, BlowupSphere) where
  toFun v := (sphereOutwardAtlasZ south).symm
    (sphereOutwardAtlasZ south (sphereComplexChartValue south a) + v)
  continuous_toFun := (originalSphereInverse_continuous south).comp
    (continuous_const.add continuous_id)

private theorem originalSphereCenteredInverse_source (south : Bool) (a : ℂ)
    (v : NorthEquatorPlaneZ) :
    originalSphereCenteredInverse south a v ∈ (sphereOutwardAtlasZ south).source := by
  apply (sphereOutwardAtlasZ south).map_target
  rw [sphereOutwardAtlasZ_target]
  exact mem_univ _

theorem originalSphereCenteredInverse_coordinate (south : Bool) (a : ℂ)
    (v : NorthEquatorPlaneZ) :
    sphereOutwardAtlasZ south (originalSphereCenteredInverse south a v) =
      sphereOutwardAtlasZ south (sphereComplexChartValue south a) + v := by
  apply (sphereOutwardAtlasZ south).right_inv
  rw [sphereOutwardAtlasZ_target]
  exact mem_univ _

theorem originalSphereCenteredInverse_center (south : Bool) (a : ℂ) :
    originalSphereCenteredInverse south a 0 = sphereComplexChartValue south a := by
  change (sphereOutwardAtlasZ south).symm
    (sphereOutwardAtlasZ south (sphereComplexChartValue south a) + 0) = _
  rw [add_zero]
  exact (sphereOutwardAtlasZ south).left_inv (originalComplexSphereChart_outwardSource south a)

theorem originalSphereCenteredInverse_punctured_mapsTo (south : Bool) (a : ℂ) :
    MapsTo (originalSphereCenteredInverse south a) ({0}ᶜ : Set NorthEquatorPlaneZ)
      ({sphereComplexChartValue south a}ᶜ : Set BlowupSphere) := by
  intro v hv he
  apply hv
  have h := congrArg (sphereOutwardAtlasZ south) he
  rw [originalSphereCenteredInverse_coordinate] at h
  exact add_left_cancel (h.trans (add_zero _).symm)

/-- The SAME original excision/chart map followed by the SAME zero translation. -/
def originalSphereLocalNormalization (south : Bool) (a : ℂ) :
    integralLocalHomology 2 (sphereComplexChartValue south a) →ₗ[ℤ]
      integralLocalHomology 2 (0 : NorthEquatorPlaneZ) :=
  (integralRelativeHomologyMap 2
    (toContinuousMap (Homeomorph.subRight
      (sphereOutwardAtlasZ south (sphereComplexChartValue south a))))
    (chartZeroTranslation_mapsToZ
      (sphereOutwardAtlasZ south (sphereComplexChartValue south a)))).comp
  (integralLocalHomologyOpenPartialHomeomorphIso 2 (sphereOutwardAtlasZ south)
    (sphereComplexChartValue south a) (originalComplexSphereChart_outwardSource south a)).hom.hom

theorem originalSphereLocalNormalization_injective (south : Bool) (a : ℂ) :
    Injective (originalSphereLocalNormalization south a) := by
  let e := sphereOutwardAtlasZ south
  let x := sphereComplexChartValue south a
  let w := e x
  have hback : MapsTo (Homeomorph.subRight w).symm
      ({0}ᶜ : Set NorthEquatorPlaneZ) ({w}ᶜ : Set NorthEquatorPlaneZ) := by
    intro v hv he
    apply hv
    have h := congrArg (Homeomorph.subRight w) he
    simpa only [Homeomorph.apply_symm_apply, Homeomorph.subRight_apply, sub_self,
      Set.mem_singleton_iff] using h
  let T := integralRelativeHomologyHomeomorphIso 2 (Homeomorph.subRight w)
    ({w}ᶜ : Set NorthEquatorPlaneZ) ({0}ᶜ : Set NorthEquatorPlaneZ)
    (chartZeroTranslation_mapsToZ w) hback
  let I := integralLocalHomologyOpenPartialHomeomorphIso 2 e x
    (originalComplexSphereChart_outwardSource south a)
  exact T.toLinearEquiv.injective.comp I.toLinearEquiv.injective

/-- The original local chart/excision sends the ACTUAL centered inverse map
back to the SAME original local class.  The map into the chart source and
its actual inclusion are displayed, so no chart-naturality premise is used. -/
theorem originalSphereCenteredInverse_normalization (south : Bool) (a : ℂ) :
    (originalSphereLocalNormalization south a).comp
      (integralRelativeHomologyMap 2 (originalSphereCenteredInverse south a)
        (originalSphereCenteredInverse_punctured_mapsTo south a)) = LinearMap.id := by
  let e := sphereOutwardAtlasZ south
  let x := sphereComplexChartValue south a
  let hx := originalComplexSphereChart_outwardSource south a
  let J := integralLocalHomologyNeighborhoodIso 2 x e.source e.open_source hx
  let F : C(NorthEquatorPlaneZ, e.source) :=
    ⟨fun v => ⟨originalSphereCenteredInverse south a v,
      originalSphereCenteredInverse_source south a v⟩,
      (originalSphereCenteredInverse south a).continuous.subtype_mk _⟩
  have hF : MapsTo F ({0}ᶜ : Set NorthEquatorPlaneZ)
      ({(⟨x, hx⟩ : e.source)}ᶜ : Set e.source) := by
    intro v hv he
    exact originalSphereCenteredInverse_punctured_mapsTo south a hv
      (congrArg Subtype.val he)
  let G : C(e.source, NorthEquatorPlaneZ) :=
    ⟨fun v => e v, e.continuousOn.domRestrict⟩
  have hG : MapsTo G ({(⟨x, hx⟩ : e.source)}ᶜ : Set e.source)
      ({e x}ᶜ : Set NorthEquatorPlaneZ) := by
    intro v hv he
    exact hv (Subtype.ext (e.injOn v.property hx he))
  have hchart := integralLocalHomologyOpenPartialHomeomorphIso_comp_neighborhood
    2 e x e.source e.open_source hx Subset.rfl
  change (integralLocalHomologyOpenPartialHomeomorphIso 2 e x hx).hom.hom.comp J.hom.hom =
    integralRelativeHomologyMap 2 G hG at hchart
  have hmap : integralRelativeHomologyMap 2 (originalSphereCenteredInverse south a)
      (originalSphereCenteredInverse_punctured_mapsTo south a) =
      J.hom.hom.comp (integralRelativeHomologyMap 2 F hF) := by
    change integralRelativeHomologyMap 2 _ _ =
      (integralRelativeHomologyMap 2 (singularSubspaceInclusion e.source)
        (neighborhoodPointComplement_mapsTo x e.source hx)).comp
          (integralRelativeHomologyMap 2 F hF)
    rw [← integralRelativeHomologyMap_comp]
    rfl
  let T := toContinuousMap (Homeomorph.subRight (e x))
  have hT := chartZeroTranslation_mapsToZ (e x)
  have hcomposite : T.comp (G.comp F) = ContinuousMap.id NorthEquatorPlaneZ := by
    apply ContinuousMap.ext
    intro v
    change e (originalSphereCenteredInverse south a v) - e x = v
    rw [originalSphereCenteredInverse_coordinate]
    abel
  change ((integralRelativeHomologyMap 2 T hT).comp
    (integralLocalHomologyOpenPartialHomeomorphIso 2 e x hx).hom.hom).comp
      (integralRelativeHomologyMap 2 (originalSphereCenteredInverse south a)
        (originalSphereCenteredInverse_punctured_mapsTo south a)) = LinearMap.id
  rw [hmap, LinearMap.comp_assoc,
    ← LinearMap.comp_assoc (integralRelativeHomologyMap 2 F hF) J.hom.hom
      (integralLocalHomologyOpenPartialHomeomorphIso 2 e x hx).hom.hom,
    hchart, ← integralRelativeHomologyMap_comp,
    ← integralRelativeHomologyMap_comp]
  have hmapId : ∀ (f : C(NorthEquatorPlaneZ, NorthEquatorPlaneZ))
      (hf : MapsTo f ({0}ᶜ : Set NorthEquatorPlaneZ) ({0}ᶜ : Set NorthEquatorPlaneZ)),
      f = ContinuousMap.id NorthEquatorPlaneZ →
        integralRelativeHomologyMap 2 f hf = LinearMap.id := by
    intro f hf hfid
    subst f
    exact integralRelativeHomologyMap_id 2 ({0}ᶜ : Set NorthEquatorPlaneZ)
  exact hmapId _ _ hcomposite

/-- The literal original signed cube in the SAME physical sphere chart. -/
def originalSphereComplexCube (south : Bool) (a : ℂ) (π : Equiv.Perm (Fin 2)) :
    C(Convexity.StdSimplex ℝ (Fin 3), BlowupSphere) :=
  (originalSphereCenteredInverse south a).comp (originalNorthCubeSimplex π)

private theorem originalComplexSphereOutwardCoordinate_half (a v : ℂ) :
    originalComplexSphereOutwardCoordinate a + complexNorthEquatorIsometryZ v =
      originalComplexSphereOutwardCoordinate (a + (1 / 2 : ℂ) * v) := by
  unfold originalComplexSphereOutwardCoordinate
  rw [← complexNorthEquatorIsometryZ.map_smul, ← complexNorthEquatorIsometryZ.map_smul,
    ← complexNorthEquatorIsometryZ.map_add]
  apply congrArg complexNorthEquatorIsometryZ
  simp only [Complex.real_smul, Complex.ofReal_ofNat]
  ring

theorem originalSphereComplexCube_apply (south : Bool) (a : ℂ)
    (π : Equiv.Perm (Fin 2)) (t : Convexity.StdSimplex ℝ (Fin 3)) :
    originalSphereComplexCube south a π t = sphereComplexChartValue south
      (a + (1 / 2 : ℂ) * ((cubeSimplexValue 2 π t 0 : ℂ) +
        (cubeSimplexValue 2 π t 1 : ℂ) * Complex.I)) := by
  change (sphereOutwardAtlasZ south).symm
    (sphereOutwardAtlasZ south (sphereComplexChartValue south a) + originalNorthCubeSimplex π t) = _
  rw [originalComplexSphereChart_outwardCoordinate,
    originalNorthCubeSimplex_apply, originalComplexSphereOutwardCoordinate_half]
  exact (originalComplexSphereChart_outwardInverse south _).symm

theorem originalSphereComplexCube_boundary_supported (south : Bool) (a : ℂ) :
    SupportedIn 1 ({sphereComplexChartValue south a}ᶜ : Set BlowupSphere)
      ((integralSingularChains BlowupSphere).d 2 1 (cubeChain 2 (originalSphereComplexCube south a))) := by
  have h := originalRelativeTwoChain_map_boundary_supported (originalSphereCenteredInverse south a)
    (originalSphereCenteredInverse_punctured_mapsTo south a)
    (cubeChain 2 originalNorthCubeSimplex) originalNorthCubeChain_boundary_supported
  rwa [originalCubeChain_two_map] at h

theorem originalSphereComplexCube_normalized (south : Bool) (a : ℂ) :
    originalSphereLocalNormalization south a
      (originalRelativeTwoClass ({sphereComplexChartValue south a}ᶜ : Set BlowupSphere)
        (cubeChain 2 (originalSphereComplexCube south a))
        (originalSphereComplexCube_boundary_supported south a)) = northPlanePositiveLocalZ := by
  have hmap := originalRelativeTwoClass_map (originalSphereCenteredInverse south a)
    (originalSphereCenteredInverse_punctured_mapsTo south a)
    (cubeChain 2 originalNorthCubeSimplex) originalNorthCubeChain_boundary_supported
  have he :
      originalRelativeTwoClass ({sphereComplexChartValue south a}ᶜ : Set BlowupSphere)
        ((integralSingularChainMap (originalSphereCenteredInverse south a)).f 2
          (cubeChain 2 originalNorthCubeSimplex))
        (originalRelativeTwoChain_map_boundary_supported (originalSphereCenteredInverse south a)
          (originalSphereCenteredInverse_punctured_mapsTo south a)
          (cubeChain 2 originalNorthCubeSimplex) originalNorthCubeChain_boundary_supported) =
      originalRelativeTwoClass ({sphereComplexChartValue south a}ᶜ : Set BlowupSphere)
        (cubeChain 2 (originalSphereComplexCube south a))
        (originalSphereComplexCube_boundary_supported south a) := by
    apply congrArg (moduleHomologyClass
      ((integralRelativeChains ({sphereComplexChartValue south a}ᶜ : Set BlowupSphere)).sc 2))
    apply Subtype.ext
    exact congrArg ((integralRelativeChainSequence
      ({sphereComplexChartValue south a}ᶜ : Set BlowupSphere)).g.f 2)
      (originalCubeChain_two_map (originalSphereCenteredInverse south a) originalNorthCubeSimplex)
  have hmap' := hmap.trans he
  have hn := LinearMap.congr_fun (originalSphereCenteredInverse_normalization south a)
    (originalRelativeTwoClass ({0}ᶜ : Set NorthEquatorPlaneZ)
      (cubeChain 2 originalNorthCubeSimplex) originalNorthCubeChain_boundary_supported)
  change originalSphereLocalNormalization south a
    (integralRelativeHomologyMap 2 (originalSphereCenteredInverse south a)
      (originalSphereCenteredInverse_punctured_mapsTo south a)
      (originalRelativeTwoClass ({0}ᶜ : Set NorthEquatorPlaneZ)
        (cubeChain 2 originalNorthCubeSimplex) originalNorthCubeChain_boundary_supported)) =
    originalRelativeTwoClass ({0}ᶜ : Set NorthEquatorPlaneZ)
      (cubeChain 2 originalNorthCubeSimplex) originalNorthCubeChain_boundary_supported at hn
  rw [hmap', originalNorthCubeChain_local_positive] at hn
  exact hn

/-- The ORIGINAL sphere-chain orientation obligation, with one actual global
cycle and actual relative three-chains at both charts and every center. -/
theorem actualOriginalSphereComplexOrientation : SphereComplexOrientationGoal := by
  obtain ⟨c, hc⟩ := moduleHomologyClass_surjective ((integralSingularChains BlowupSphere).sc 2)
    sphere2EquatorGeneratorZ
  refine ⟨c.val, ?_, ?_⟩
  · rw [← hc]
    exact originalAbsoluteTwoCycle_class_represents c
  · intro south a
    refine ⟨1 / 2, originalSphereComplexCube south a, by norm_num, ?_, ?_⟩
    · intro π t
      simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using
        originalSphereComplexCube_apply south a π t
    · apply (originalRelativeTwoClass_eq_iff
        ({sphereComplexChartValue south a}ᶜ : Set BlowupSphere) c.val
        (cubeChain 2 (originalSphereComplexCube south a))
        (originalAbsoluteTwoCycle_supported _ c)
        (originalSphereComplexCube_boundary_supported south a)).mp
      apply originalSphereLocalNormalization_injective south a
      rw [← originalAbsoluteTwoCycle_relative_class, hc, originalSphereComplexCube_normalized]
      exact originalComplexSpherePoint_outwardClass south a

end KnotHolonomy.ContractRevision20261027.NativeActualSphereComplexOrientation
end
end SphereOrientationExactBody04

