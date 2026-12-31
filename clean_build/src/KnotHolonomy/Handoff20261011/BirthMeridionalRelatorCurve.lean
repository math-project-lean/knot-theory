import KnotHolonomy.Handoff20261011.BirthMeridionalChamberSlice

/-!
# Genuine fixed-meridian generator curves through the canonical chamber point

The second generator varies through actual SU2 matrices near the actual
physical root, without imposing the quotient relator away from the basepoint.
The derivative lives in the unchanged native su2 carrier and is decomposed
using the proved fixed-trace slice. This file does not infer infinitesimal
regularity from classification of nonlinear representations.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open Set Filter Topology

namespace KnotHolonomy.Handoff20261011.BirthMeridionalRelatorCurve

open KnotHolonomy.Family
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.RepresentationDeformation
open BirthMeridionalNoncommuting BirthMeridionalChamberSlice
attribute [local instance] LieRing.ofAssociativeRing
local instance relatorCurveSU2Module : Module ℝ su2 :=
  (inferInstance : NormedSpace ℝ su2).toModule

/-- The actual canonical partner matrix is locally analytic in the physical root variable. -/
theorem partnerMatrix_y_contDiffAt (θ y : ℝ)
    (hq : |SU2Characters.coordinate θ y| < 1) :
    ContDiffAt ℝ ω (SU2Characters.partnerMatrix θ) y := by
  have hc : ContDiff ℝ ω (SU2Characters.coordinate θ) := by
    unfold SU2Characters.coordinate
    fun_prop
  have ha : 1 - SU2Characters.coordinate θ y ^ 2 ≠ 0 := by
    have hh := (sq_lt_one_iff_abs_lt_one _).mpr hq
    linarith
  have hr : ContDiffAt ℝ ω (SU2Characters.radius θ) y := by
    unfold SU2Characters.radius
    exact (contDiffAt_const.sub (hc.contDiffAt.pow 2)).sqrt ha
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j <;> dsimp [SU2Characters.partnerMatrix]
  all_goals fun_prop

/-- The same division-free normalizing matrix has actual local regularity. -/
theorem normalizingMatrix_y_contDiffAt (θ y : ℝ)
    (hq : |SU2Characters.coordinate θ y| < 1) :
    ContDiffAt ℝ ω (SU2Characters.normalizingMatrix θ) y := by
  have hc : ContDiff ℝ ω (SU2Characters.coordinate θ) := by
    unfold SU2Characters.coordinate
    fun_prop
  have ha : 1 - SU2Characters.coordinate θ y ^ 2 ≠ 0 := by
    have hh := (sq_lt_one_iff_abs_lt_one _).mpr hq
    linarith
  have hr : ContDiffAt ℝ ω (SU2Characters.radius θ) y := by
    unfold SU2Characters.radius
    exact (contDiffAt_const.sub (hc.contDiffAt.pow 2)).sqrt ha
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j <;> dsimp [SU2Characters.normalizingMatrix]
  all_goals fun_prop

/-- A genuine SU2 generator curve; only its proved neighborhood of the physical
root is used. The fallback outside the physical strip has no relator claim. -/
def canonicalGeneratorYCurve (m : ℕ) (hm : 2 ≤ m)
    (θ : SU2SmoothCharacterFamily.chamber m) (y : ℝ) : CPresentation.Generator → SU2
  | .a => SU2Characters.meridian θ.val
  | .b => if hq : |SU2Characters.coordinate θ.val y| < 1 then
      SU2Characters.partner θ.val y hq
    else SU2Characters.partner θ.val (SU2SmoothCharacterFamily.physicalRoot m hm θ.val)
      (canonicalChamberCoordinate_lt_one m hm θ)

theorem canonicalGeneratorYCurve_base (m : ℕ) (hm : 2 ≤ m)
    (θ : SU2SmoothCharacterFamily.chamber m) (gen : CPresentation.Generator) :
    canonicalGeneratorYCurve m hm θ (SU2SmoothCharacterFamily.physicalRoot m hm θ.val) gen =
      SU2SmoothCharacterFamily.representation m hm θ (PresentedGroup.of gen) := by
  cases gen with
  | a => exact (canonicalChamberMeridian m hm θ).symm
  | b =>
      rw [canonicalGeneratorYCurve, dite_eq_left (canonicalChamberCoordinate_lt_one m hm θ)]
      exact (canonicalChamberPartner m hm θ).symm

theorem canonicalGeneratorYCurve_eventually_partner (m : ℕ) (hm : 2 ≤ m)
    (θ : SU2SmoothCharacterFamily.chamber m) :
    (fun y => (canonicalGeneratorYCurve m hm θ y .b : Matrix2)) =ᶠ[
      𝓝 (SU2SmoothCharacterFamily.physicalRoot m hm θ.val)] SU2Characters.partnerMatrix θ.val := by
  have hc : ContinuousAt (fun y : ℝ => |SU2Characters.coordinate θ.val y|)
      (SU2SmoothCharacterFamily.physicalRoot m hm θ.val) := by
    unfold SU2Characters.coordinate
    fun_prop
  filter_upwards [hc.eventually_lt continuousAt_const (canonicalChamberCoordinate_lt_one m hm θ)]
    with y hy
  simp only [canonicalGeneratorYCurve, dite_eq_left hy, SU2Characters.partner_coe]

theorem canonicalGeneratorYCurve_differentiable (m : ℕ) (hm : 2 ≤ m)
    (θ : SU2SmoothCharacterFamily.chamber m) (gen : CPresentation.Generator) :
    DifferentiableAt ℝ (fun y => (canonicalGeneratorYCurve m hm θ y gen : Matrix2))
      (SU2SmoothCharacterFamily.physicalRoot m hm θ.val) := by
  cases gen with
  | a => exact differentiableAt_const _
  | b =>
      have hs := (partnerMatrix_y_contDiffAt θ.val _ (canonicalChamberCoordinate_lt_one m hm θ)).congr_of_eventuallyEq
        (canonicalGeneratorYCurve_eventually_partner m hm θ)
      exact hs.differentiableAt (by simp)

/-- Native right logarithmic velocities of the actual generator curves. -/
def canonicalYVelocity (m : ℕ) (hm : 2 ≤ m)
    (θ : SU2SmoothCharacterFamily.chamber m) : CPresentation.Generator → su2 :=
  generatorCurveVelocity (canonicalGeneratorYCurve m hm θ)
    (SU2SmoothCharacterFamily.physicalRoot m hm θ.val)
    (canonicalGeneratorYCurve_differentiable m hm θ)

@[simp] theorem canonicalYVelocity_meridian (m : ℕ) (hm : 2 ≤ m)
    (θ : SU2SmoothCharacterFamily.chamber m) : canonicalYVelocity m hm θ .a = 0 := by
  apply Subtype.ext
  simp [canonicalYVelocity, generatorCurveVelocity, canonicalGeneratorYCurve]

/-- Fixed trace is differentiated on actual matrices, before any relator is imposed. -/
theorem canonicalYVelocity_partner_trace_zero (m : ℕ) (hm : 2 ≤ m)
    (θ : SU2SmoothCharacterFamily.chamber m) :
    Matrix.trace ((canonicalYVelocity m hm θ .b : Matrix2) *
      (SU2SmoothCharacterFamily.representation m hm θ (CPresentation.secondGenerator m) : Matrix2)) = 0 := by
  let y₀ := SU2SmoothCharacterFamily.physicalRoot m hm θ.val
  let f := canonicalGeneratorYCurve m hm θ
  have hbase : f y₀ .b = SU2SmoothCharacterFamily.representation m hm θ
      (CPresentation.secondGenerator m) := canonicalGeneratorYCurve_base m hm θ .b
  have hmul : (canonicalYVelocity m hm θ .b : Matrix2) *
      (SU2SmoothCharacterFamily.representation m hm θ (CPresentation.secondGenerator m) : Matrix2) =
        deriv (fun y => (f y .b : Matrix2)) y₀ := by
    change (deriv (fun y => (f y .b : Matrix2)) y₀ * ((f y₀ .b)⁻¹ : SU2)) * _ = _
    rw [← hbase, mul_assoc]
    have hi : (((f y₀ .b)⁻¹ : SU2) : Matrix2) * (f y₀ .b : Matrix2) = 1 := by
      change (((f y₀ .b)⁻¹ * f y₀ .b : SU2) : Matrix2) = 1
      simp
    rw [hi, mul_one]
  rw [hmul]
  have htrace : (fun y => Matrix.trace (f y .b : Matrix2)) =
      fun _ : ℝ => ((2 * Real.cos θ.val : ℝ) : ℂ) := by
    funext y
    dsimp [f, canonicalGeneratorYCurve]
    split_ifs <;> exact SU2Characters.partnerMatrix_trace _ _
  have ht := matrix_hasDerivAt_trace (canonicalGeneratorYCurve_differentiable m hm θ .b).hasDerivAt
  change HasDerivAt (fun y => Matrix.trace (f y .b : Matrix2))
    (Matrix.trace (deriv (fun y => (f y .b : Matrix2)) y₀)) y₀ at ht
  rw [htrace] at ht
  exact ht.unique (hasDerivAt_const y₀ _)

end KnotHolonomy.Handoff20261011.BirthMeridionalRelatorCurve
