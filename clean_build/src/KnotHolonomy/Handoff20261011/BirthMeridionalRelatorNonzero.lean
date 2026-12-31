import KnotHolonomy.Handoff20261011.BirthMeridionalRileyResidual

/-!
# Native transverse relator nonvanishing at the actual canonical chamber point

The genuine SU2 generator y-curve and the exact matrix residual identity
transfer the strict derivative of the real Riley scalar to the actual
linearized quotient relator. The fixed-trace slice then proves nonvanishing
on the literal native transverse assignment. No infinitesimal regularity or
cohomology-vanishing certificate is supplied as an input.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open Set Filter Topology

namespace KnotHolonomy.Handoff20261011.BirthMeridionalRelatorNonzero

open KnotHolonomy.Family
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.RepresentationDeformation
open BirthMeridionalNoncommuting BirthMeridionalChamberSlice
open BirthMeridionalRelatorCurve BirthMeridionalRileyResidual
attribute [local instance] LieRing.ofAssociativeRing
local instance relatorNonzeroSU2Module : Module ℝ su2 :=
  (inferInstance : NormedSpace ℝ su2).toModule

/-- Differentiate the exact intertwining identity at a common zero residual.
The actual invertible basis removes its own derivative from the calculation. -/
theorem derivative_zero_of_intertwining {R S P : ℝ → Matrix2} {x : ℝ}
    (hR : DifferentiableAt ℝ R x) (hS : DifferentiableAt ℝ S x)
    (hP : DifferentiableAt ℝ P x) (hR0 : R x = 0) (hS0 : S x = 0)
    (hR' : deriv R x = 0) (hdet : (P x).det ≠ 0)
    (he : (fun y => R y * P y) =ᶠ[𝓝 x] (fun y => P y * S y)) :
    deriv S x = 0 := by
  have hl := matrix_hasDerivAt_mul hR.hasDerivAt hP.hasDerivAt
  have hr := matrix_hasDerivAt_mul hP.hasDerivAt hS.hasDerivAt
  have hh := hl.unique (hr.congr_of_eventuallyEq he)
  simp only [hR0, hS0, hR', zero_mul, mul_zero, zero_add, add_zero] at hh
  have hh' := congrArg (fun Z : Matrix2 => (P x)⁻¹ * Z) hh.symm
  rw [← mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), one_mul, mul_zero] at hh'
  exact hh'

theorem scalarResidual_contDiff (m : ℕ) (θ : ℝ) :
    ContDiff ℝ ω (scalarResidual m θ) := by
  have hf := RileyImplicitBranch.rileyF_scalar_contDiff (m : ℤ) (4 * Real.cos θ ^ 2)
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  fin_cases i <;> fin_cases j <;> dsimp [scalarResidual]
  all_goals fun_prop

/-- The actual normalized matrix residual has nonzero derivative, from its
literal (0,1)-entry and the proved strict Riley derivative at the physical root. -/
theorem scalarResidual_deriv_ne_zero (m : ℕ) (hm : 2 ≤ m)
    (θ : SU2SmoothCharacterFamily.chamber m) :
    deriv (scalarResidual m θ.val) (SU2SmoothCharacterFamily.physicalRoot m hm θ.val) ≠ 0 := by
  intro hz
  let y₀ := SU2SmoothCharacterFamily.physicalRoot m hm θ.val
  let F := rileyF (m : ℤ) (4 * Real.cos θ.val ^ 2)
  have hD := ((scalarResidual_contDiff m θ.val).differentiable (by simp) y₀).hasDerivAt
  have hentry := hasDerivAt_pi.mp (hasDerivAt_pi.mp hD 0) 1
  change HasDerivAt (fun y : ℝ => (F y : ℂ)) ((deriv (scalarResidual m θ.val) y₀) 0 1) y₀ at hentry
  rw [hz] at hentry
  have hF := (RileyImplicitBranch.rileyF_scalar_contDiff (m : ℤ) (4 * Real.cos θ.val ^ 2)).differentiable
    (by simp) y₀
  have hcomplex : ((deriv F y₀ : ℝ) : ℂ) = 0 := hF.hasDerivAt.ofReal_comp.unique hentry
  have hzero : deriv F y₀ = 0 := by
    simpa only [Complex.ofReal_re, Complex.zero_re] using congrArg Complex.re hcomplex
  have hnegative := rileyF_deriv_neg_at_physical_root m hm
    (SU2SmoothCharacterFamily.rootPoint m hm θ.val θ.property).theta_pos
    θ.property.2.le (SU2SmoothCharacterFamily.physicalRoot_spec m hm θ.property).1
    (SU2SmoothCharacterFamily.physicalRoot_spec m hm θ.property).2
  exact (ne_of_lt hnegative) hzero

theorem canonicalYResidual_differentiable (m : ℕ) (hm : 2 ≤ m)
    (θ : SU2SmoothCharacterFamily.chamber m) :
    DifferentiableAt ℝ (canonicalYResidual m hm θ)
      (SU2SmoothCharacterFamily.physicalRoot m hm θ.val) :=
  (freeEvaluation_differentiable (canonicalGeneratorYCurve m hm θ) _
    (canonicalGeneratorYCurve_differentiable m hm θ) (relationLeftWord m)).sub
      (freeEvaluation_differentiable (canonicalGeneratorYCurve m hm θ) _
        (canonicalGeneratorYCurve_differentiable m hm θ) (relationRightWord m))

/-- A zero derivative of the actual relator forces zero derivative of the
actual residual. The actual relator base value is proved to be identity. -/
theorem canonicalYResidual_deriv_zero_of_relator_deriv_zero (m : ℕ) (hm : 2 ≤ m)
    (θ : SU2SmoothCharacterFamily.chamber m)
    (hz : deriv (fun y => (FreeGroup.lift (canonicalGeneratorYCurve m hm θ y)
      (CPresentation.relator m) : Matrix2))
        (SU2SmoothCharacterFamily.physicalRoot m hm θ.val) = 0) :
    deriv (canonicalYResidual m hm θ) (SU2SmoothCharacterFamily.physicalRoot m hm θ.val) = 0 := by
  have hQ := freeEvaluation_differentiable (canonicalGeneratorYCurve m hm θ) _
    (canonicalGeneratorYCurve_differentiable m hm θ) (CPresentation.relator m)
  have hV := freeEvaluation_differentiable (canonicalGeneratorYCurve m hm θ) _
    (canonicalGeneratorYCurve_differentiable m hm θ) (relationRightWord m)
  have hp := matrix_hasDerivAt_mul (hQ.hasDerivAt.sub_const 1) hV.hasDerivAt
  have hp' := hp.congr_of_eventuallyEq
    (Filter.Eventually.of_forall (canonicalYResidual_eq_relator_mul m hm θ))
  simpa only [hz, canonicalYRelator_base, Submonoid.coe_one, sub_self,
    zero_mul, zero_add] using hp'.deriv

/-- Genuine nonzero derivative of the actual SU2 relator on the chosen y-curve. -/
theorem canonicalYRelator_deriv_ne_zero (m : ℕ) (hm : 2 ≤ m)
    (θ : SU2SmoothCharacterFamily.chamber m) :
    deriv (fun y => (FreeGroup.lift (canonicalGeneratorYCurve m hm θ y)
      (CPresentation.relator m) : Matrix2))
        (SU2SmoothCharacterFamily.physicalRoot m hm θ.val) ≠ 0 := by
  intro hz
  have hR := canonicalYResidual_deriv_zero_of_relator_deriv_zero m hm θ hz
  have hP := (normalizingMatrix_y_contDiffAt θ.val _
    (canonicalChamberCoordinate_lt_one m hm θ)).differentiableAt (by simp)
  have hS := derivative_zero_of_intertwining
    (canonicalYResidual_differentiable m hm θ)
    ((scalarResidual_contDiff m θ.val).differentiable (by simp) _)
    hP
    (canonicalYResidual_base m hm θ) (scalarResidual_base m hm θ) hR
    (SU2Characters.normalizingMatrix_det_ne_zero
      (SU2SmoothCharacterFamily.rootPoint m hm θ.val θ.property).theta_pos
      (SU2SmoothCharacterFamily.rootPoint m hm θ.val θ.property).theta_lt_half_pi.le
      (canonicalChamberCoordinate_lt_one m hm θ))
    (canonicalYResidual_intertwining m hm θ)
  exact scalarResidual_deriv_ne_zero m hm θ hS

/-- The derivative is the native full relator map on the actual su2 velocities. -/
theorem canonicalFamilyRelator_velocity_ne_zero (m : ℕ) (hm : 2 ≤ m)
    (θ : SU2SmoothCharacterFamily.chamber m) :
    canonicalFamilyRelatorMap m hm θ (canonicalYVelocity m hm θ) ≠ 0 := by
  intro hz
  have hd := canonicalFamilyRelator_deriv m hm θ (canonicalGeneratorYCurve m hm θ) _
    (canonicalGeneratorYCurve_differentiable m hm θ) (canonicalGeneratorYCurve_base m hm θ)
  change deriv (fun y => (FreeGroup.lift (canonicalGeneratorYCurve m hm θ y)
    (CPresentation.relator m) : Matrix2))
      (SU2SmoothCharacterFamily.physicalRoot m hm θ.val) =
        (canonicalFamilyRelatorMap m hm θ (canonicalYVelocity m hm θ) : Matrix2) at hd
  rw [hz] at hd
  exact canonicalYRelator_deriv_ne_zero m hm θ hd

theorem canonicalFamilyRelator_gauge_zero (m : ℕ) (hm : 2 ≤ m)
    (θ : SU2SmoothCharacterFamily.chamber m) (Y : su2) :
    canonicalFamilyRelatorMap m hm θ
      (fun gen => coboundaryCocycle (SU2SmoothCharacterFamily.representation m hm θ) Y
        (PresentedGroup.of gen)) = 0 :=
  (canonicalFamilyCocyclesEquiv m hm θ
    (coboundaryCocycle (SU2SmoothCharacterFamily.representation m hm θ) Y)).property

/-- The actual fixed-trace generator velocity has only a residual gauge part
and the literal transverse part, with real coefficients. -/
theorem canonicalYVelocity_gauge_transverse (m : ℕ) (hm : 2 ≤ m)
    (θ : SU2SmoothCharacterFamily.chamber m) :
    ∃ c d : ℝ, canonicalYVelocity m hm θ =
      (fun gen => coboundaryCocycle (SU2SmoothCharacterFamily.representation m hm θ)
        (c • diagonalLie) (PresentedGroup.of gen)) + d • transverseAssignment := by
  have htrace := canonicalYVelocity_partner_trace_zero m hm θ
  rw [canonicalChamberPartner m hm θ] at htrace
  obtain ⟨c, d, hs⟩ := fixedTrace_partner_slice θ.val
    (SU2SmoothCharacterFamily.physicalRoot m hm θ.val)
    (SU2SmoothCharacterFamily.rootPoint m hm θ.val θ.property).theta_pos
    (SU2SmoothCharacterFamily.rootPoint m hm θ.val θ.property).theta_lt_half_pi.le
    (canonicalChamberCoordinate_lt_one m hm θ) (canonicalYVelocity m hm θ .b) htrace
  refine ⟨c, d, ?_⟩
  funext gen
  cases gen with
  | a =>
      change canonicalYVelocity m hm θ .a =
        adjointDifference (SU2SmoothCharacterFamily.representation m hm θ (CPresentation.meridian m))
          (c • diagonalLie) + d • (0 : su2)
      rw [canonicalYVelocity_meridian, canonicalChamberMeridian m hm θ,
        map_smul, diagonalGauge_meridian]
      simp only [smul_zero, zero_add]
  | b =>
      change canonicalYVelocity m hm θ .b =
        adjointDifference (SU2SmoothCharacterFamily.representation m hm θ (CPresentation.secondGenerator m))
          (c • diagonalLie) + d • transverseLie
      rw [canonicalChamberPartner m hm θ, map_smul]
      exact hs

/-- Scheme-sensitive native transverse relator nonvanishing, depending only
on the actual constructed chamber point and m >= 2. -/
theorem canonicalFamilyRelator_transverse_ne_zero (m : ℕ) (hm : 2 ≤ m)
    (θ : SU2SmoothCharacterFamily.chamber m) :
    canonicalFamilyRelatorMap m hm θ transverseAssignment ≠ 0 := by
  intro hz
  obtain ⟨c, d, he⟩ := canonicalYVelocity_gauge_transverse m hm θ
  apply canonicalFamilyRelator_velocity_ne_zero m hm θ
  rw [he, map_add, map_smul, canonicalFamilyRelator_gauge_zero, hz, smul_zero, add_zero]

end KnotHolonomy.Handoff20261011.BirthMeridionalRelatorNonzero
