import KnotHolonomy.Handoff20261011.BirthAdjointFixedSpace

/-!
# Actual canonical noncommuting chamber stabilizer

Literal noncommutation of the two already constructed canonical generator
matrices forces the actual real su2 invariant submodule to vanish. The generic
matrix lemma is specialized to the produced whole-chamber representation.
This gives native H0, and does not identify an analytical Hessian kernel or
assert meridional H1 vanishing.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.Handoff20261011.BirthMeridionalNoncommuting

open KnotHolonomy.Family
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] LieRing.ofAssociativeRing
local instance noncommutingSU2Module : Module ℝ su2 :=
  (inferInstance : NormedSpace ℝ su2).toModule

variable {G : Type} [Group G]

/-- A noncentral diagonal meridian and a genuinely noncommuting image element
leave no nonzero vector in the native real adjoint invariant submodule. -/
theorem adjoint_invariants_eq_bot_of_noncommuting
    (ρ : G →* SU2) (μ g : G) (θ : ℝ)
    (hμ : ρ μ = SU2Characters.meridian θ) (hθ : Real.sin θ ≠ 0)
    (hnon : ρ μ * ρ g ≠ ρ g * ρ μ) :
    (adjointRep ρ).ρ.invariants = ⊥ := by
  apply le_antisymm _ bot_le
  intro Y hY
  have hYμ := hY μ
  change adjointLinear (ρ μ) Y = Y at hYμ
  rw [hμ] at hYμ
  obtain ⟨a, ha⟩ := (adjoint_meridian_fixed_iff θ hθ Y).mp hYμ
  have ha0 : a = 0 := by
    by_contra hane
    have hg := hY g
    change adjointLinear (ρ g) Y = Y at hg
    rw [ha, map_smul] at hg
    have hH : adjointLinear (ρ g) diagonalLie = diagonalLie :=
      (smul_right_injective su2 hane) hg
    have hcommH := (adjoint_fixed_iff_matrix_commute (ρ g) diagonalLie).mp hH
    have hcommμ := (commute_meridian_iff_commute_H θ hθ (ρ g : Matrix2)).mpr hcommH
    apply hnon
    apply Subtype.ext
    change (ρ μ : Matrix2) * (ρ g : Matrix2) = (ρ g : Matrix2) * (ρ μ : Matrix2)
    rw [hμ]
    exact hcommμ.symm
  apply (Submodule.mem_bot ℝ).mpr
  rw [ha, ha0, zero_smul]

/-- The exact already constructed canonical meridian as an actual SU2 equality. -/
theorem canonicalChamberMeridian (m : ℕ) (hm : 2 ≤ m)
    (θ : SU2SmoothCharacterFamily.chamber m) :
    SU2SmoothCharacterFamily.representation m hm θ (CPresentation.meridian m) =
      SU2Characters.meridian θ.val := by
  apply Subtype.ext
  exact SU2SmoothCharacterFamily.representation_meridian_matrix m hm θ

/-- The whole canonical open chamber has zero actual adjoint stabilizer. -/
theorem noncommuting_chamber_adjoint_invariants_eq_bot (m : ℕ) (hm : 2 ≤ m)
    (θ : SU2SmoothCharacterFamily.chamber m) :
    (adjointRep (SU2SmoothCharacterFamily.representation m hm θ)).ρ.invariants = ⊥ := by
  apply adjoint_invariants_eq_bot_of_noncommuting
    (SU2SmoothCharacterFamily.representation m hm θ)
    (CPresentation.meridian m) (CPresentation.secondGenerator m) θ.val
    (canonicalChamberMeridian m hm θ)
  · exact (SU2Characters.sin_pos
      (SU2SmoothCharacterFamily.rootPoint m hm θ.val θ.property).theta_pos
      (SU2SmoothCharacterFamily.rootPoint m hm θ.val θ.property).theta_lt_half_pi.le).ne'
  · exact SU2SmoothCharacterFamily.representation_noncommuting m hm θ

theorem noncommuting_chamber_adjoint_H0_finiteDimensional (m : ℕ) (hm : 2 ≤ m)
    (θ : SU2SmoothCharacterFamily.chamber m) :
    FiniteDimensional ℝ (groupCohomology.H0
      (adjointRep (SU2SmoothCharacterFamily.representation m hm θ))) := by
  letI : FiniteDimensional ℝ
      (adjointRep (SU2SmoothCharacterFamily.representation m hm θ)).ρ.invariants := by
    rw [noncommuting_chamber_adjoint_invariants_eq_bot m hm θ]
    infer_instance
  exact FiniteDimensional.of_injective (groupCohomology.H0Iso
    (adjointRep (SU2SmoothCharacterFamily.representation m hm θ))).toLinearEquiv.toLinearMap
    (groupCohomology.H0Iso
      (adjointRep (SU2SmoothCharacterFamily.representation m hm θ))).toLinearEquiv.injective

/-- Native group H0, computed from the actual canonical noncommuting representation. -/
theorem noncommuting_chamber_adjoint_H0_finrank_zero (m : ℕ) (hm : 2 ≤ m)
    (θ : SU2SmoothCharacterFamily.chamber m) :
    Module.finrank ℝ (groupCohomology.H0
      (adjointRep (SU2SmoothCharacterFamily.representation m hm θ))) = 0 := by
  rw [(groupCohomology.H0Iso
    (adjointRep (SU2SmoothCharacterFamily.representation m hm θ))).toLinearEquiv.finrank_eq]
  rw [noncommuting_chamber_adjoint_invariants_eq_bot m hm θ]
  exact finrank_bot ℝ _

/-- Literal native canonical consumer; no stabilizer or dimension certificate is supplied. -/
theorem noncommuting_chamber_native_H0 (m : ℕ) (hm : 2 ≤ m)
    (θ : SU2SmoothCharacterFamily.chamber m) :
    (adjointRep (SU2SmoothCharacterFamily.representation m hm θ)).ρ.invariants = ⊥ ∧
    FiniteDimensional ℝ (groupCohomology.H0
      (adjointRep (SU2SmoothCharacterFamily.representation m hm θ))) ∧
    Module.finrank ℝ (groupCohomology.H0
      (adjointRep (SU2SmoothCharacterFamily.representation m hm θ))) = 0 :=
  ⟨noncommuting_chamber_adjoint_invariants_eq_bot m hm θ,
    noncommuting_chamber_adjoint_H0_finiteDimensional m hm θ,
    noncommuting_chamber_adjoint_H0_finrank_zero m hm θ⟩

end KnotHolonomy.Handoff20261011.BirthMeridionalNoncommuting
