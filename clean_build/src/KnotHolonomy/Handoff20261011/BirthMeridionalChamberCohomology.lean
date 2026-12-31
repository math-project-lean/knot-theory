import KnotHolonomy.Handoff20261011.BirthMeridionalRelatorNonzero

/-!
# Native meridional H1 on the actual noncommuting chamber

The actual cocycle normal form and the proved nonzero transverse relator
force every meridional class to vanish. The target of restriction is the
native group cohomology along the actual integral meridian-powers map.
No vanishing, regularity, finiteness, or Hessian conclusion is assumed.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
open scoped Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.Handoff20261011.BirthMeridionalChamberCohomology

open KnotHolonomy.Family
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.RepresentationDeformation
open BirthMeridionalNoncommuting BirthMeridionalChamberSlice
open BirthMeridionalRelatorNonzero BirthMeridionalCohomology BirthMeridionalRestriction
attribute [local instance] LieRing.ofAssociativeRing
local instance chamberCohomologySU2Module : Module ℝ su2 :=
  (inferInstance : NormedSpace ℝ su2).toModule

/-- Every actual native meridional cocycle has zero ordinary H1 class. -/
theorem noncommuting_chamber_meridional_H1π_zero (m : ℕ) (hm : 2 ≤ m)
    (θ : SU2SmoothCharacterFamily.chamber m)
    (τ : groupCohomology.cocycles₁
      (adjointRep (SU2SmoothCharacterFamily.representation m hm θ)))
    (hτ : τ ∈ meridionalCocycles (SU2SmoothCharacterFamily.representation m hm θ)
      (CPresentation.meridian m)) :
    groupCohomology.H1π (adjointRep (SU2SmoothCharacterFamily.representation m hm θ)) τ = 0 := by
  let ρ := SU2SmoothCharacterFamily.representation m hm θ
  obtain ⟨Y, c, d, hμ, hb, hclass, hrel⟩ :=
    canonical_meridional_cocycle_normal_form m hm θ τ hτ
  rw [map_smul] at hrel
  have hd : d = 0 := (smul_eq_zero.mp hrel).resolve_right
    (canonicalFamilyRelator_transverse_ne_zero m hm θ)
  let σ := (τ - coboundaryCocycle ρ Y) - coboundaryCocycle ρ (c • diagonalLie)
  have hσ : σ = 0 := by
    apply presented_cocycle_ext ρ
    intro gen
    cases gen with
    | a =>
        change σ (CPresentation.meridian m) = 0
        exact hμ
    | b =>
        change σ (CPresentation.secondGenerator m) = 0
        simpa only [hd, zero_smul] using hb
  change groupCohomology.H1π (adjointRep ρ) σ =
    groupCohomology.H1π (adjointRep ρ) τ at hclass
  rw [hσ, map_zero] at hclass
  exact hclass.symm

theorem noncommuting_chamber_meridionalH1Image_eq_bot (m : ℕ) (hm : 2 ≤ m)
    (θ : SU2SmoothCharacterFamily.chamber m) :
    meridionalH1Image (SU2SmoothCharacterFamily.representation m hm θ)
      (CPresentation.meridian m) = ⊥ := by
  apply le_antisymm _ bot_le
  rintro x ⟨τ, rfl⟩
  exact (Submodule.mem_bot ℝ).mpr
    (noncommuting_chamber_meridional_H1π_zero m hm θ τ.val τ.property)

/-- The actual native map to the cyclic meridian has zero kernel. -/
theorem noncommuting_chamber_nativeRestriction_ker_eq_bot (m : ℕ) (hm : 2 ≤ m)
    (θ : SU2SmoothCharacterFamily.chamber m) :
    LinearMap.ker (nativeCyclicRestriction (SU2SmoothCharacterFamily.representation m hm θ)
      (CPresentation.meridian m)) = ⊥ := by
  rw [← meridionalH1Image_eq_ker_nativeCyclicRestriction]
  exact noncommuting_chamber_meridionalH1Image_eq_bot m hm θ

theorem noncommuting_chamber_nativeRestriction_injective (m : ℕ) (hm : 2 ≤ m)
    (θ : SU2SmoothCharacterFamily.chamber m) :
    Function.Injective (nativeCyclicRestriction (SU2SmoothCharacterFamily.representation m hm θ)
      (CPresentation.meridian m)) :=
  LinearMap.ker_eq_bot.mp (noncommuting_chamber_nativeRestriction_ker_eq_bot m hm θ)

theorem noncommuting_chamber_meridionalH1Image_finiteDimensional (m : ℕ) (hm : 2 ≤ m)
    (θ : SU2SmoothCharacterFamily.chamber m) :
    FiniteDimensional ℝ (meridionalH1Image (SU2SmoothCharacterFamily.representation m hm θ)
      (CPresentation.meridian m)) := by
  rw [noncommuting_chamber_meridionalH1Image_eq_bot m hm θ]
  infer_instance

theorem noncommuting_chamber_meridionalH1Image_finrank_zero (m : ℕ) (hm : 2 ≤ m)
    (θ : SU2SmoothCharacterFamily.chamber m) :
    Module.finrank ℝ (meridionalH1Image (SU2SmoothCharacterFamily.representation m hm θ)
      (CPresentation.meridian m)) = 0 := by
  rw [noncommuting_chamber_meridionalH1Image_eq_bot m hm θ]
  exact finrank_bot ℝ _

theorem noncommuting_chamber_nativeRestriction_ker_finiteDimensional (m : ℕ) (hm : 2 ≤ m)
    (θ : SU2SmoothCharacterFamily.chamber m) :
    FiniteDimensional ℝ (LinearMap.ker
      (nativeCyclicRestriction (SU2SmoothCharacterFamily.representation m hm θ)
        (CPresentation.meridian m))) := by
  rw [noncommuting_chamber_nativeRestriction_ker_eq_bot m hm θ]
  infer_instance

theorem noncommuting_chamber_nativeRestriction_ker_finrank_zero (m : ℕ) (hm : 2 ≤ m)
    (θ : SU2SmoothCharacterFamily.chamber m) :
    Module.finrank ℝ (LinearMap.ker
      (nativeCyclicRestriction (SU2SmoothCharacterFamily.representation m hm θ)
        (CPresentation.meridian m))) = 0 := by
  rw [noncommuting_chamber_nativeRestriction_ker_eq_bot m hm θ]
  exact finrank_bot ℝ _

/-- Literal actual canonical consumer: H0 and meridional H1 vanish, with
finiteness and the actual native restriction kernel explicitly retained. -/
theorem noncommuting_chamber_native_cohomology (m : ℕ) (hm : 2 ≤ m)
    (θ : SU2SmoothCharacterFamily.chamber m) :
    FiniteDimensional ℝ (groupCohomology.H0
      (adjointRep (SU2SmoothCharacterFamily.representation m hm θ))) ∧
    Module.finrank ℝ (groupCohomology.H0
      (adjointRep (SU2SmoothCharacterFamily.representation m hm θ))) = 0 ∧
    meridionalH1Image (SU2SmoothCharacterFamily.representation m hm θ)
      (CPresentation.meridian m) = ⊥ ∧
    FiniteDimensional ℝ (meridionalH1Image (SU2SmoothCharacterFamily.representation m hm θ)
      (CPresentation.meridian m)) ∧
    Module.finrank ℝ (meridionalH1Image (SU2SmoothCharacterFamily.representation m hm θ)
      (CPresentation.meridian m)) = 0 ∧
    LinearMap.ker (nativeCyclicRestriction (SU2SmoothCharacterFamily.representation m hm θ)
      (CPresentation.meridian m)) = ⊥ :=
  ⟨noncommuting_chamber_adjoint_H0_finiteDimensional m hm θ,
    noncommuting_chamber_adjoint_H0_finrank_zero m hm θ,
    noncommuting_chamber_meridionalH1Image_eq_bot m hm θ,
    noncommuting_chamber_meridionalH1Image_finiteDimensional m hm θ,
    noncommuting_chamber_meridionalH1Image_finrank_zero m hm θ,
    noncommuting_chamber_nativeRestriction_ker_eq_bot m hm θ⟩

end KnotHolonomy.Handoff20261011.BirthMeridionalChamberCohomology
