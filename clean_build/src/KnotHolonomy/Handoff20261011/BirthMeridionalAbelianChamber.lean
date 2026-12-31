import KnotHolonomy.Handoff20261011.BirthMeridionalRestriction

/-!
# Actual abelian meridional cohomology throughout the physical chamber

The actual presented cocycle equation is used on the whole native su2 carrier.
Its coefficient is explicitly nonzero on thetaStar < theta <= 1/m, including
the upper endpoint.  The resulting actual meridional H1 vanishing concerns the
abelian endpoint family.  The noncommuting endpoint and analytic Hessian remain
separate statements.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open scoped Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.Handoff20261011.BirthMeridionalAbelianChamber

open KnotHolonomy.Family
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.SingularAnalysis
open BirthAdjointFixedSpace BirthPresentationCocycleRelation
open BirthMeridionalCohomology BirthMeridionalRestriction
attribute [local instance] LieRing.ofAssociativeRing
local instance chamberSU2Module : Module ℝ su2 :=
  (inferInstance : NormedSpace ℝ su2).toModule

@[simp] theorem rootProjection_diagonalLie : SU2Coordinates.rootProjection diagonalLie = 0 := rfl

/-- The genuine relator operator on every native su2 vector, at every real angle. -/
theorem birthRelationOperator_full_coordinates (m : ℕ) (θ : ℝ) (A : su2) :
    birthRelationOperator m (SU2Characters.meridian θ) A =
      SU2Coordinates.diagonalProjection A • diagonalLie +
        (1 - 4 * (m : ℝ)^2 * Real.sin θ ^ 2) •
          (⟨X (SU2Coordinates.rootProjection A), X_mem_su2 _⟩ : su2) := by
  have hdec : A = SU2Coordinates.diagonalProjection A • diagonalLie +
      (⟨X (SU2Coordinates.rootProjection A), X_mem_su2 _⟩ : su2) := by
    apply Subtype.ext
    change (A : Matrix2) = (matrixCoordinates A).1 • H + X (matrixCoordinates A).2
    exact (coordinateMatrix_matrixCoordinates A).symm.trans (coordinateMatrix_eq (matrixCoordinates A))
  calc
    birthRelationOperator m (SU2Characters.meridian θ) A =
        birthRelationOperator m (SU2Characters.meridian θ)
          (SU2Coordinates.diagonalProjection A • diagonalLie +
            (⟨X (SU2Coordinates.rootProjection A), X_mem_su2 _⟩ : su2)) :=
      congrArg (birthRelationOperator m (SU2Characters.meridian θ)) hdec
    _ = _ := by
      rw [map_add, map_smul]
      change SU2Coordinates.diagonalProjection A •
          birthRelationOperator m (SU2Characters.meridian θ) ⟨H, H_mem_su2⟩ +
        birthRelationOperator m (SU2Characters.meridian θ)
          ⟨X (SU2Coordinates.rootProjection A), X_mem_su2 _⟩ = _
      rw [birthRelationOperator_axis, birthRelationOperator_offdiag]
      rfl

/-- A nonzero explicit root coefficient gives no relator-kernel vector.
This auxiliary scalar criterion is proved, and is then discharged on the chamber. -/
theorem birthRelationOperator_eq_zero_iff_of_coefficient_ne_zero (m : ℕ) (θ : ℝ)
    (hc : 1 - 4 * (m : ℝ)^2 * Real.sin θ ^ 2 ≠ 0) (A : su2) :
    birthRelationOperator m (SU2Characters.meridian θ) A = 0 ↔ A = 0 := by
  constructor
  · intro h
    rw [birthRelationOperator_full_coordinates] at h
    have hd : SU2Coordinates.diagonalProjection A = 0 := by
      have hh := congrArg SU2Coordinates.diagonalProjection h
      simpa only [map_add, map_smul, diagonalProjection_diagonalLie,
        diagonalProjection_offdiag, smul_zero, add_zero, smul_eq_mul, mul_one, mul_zero, map_zero] using hh
    have hr : (1 - 4 * (m : ℝ)^2 * Real.sin θ ^ 2) • SU2Coordinates.rootProjection A = 0 := by
      have hh := congrArg SU2Coordinates.rootProjection h
      simpa only [map_add, map_smul, rootProjection_diagonalLie, rootProjection_offdiag,
        smul_zero, zero_add, map_zero] using hh
    have hz : SU2Coordinates.rootProjection A = 0 := (smul_eq_zero.mp hr).resolve_left hc
    have he := SU2Coordinates.reconstruct A
    rw [hd, hz, map_zero, map_zero, zero_add] at he
    exact he.symm
  · intro h
    rw [h, map_zero]

/-- All actual meridional cocycles are actual coboundaries when the explicit
abelian relator coefficient is nonzero. -/
theorem abelian_meridional_H1π_zero_of_coefficient_ne_zero (m : ℕ) (θ : ℝ)
    (hc : 1 - 4 * (m : ℝ)^2 * Real.sin θ ^ 2 ≠ 0)
    (τ : groupCohomology.cocycles₁ (adjointRep (birthAbelianRepresentation m θ)))
    (hτ : τ ∈ meridionalCocycles (birthAbelianRepresentation m θ) (CPresentation.meridian m)) :
    groupCohomology.H1π (adjointRep (birthAbelianRepresentation m θ)) τ = 0 := by
  let ρ := birthAbelianRepresentation m θ
  have hab : ρ (CPresentation.meridian m) = ρ (CPresentation.secondGenerator m) :=
    (birthAbelianRepresentation_generator m θ .a).trans (birthAbelianRepresentation_generator m θ .b).symm
  have hr := birthAbelian_cocycle_relation m θ τ
  have hd := (birthRelationOperator_eq_zero_iff_of_coefficient_ne_zero m θ hc _).mp hr
  have he : τ (CPresentation.meridian m) = τ (CPresentation.secondGenerator m) := sub_eq_zero.mp hd
  obtain ⟨Y, hY⟩ := hτ
  change adjointDifference (ρ (CPresentation.meridian m)) Y = τ (CPresentation.meridian m) at hY
  have hcb : τ = coboundaryCocycle ρ Y := by
    apply presented_cocycle_ext ρ
    intro gen
    cases gen with
    | a =>
        change τ (CPresentation.meridian m) = adjointDifference (ρ (CPresentation.meridian m)) Y
        exact hY.symm
    | b =>
        change τ (CPresentation.secondGenerator m) = adjointDifference (ρ (CPresentation.secondGenerator m)) Y
        rw [← he, ← hab]
        exact hY.symm
  rw [hcb]
  exact coboundaryCocycle_H1_zero ρ Y

theorem abelian_meridionalH1Image_eq_bot_of_coefficient_ne_zero (m : ℕ) (θ : ℝ)
    (hc : 1 - 4 * (m : ℝ)^2 * Real.sin θ ^ 2 ≠ 0) :
    meridionalH1Image (birthAbelianRepresentation m θ) (CPresentation.meridian m) = ⊥ := by
  apply le_antisymm _ bot_le
  rintro x ⟨τ, rfl⟩
  exact (Submodule.mem_bot ℝ).mpr
    (abelian_meridional_H1π_zero_of_coefficient_ne_zero m θ hc τ.val τ.property)

/-- The sine is strictly beyond its physical birth value on the full right chamber. -/
theorem chamber_sin_gt_birth (m : ℕ) (hm : 2 ≤ m) (θ : ℝ)
    (hlo : birthStarAngle m < θ) (hhi : θ ≤ 1 / (m : ℝ)) :
    1 / (2 * (m : ℝ)) < Real.sin θ := by
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have hhalf : 1 / (m : ℝ) ≤ (1 / 2 : ℝ) := by
    apply (div_le_iff₀ hmpos).mpr
    nlinarith
  have hθhi : θ ≤ Real.pi / 2 := by
    have hpi := Real.pi_gt_three
    linarith
  rw [← sin_birthStarAngle m hm]
  exact Real.sin_lt_sin_of_lt_of_le_pi_div_two
    (Real.neg_pi_div_two_le_arcsin _) hθhi hlo

/-- The coefficient is strictly negative throughout thetaStar < theta <= 1/m. -/
theorem chamber_relator_coefficient_neg (m : ℕ) (hm : 2 ≤ m) (θ : ℝ)
    (hlo : birthStarAngle m < θ) (hhi : θ ≤ 1 / (m : ℝ)) :
    1 - 4 * (m : ℝ)^2 * Real.sin θ ^ 2 < 0 := by
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hden : (0 : ℝ) < 2 * (m : ℝ) := by linarith
  have hs := chamber_sin_gt_birth m hm θ hlo hhi
  have hp : (1 : ℝ) < Real.sin θ * (2 * (m : ℝ)) := (div_lt_iff₀ hden).mp hs
  nlinarith [sq_nonneg (2 * (m : ℝ) * Real.sin θ - 1)]

/-- Every genuine abelian endpoint meridional class vanishes over the entire
physical chamber, with no cohomology-vanishing hypothesis. -/
theorem abelian_chamber_meridional_H1π_zero (m : ℕ) (hm : 2 ≤ m) (θ : ℝ)
    (hlo : birthStarAngle m < θ) (hhi : θ ≤ 1 / (m : ℝ))
    (τ : groupCohomology.cocycles₁ (adjointRep (birthAbelianRepresentation m θ)))
    (hτ : τ ∈ meridionalCocycles (birthAbelianRepresentation m θ) (CPresentation.meridian m)) :
    groupCohomology.H1π (adjointRep (birthAbelianRepresentation m θ)) τ = 0 :=
  abelian_meridional_H1π_zero_of_coefficient_ne_zero m θ
    (ne_of_lt (chamber_relator_coefficient_neg m hm θ hlo hhi)) τ hτ

theorem abelian_chamber_meridionalH1Image_eq_bot (m : ℕ) (hm : 2 ≤ m) (θ : ℝ)
    (hlo : birthStarAngle m < θ) (hhi : θ ≤ 1 / (m : ℝ)) :
    meridionalH1Image (birthAbelianRepresentation m θ) (CPresentation.meridian m) = ⊥ :=
  abelian_meridionalH1Image_eq_bot_of_coefficient_ne_zero m θ
    (ne_of_lt (chamber_relator_coefficient_neg m hm θ hlo hhi))

theorem abelian_chamber_nativeRestriction_ker_eq_bot (m : ℕ) (hm : 2 ≤ m) (θ : ℝ)
    (hlo : birthStarAngle m < θ) (hhi : θ ≤ 1 / (m : ℝ)) :
    LinearMap.ker (nativeCyclicRestriction (birthAbelianRepresentation m θ) (CPresentation.meridian m)) = ⊥ := by
  rw [← meridionalH1Image_eq_ker_nativeCyclicRestriction]
  exact abelian_chamber_meridionalH1Image_eq_bot m hm θ hlo hhi

theorem abelian_chamber_meridionalH1Image_finiteDimensional (m : ℕ) (hm : 2 ≤ m) (θ : ℝ)
    (hlo : birthStarAngle m < θ) (hhi : θ ≤ 1 / (m : ℝ)) :
    FiniteDimensional ℝ (meridionalH1Image (birthAbelianRepresentation m θ) (CPresentation.meridian m)) := by
  rw [abelian_chamber_meridionalH1Image_eq_bot m hm θ hlo hhi]
  infer_instance

theorem abelian_chamber_meridionalH1Image_finrank_zero (m : ℕ) (hm : 2 ≤ m) (θ : ℝ)
    (hlo : birthStarAngle m < θ) (hhi : θ ≤ 1 / (m : ℝ)) :
    Module.finrank ℝ (meridionalH1Image (birthAbelianRepresentation m θ) (CPresentation.meridian m)) = 0 := by
  rw [abelian_chamber_meridionalH1Image_eq_bot m hm θ hlo hhi]
  exact finrank_bot ℝ _

/-- The actual abelian stabilizer is retained as a real scalar line throughout the chamber. -/
theorem abelian_chamber_adjoint_invariants_eq (m : ℕ) (hm : 2 ≤ m) (θ : ℝ)
    (hlo : birthStarAngle m < θ) (hhi : θ ≤ 1 / (m : ℝ)) :
    (adjointRep (birthAbelianRepresentation m θ)).ρ.invariants = Submodule.span ℝ {diagonalLie} := by
  have hs : 0 < Real.sin θ := lt_trans (birth_reciprocal_bounds m hm).1
    (chamber_sin_gt_birth m hm θ hlo hhi)
  exact adjoint_invariants_eq_diagonal_span (birthAbelianRepresentation m θ)
    (CPresentation.meridian m) θ (birthAbelian_meridian m θ) hs.ne'
    (birthAbelian_image_commute_meridian m θ)

theorem abelian_chamber_adjoint_H0_finrank_one (m : ℕ) (hm : 2 ≤ m) (θ : ℝ)
    (hlo : birthStarAngle m < θ) (hhi : θ ≤ 1 / (m : ℝ)) :
    Module.finrank ℝ (groupCohomology.H0 (adjointRep (birthAbelianRepresentation m θ))) = 1 := by
  rw [(groupCohomology.H0Iso (adjointRep (birthAbelianRepresentation m θ))).toLinearEquiv.finrank_eq]
  rw [abelian_chamber_adjoint_invariants_eq m hm θ hlo hhi, ← birth_adjoint_invariants_eq m hm]
  exact birth_adjoint_invariants_finrank_one m hm

/-- A literal full-chamber abelian consumer retains H0=1 and proves native
meridional H1 vanishing. It is not a noncommuting-endpoint or Hessian theorem. -/
theorem abelian_chamber_native_cohomology (m : ℕ) (hm : 2 ≤ m) (θ : ℝ)
    (hlo : birthStarAngle m < θ) (hhi : θ ≤ 1 / (m : ℝ)) :
    Module.finrank ℝ (groupCohomology.H0 (adjointRep (birthAbelianRepresentation m θ))) = 1 ∧
    meridionalH1Image (birthAbelianRepresentation m θ) (CPresentation.meridian m) = ⊥ ∧
    LinearMap.ker (nativeCyclicRestriction (birthAbelianRepresentation m θ) (CPresentation.meridian m)) = ⊥ :=
  ⟨abelian_chamber_adjoint_H0_finrank_one m hm θ hlo hhi,
    abelian_chamber_meridionalH1Image_eq_bot m hm θ hlo hhi,
    abelian_chamber_nativeRestriction_ker_eq_bot m hm θ hlo hhi⟩

end KnotHolonomy.Handoff20261011.BirthMeridionalAbelianChamber
