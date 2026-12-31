import KnotHolonomy.Handoff20261011.BirthMeridionalTransport

/-!
# Root-valued birth cocycles on the actual peripheral commuting pair

The genuine cocycle identity and a genuine meridional coboundary normalization
are used first.  The birth relator forces the diagonal generator difference to
vanish.  Adjoint commutation preserves the native meridional range, so actual
generation propagates the root-plane condition to every group element.  A
normalized cocycle therefore vanishes on every element commuting with the
noncentral meridian.  No longitude representation value, preferred framing,
Hodge conclusion, or peripheral vanishing certificate is an input.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open scoped Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.Handoff20261011.BirthPeripheralRootCocycle

open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Family
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.FlatCorrespondence
open BirthAdjointFixedSpace BirthMeridionalCohomology BirthMeridionalTransport
attribute [local instance] LieRing.ofAssociativeRing
local instance peripheralRootSU2Module : Module ℝ su2 :=
  (inferInstance : NormedSpace ℝ su2).toModule

variable {G : Type} [Group G]

/-- The actual commuting-pair relation for Mathlib's native adjoint cocycle. -/
theorem cocycle_commuting_identity (ρ : G →* SU2)
    (τ : groupCohomology.cocycles₁ (adjointRep ρ)) (μ ell : G)
    (hcomm : Commute μ ell) :
    adjointDifference (ρ μ) (τ ell) = adjointDifference (ρ ell) (τ μ) := by
  have h : τ μ + adjointLinear (ρ μ) (τ ell) =
      τ ell + adjointLinear (ρ ell) (τ μ) := by
    rw [← cocycle_mul ρ τ μ ell, ← cocycle_mul ρ τ ell μ, hcomm.eq]
  change adjointLinear (ρ μ) (τ ell) - τ ell =
    adjointLinear (ρ ell) (τ μ) - τ μ
  apply (sub_eq_sub_iff_add_eq_add).mpr
  simpa only [add_comm] using h

/-- Literal group commutation makes the two genuine adjoint operators commute. -/
theorem adjoint_commuting_apply (U V : SU2) (hcomm : Commute U V) (Y : su2) :
    adjointLinear U (adjointLinear V Y) = adjointLinear V (adjointLinear U Y) := by
  change (adjointLinear U * adjointLinear V) Y =
    (adjointLinear V * adjointLinear U) Y
  rw [← adjointLinear_mul, ← adjointLinear_mul, hcomm.eq]

/-- The actual range of Ad(V)-1 is preserved by every adjoint commuting with V. -/
theorem adjoint_preserves_difference_range (U V : SU2) (hcomm : Commute U V)
    (A : su2) (hA : A ∈ LinearMap.range (adjointDifference V)) :
    adjointLinear U A ∈ LinearMap.range (adjointDifference V) := by
  obtain ⟨Y, rfl⟩ := hA
  refine ⟨adjointLinear U Y, ?_⟩
  change adjointLinear V (adjointLinear U Y) - adjointLinear U Y =
    adjointLinear U (adjointLinear V Y - Y)
  rw [map_sub, adjoint_commuting_apply U V hcomm Y]

/-- At the physical birth point, every actual image preserves the native root plane. -/
theorem birth_adjoint_preserves_root (m : ℕ) (hm : 2 ≤ m)
    (g : CPresentation.Presented m) (A : su2)
    (hA : SU2Coordinates.diagonalProjection A = 0) :
    SU2Coordinates.diagonalProjection
      (adjointLinear (birthAbelianRepresentation m (birthStarAngle m) g) A) = 0 := by
  have hcomm := birthAbelian_image_commute_meridian m (birthStarAngle m) g
  rw [birthAbelian_meridian] at hcomm
  apply (mem_adjointDifference_meridian_iff_diagonal_zero (birthStarAngle m)
    (sin_birthStarAngle_ne_zero m hm) _).mp
  apply adjoint_preserves_difference_range _ _ hcomm A
  exact (mem_adjointDifference_meridian_iff_diagonal_zero (birthStarAngle m)
    (sin_birthStarAngle_ne_zero m hm) A).mpr hA

/-- Normalization and the actual birth relator kill the second diagonal generator value. -/
theorem birth_normalized_second_root (m : ℕ) (hm : 2 ≤ m)
    (τ : groupCohomology.cocycles₁ (adjointRep
      (birthAbelianRepresentation m (birthStarAngle m))))
    (hμ : τ (CPresentation.meridian m) = 0) :
    SU2Coordinates.diagonalProjection (τ (CPresentation.secondGenerator m)) = 0 := by
  have h := birth_generatorDifference_diagonal_zero m hm τ
  change SU2Coordinates.diagonalProjection
    (τ (CPresentation.meridian m) - τ (CPresentation.secondGenerator m)) = 0 at h
  rw [hμ, zero_sub, map_neg] at h
  exact neg_eq_zero.mp h

/-- The two actual generators generate the actual quotient, so root-valuedness is global. -/
theorem birth_normalized_root_valued (m : ℕ) (hm : 2 ≤ m)
    (τ : groupCohomology.cocycles₁ (adjointRep
      (birthAbelianRepresentation m (birthStarAngle m))))
    (hμ : τ (CPresentation.meridian m) = 0) (g : CPresentation.Presented m) :
    SU2Coordinates.diagonalProjection (τ g) = 0 := by
  let S : Subgroup (CPresentation.Presented m) :=
    { carrier := {g | SU2Coordinates.diagonalProjection (τ g) = 0}
      one_mem' := by
        change SU2Coordinates.diagonalProjection (τ 1) = 0
        rw [groupCohomology.cocycles₁_map_one, map_zero]
      mul_mem' := by
        intro a b ha hb
        change SU2Coordinates.diagonalProjection (τ (a * b)) = 0
        rw [cocycle_mul, map_add, ha, birth_adjoint_preserves_root m hm a (τ b) hb,
          add_zero]
      inv_mem' := by
        intro a ha
        change SU2Coordinates.diagonalProjection (τ a⁻¹) = 0
        rw [cocycle_inv, map_neg, birth_adjoint_preserves_root m hm a⁻¹ (τ a) ha,
          neg_zero] }
  apply PresentedGroup.generated_by (CPresentation.relations m) S _ g
  intro gen
  cases gen with
  | a =>
      change SU2Coordinates.diagonalProjection (τ (CPresentation.meridian m)) = 0
      rw [hμ, map_zero]
  | b =>
      exact birth_normalized_second_root m hm τ hμ

/-- A root-plane vector fixed by the noncentral meridian is literally zero. -/
theorem root_meridian_fixed_eq_zero (θ : ℝ) (hθ : Real.sin θ ≠ 0) (Y : su2)
    (hroot : SU2Coordinates.diagonalProjection Y = 0)
    (hfixed : adjointLinear (SU2Characters.meridian θ) Y = Y) : Y = 0 := by
  obtain ⟨a, rfl⟩ := (adjoint_meridian_fixed_iff θ hθ Y).mp hfixed
  have ha : a = 0 := by
    simpa only [map_smul, diagonalProjection_diagonalLie, smul_eq_mul, mul_one] using hroot
  rw [ha, zero_smul]

/-- After killing the meridian value, the actual commuting identity forces fixedness. -/
theorem normalized_commuting_value_fixed (ρ : G →* SU2)
    (τ : groupCohomology.cocycles₁ (adjointRep ρ)) (μ ell : G)
    (hcomm : Commute μ ell) (hμ : τ μ = 0) :
    adjointLinear (ρ μ) (τ ell) = τ ell := by
  have h := cocycle_commuting_identity ρ τ μ ell hcomm
  rw [hμ, map_zero] at h
  exact sub_eq_zero.mp h

/-- The birth cocycle vanishes on each actual element commuting with the meridian. -/
theorem birth_normalized_commuting_value_zero (m : ℕ) (hm : 2 ≤ m)
    (τ : groupCohomology.cocycles₁ (adjointRep
      (birthAbelianRepresentation m (birthStarAngle m))))
    (hμ : τ (CPresentation.meridian m) = 0) (ell : CPresentation.Presented m)
    (hcomm : Commute (CPresentation.meridian m) ell) : τ ell = 0 := by
  apply root_meridian_fixed_eq_zero (birthStarAngle m) (sin_birthStarAngle_ne_zero m hm)
    (τ ell) (birth_normalized_root_valued m hm τ hμ ell)
  have h := normalized_commuting_value_fixed _ τ (CPresentation.meridian m) ell hcomm hμ
  simpa only [birthAbelian_meridian] using h

/-- The proven full representation and meridian equalities transport global root-valuedness. -/
theorem identified_birth_normalized_root_valued (m : ℕ) (hm : 2 ≤ m)
    (ρ : G →* SU2) (e : G ≃* CPresentation.Presented m) (μ : G)
    (hρ : ρ = (birthAbelianRepresentation m (birthStarAngle m)).comp e.toMonoidHom)
    (hμ : e μ = CPresentation.meridian m)
    (τ : groupCohomology.cocycles₁ (adjointRep ρ)) (hτ : τ μ = 0) (g : G) :
    SU2Coordinates.diagonalProjection (τ g) = 0 := by
  subst ρ
  let σ := adjointCocyclesCompEquiv (birthAbelianRepresentation m (birthStarAngle m)) e τ
  have hσ : σ (CPresentation.meridian m) = 0 := by
    change τ (e.symm (CPresentation.meridian m)) = 0
    rw [← hμ, e.symm_apply_apply]
    exact hτ
  have hr := birth_normalized_root_valued m hm σ hσ (e g)
  change SU2Coordinates.diagonalProjection (τ (e.symm (e g))) = 0 at hr
  simpa only [e.symm_apply_apply] using hr

/-- Literal identified birth data turns actual peripheral commutation into vanishing. -/
theorem identified_birth_normalized_peripheral_zero (m : ℕ) (hm : 2 ≤ m)
    (ρ : G →* SU2) (e : G ≃* CPresentation.Presented m) (μ ell : G)
    (hρ : ρ = (birthAbelianRepresentation m (birthStarAngle m)).comp e.toMonoidHom)
    (hμ : e μ = CPresentation.meridian m) (hcomm : Commute μ ell)
    (τ : groupCohomology.cocycles₁ (adjointRep ρ)) (hτ : τ μ = 0) : τ ell = 0 := by
  have hvalue : ρ μ = SU2Characters.meridian (birthStarAngle m) := by
    rw [hρ]
    change birthAbelianRepresentation m (birthStarAngle m) (e μ) = _
    rw [hμ, birthAbelian_meridian]
  apply root_meridian_fixed_eq_zero (birthStarAngle m) (sin_birthStarAngle_ne_zero m hm)
    (τ ell) (identified_birth_normalized_root_valued m hm ρ e μ hρ hμ τ hτ ell)
  rw [← hvalue]
  exact normalized_commuting_value_fixed ρ τ μ ell hcomm hτ

/-- One actual coboundary kills both peripheral values and preserves the same native H1 class. -/
theorem exists_identified_birth_peripheral_normalization (m : ℕ) (hm : 2 ≤ m)
    (ρ : G →* SU2) (e : G ≃* CPresentation.Presented m) (μ ell : G)
    (hρ : ρ = (birthAbelianRepresentation m (birthStarAngle m)).comp e.toMonoidHom)
    (hμ : e μ = CPresentation.meridian m) (hcomm : Commute μ ell)
    (τ : groupCohomology.cocycles₁ (adjointRep ρ)) (hτ : τ ∈ meridionalCocycles ρ μ) :
    ∃ Y : su2, (τ - coboundaryCocycle ρ Y) μ = 0 ∧
      (∀ g : G, SU2Coordinates.diagonalProjection ((τ - coboundaryCocycle ρ Y) g) = 0) ∧
      (τ - coboundaryCocycle ρ Y) ell = 0 ∧
      groupCohomology.H1π (adjointRep ρ) (τ - coboundaryCocycle ρ Y) =
        groupCohomology.H1π (adjointRep ρ) τ := by
  obtain ⟨Y, hY, hH1⟩ := exists_meridional_normalization ρ μ τ hτ
  exact ⟨Y, hY,
    identified_birth_normalized_root_valued m hm ρ e μ hρ hμ (τ - coboundaryCocycle ρ Y) hY,
    identified_birth_normalized_peripheral_zero m hm ρ e μ ell hρ hμ hcomm
      (τ - coboundaryCocycle ρ Y) hY,
    hH1⟩

end KnotHolonomy.Handoff20261011.BirthPeripheralRootCocycle
