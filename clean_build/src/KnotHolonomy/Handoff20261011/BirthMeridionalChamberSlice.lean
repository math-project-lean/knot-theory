import KnotHolonomy.Handoff20261011.BirthMeridionalNoncommuting
import KnotHolonomy.Handoff20261011.BirthMeridionalRestriction

/-!
# Actual meridional cocycle slice on the canonical noncommuting chamber

Every actual native meridional cocycle is reduced by two genuine coboundaries
to the literal transverse generator assignment. Its remaining scalar obeys
the actual linearized relator equation. No nonvanishing of that relator on
the transverse vector, or meridional H1 vanishing, is assumed or concluded.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
open scoped Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.Handoff20261011.BirthMeridionalChamberSlice

open KnotHolonomy.Family
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.RepresentationDeformation
open BirthMeridionalNoncommuting
attribute [local instance] LieRing.ofAssociativeRing
local instance chamberSliceSU2Module : Module ℝ su2 :=
  (inferInstance : NormedSpace ℝ su2).toModule

theorem canonicalChamberCoordinate_lt_one (m : ℕ) (hm : 2 ≤ m)
    (θ : SU2SmoothCharacterFamily.chamber m) :
    |SU2Characters.coordinate θ.val (SU2SmoothCharacterFamily.physicalRoot m hm θ.val)| < 1 :=
  SU2Characters.coordinate_abs_lt_one
    (SU2SmoothCharacterFamily.rootPoint m hm θ.val θ.property).theta_pos
    (SU2SmoothCharacterFamily.rootPoint m hm θ.val θ.property).theta_lt_half_pi.le
    (SU2SmoothCharacterFamily.physicalRoot_spec m hm θ.property).1.1
    (SU2SmoothCharacterFamily.physicalRoot_spec m hm θ.property).1.2

/-- The same canonical actual partner, including its actual physical root. -/
theorem canonicalChamberPartner (m : ℕ) (hm : 2 ≤ m)
    (θ : SU2SmoothCharacterFamily.chamber m) :
    SU2SmoothCharacterFamily.representation m hm θ (CPresentation.secondGenerator m) =
      SU2Characters.partner θ.val (SU2SmoothCharacterFamily.physicalRoot m hm θ.val)
        (canonicalChamberCoordinate_lt_one m hm θ) := by
  apply Subtype.ext
  exact SU2SmoothCharacterFamily.representation_partner_matrix m hm θ

/-- Literal native cocycle normal form with its genuine remaining relator
equation. The actual ordinary H1 class is preserved throughout. -/
theorem canonical_meridional_cocycle_normal_form (m : ℕ) (hm : 2 ≤ m)
    (θ : SU2SmoothCharacterFamily.chamber m)
    (τ : groupCohomology.cocycles₁
      (adjointRep (SU2SmoothCharacterFamily.representation m hm θ)))
    (hτ : τ ∈ meridionalCocycles (SU2SmoothCharacterFamily.representation m hm θ)
      (CPresentation.meridian m)) :
    ∃ (Y : su2) (c d : ℝ),
      let ρ := SU2SmoothCharacterFamily.representation m hm θ
      let σ := (τ - coboundaryCocycle ρ Y) - coboundaryCocycle ρ (c • diagonalLie)
      σ (CPresentation.meridian m) = 0 ∧
      σ (CPresentation.secondGenerator m) = d • transverseLie ∧
      groupCohomology.H1π (adjointRep ρ) σ = groupCohomology.H1π (adjointRep ρ) τ ∧
      canonicalFamilyRelatorMap m hm θ (d • transverseAssignment) = 0 := by
  let ρ := SU2SmoothCharacterFamily.representation m hm θ
  obtain ⟨Y, hYμ, hYclass⟩ := exists_meridional_normalization ρ (CPresentation.meridian m) τ hτ
  let τ₁ := τ - coboundaryCocycle ρ Y
  have hτ₁μ : τ₁ (CPresentation.meridian m) = 0 := hYμ
  have htrace := family_cocycle_second_trace_zero m ρ τ₁ hτ₁μ
  have hB : ρ (CPresentation.secondGenerator m) =
      SU2Characters.partner θ.val (SU2SmoothCharacterFamily.physicalRoot m hm θ.val)
        (canonicalChamberCoordinate_lt_one m hm θ) := canonicalChamberPartner m hm θ
  rw [hB] at htrace
  obtain ⟨c, d, hs⟩ := fixedTrace_partner_slice θ.val
    (SU2SmoothCharacterFamily.physicalRoot m hm θ.val)
    (SU2SmoothCharacterFamily.rootPoint m hm θ.val θ.property).theta_pos
    (SU2SmoothCharacterFamily.rootPoint m hm θ.val θ.property).theta_lt_half_pi.le
    (canonicalChamberCoordinate_lt_one m hm θ) (τ₁ (CPresentation.secondGenerator m)) htrace
  let σ := τ₁ - coboundaryCocycle ρ (c • diagonalLie)
  have hσμ : σ (CPresentation.meridian m) = 0 := by
    change τ₁ (CPresentation.meridian m) -
      adjointDifference (ρ (CPresentation.meridian m)) (c • diagonalLie) = 0
    rw [hτ₁μ, canonicalChamberMeridian m hm θ, map_smul, diagonalGauge_meridian, smul_zero, sub_self]
  have hσb : σ (CPresentation.secondGenerator m) = d • transverseLie := by
    change τ₁ (CPresentation.secondGenerator m) -
      adjointDifference (ρ (CPresentation.secondGenerator m)) (c • diagonalLie) = d • transverseLie
    rw [hB, map_smul, hs]
    abel
  have hclass : groupCohomology.H1π (adjointRep ρ) σ =
      groupCohomology.H1π (adjointRep ρ) τ := by
    change groupCohomology.H1π (adjointRep ρ)
      (τ₁ - coboundaryCocycle ρ (c • diagonalLie)) = _
    rw [map_sub, coboundaryCocycle_H1_zero, sub_zero]
    exact hYclass
  have he : ((canonicalFamilyCocyclesEquiv m hm θ σ :
      LinearMap.ker (canonicalFamilyRelatorMap m hm θ)) : CPresentation.Generator → su2) =
        d • transverseAssignment := by
    funext gen
    cases gen with
    | a =>
        change σ (CPresentation.meridian m) = d • (0 : su2)
        rw [hσμ, smul_zero]
    | b =>
        change σ (CPresentation.secondGenerator m) = d • transverseLie
        exact hσb
  have hrel := (canonicalFamilyCocyclesEquiv m hm θ σ).property
  change canonicalFamilyRelatorMap m hm θ
    ((canonicalFamilyCocyclesEquiv m hm θ σ :
      LinearMap.ker (canonicalFamilyRelatorMap m hm θ)) : CPresentation.Generator → su2) = 0 at hrel
  rw [he] at hrel
  exact ⟨Y, c, d, hσμ, hσb, hclass, hrel⟩

end KnotHolonomy.Handoff20261011.BirthMeridionalChamberSlice
