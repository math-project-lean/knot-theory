import KnotHolonomy.Handoff20261011.BirthMeridionalCohomology
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# The actual meridional image is the kernel of native cyclic restriction

The restriction map is Mathlib group cohomology functoriality along the actual
homomorphism n -> mu^n.  The coefficient system is the restriction of the
original adjoint representation.  The two directions are proved using actual
cocycles and actual coboundaries; no kernel equality is supplied as an input.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open scoped Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.Handoff20261011.BirthMeridionalRestriction

open CategoryTheory
open KnotHolonomy.Family
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Dots.Development.FlatCorrespondence
open BirthAdjointFixedSpace BirthMeridionalCohomology
attribute [local instance] LieRing.ofAssociativeRing
local instance restrictionSU2Module : Module ℝ su2 :=
  (inferInstance : NormedSpace ℝ su2).toModule

variable {G : Type} [Group G]

/-- The actual integer powers of the fixed meridian, without a quotient replacement. -/
def meridianPowers (μ : G) : Multiplicative ℤ →* G where
  toFun n := μ ^ n.toAdd
  map_one' := zpow_zero μ
  map_mul' a b := zpow_add μ a.toAdd b.toAdd

@[simp] theorem meridianPowers_ofAdd (μ : G) (n : ℤ) :
    meridianPowers μ (Multiplicative.ofAdd n) = μ ^ n := rfl

/-- The native ordinary H1 restriction to the same local system on meridian powers. -/
def nativeCyclicRestriction (ρ : G →* SU2) (μ : G) :
    groupCohomology.H1 (adjointRep ρ) →ₗ[ℝ]
      groupCohomology.H1 (Rep.res (meridianPowers μ) (adjointRep ρ)) :=
  (groupCohomology.map (meridianPowers μ)
    (𝟙 (Rep.res (meridianPowers μ) (adjointRep ρ))) 1).hom

/-- The actual cocycle pullback underlying native cyclic restriction. -/
def restrictMeridianCocycle (ρ : G →* SU2) (μ : G) :
    groupCohomology.cocycles₁ (adjointRep ρ) →ₗ[ℝ]
      groupCohomology.cocycles₁ (Rep.res (meridianPowers μ) (adjointRep ρ)) :=
  (groupCohomology.mapCocycles₁ (meridianPowers μ)
    (𝟙 (Rep.res (meridianPowers μ) (adjointRep ρ)))).hom

@[simp] theorem restrictMeridianCocycle_apply (ρ : G →* SU2) (μ : G)
    (τ : groupCohomology.cocycles₁ (adjointRep ρ)) (n : ℤ) :
    restrictMeridianCocycle ρ μ τ (Multiplicative.ofAdd n) = τ (μ ^ n) := rfl

theorem nativeCyclicRestriction_H1π (ρ : G →* SU2) (μ : G)
    (τ : groupCohomology.cocycles₁ (adjointRep ρ)) :
    nativeCyclicRestriction ρ μ (groupCohomology.H1π (adjointRep ρ) τ) =
      groupCohomology.H1π (Rep.res (meridianPowers μ) (adjointRep ρ))
        (restrictMeridianCocycle ρ μ τ) :=
  groupCohomology.H1π_comp_map_apply (meridianPowers μ)
    (𝟙 (Rep.res (meridianPowers μ) (adjointRep ρ))) τ

/-- A genuine cocycle on the integer group is zero if it vanishes at its
positive generator.  This is proved by integer induction on the cocycle identity. -/
theorem cyclicCocycle_eq_zero_of_generator (A : Rep ℝ (Multiplicative ℤ))
    (τ : groupCohomology.cocycles₁ A)
    (hτ : τ (Multiplicative.ofAdd (1 : ℤ)) = 0) : τ = 0 := by
  have step (n : ℤ) : τ (Multiplicative.ofAdd (n + 1)) = τ (Multiplicative.ofAdd n) := by
    rw [ofAdd_add]
    rw [(groupCohomology.mem_cocycles₁_iff (A := A) τ).mp τ.property]
    rw [hτ, map_zero, zero_add]
  have hz (n : ℤ) : τ (Multiplicative.ofAdd n) = 0 := by
    refine Int.induction_on n ?_ ?_ ?_
    · change τ 1 = 0
      exact groupCohomology.cocycles₁_map_one τ
    · intro i hi
      exact (step (i : ℤ)).trans hi
    · intro i hi
      have hs := (step (-(i : ℤ) - 1)).symm
      have he : -(i : ℤ) - 1 + 1 = -(i : ℤ) := by omega
      rw [he] at hs
      exact hs.trans hi
  apply groupCohomology.cocycles₁_ext
  intro n
  exact hz n.toAdd

/-- Two genuine integer-group cocycles are equal if they agree on the positive generator. -/
theorem cyclicCocycle_ext_generator (A : Rep ℝ (Multiplicative ℤ))
    (τ σ : groupCohomology.cocycles₁ A)
    (h : τ (Multiplicative.ofAdd (1 : ℤ)) = σ (Multiplicative.ofAdd (1 : ℤ))) : τ = σ := by
  apply sub_eq_zero.mp
  apply cyclicCocycle_eq_zero_of_generator A (τ - σ)
  change τ (Multiplicative.ofAdd (1 : ℤ)) - σ (Multiplicative.ofAdd (1 : ℤ)) = 0
  exact sub_eq_zero.mpr h

/-- Native cyclic restriction of a genuine H1 class vanishes exactly when its
cocycle has the actual meridional tangency condition. -/
theorem nativeCyclicRestriction_H1π_eq_zero_iff (ρ : G →* SU2) (μ : G)
    (τ : groupCohomology.cocycles₁ (adjointRep ρ)) :
    nativeCyclicRestriction ρ μ (groupCohomology.H1π (adjointRep ρ) τ) = 0 ↔
      τ ∈ meridionalCocycles ρ μ := by
  rw [nativeCyclicRestriction_H1π, groupCohomology.H1π_eq_zero_iff, mem_meridionalCocycles]
  constructor
  · rintro ⟨Y, hY⟩
    refine ⟨Y, ?_⟩
    have h := congrFun hY (Multiplicative.ofAdd (1 : ℤ))
    change adjointDifference (ρ (μ ^ (1 : ℤ))) Y = τ (μ ^ (1 : ℤ)) at h
    simpa only [zpow_one] using h
  · rintro ⟨Y, hY⟩
    let A := Rep.res (meridianPowers μ) (adjointRep ρ)
    let σ : groupCohomology.cocycles₁ A :=
      ⟨groupCohomology.d₀₁ A Y, groupCohomology.d₀₁_apply_mem_cocycles₁ (A := A) Y⟩
    have hσ : restrictMeridianCocycle ρ μ τ = σ := by
      apply cyclicCocycle_ext_generator A
      change τ (μ ^ (1 : ℤ)) = adjointDifference (ρ (μ ^ (1 : ℤ))) Y
      simpa only [zpow_one] using hY.symm
    refine ⟨Y, ?_⟩
    exact congrArg Subtype.val hσ.symm

/-- The original meridional image is exactly the kernel of the actual native
group-cohomology restriction.  Both inclusions are outputs of the cocycle argument. -/
theorem meridionalH1Image_eq_ker_nativeCyclicRestriction (ρ : G →* SU2) (μ : G) :
    meridionalH1Image ρ μ = LinearMap.ker (nativeCyclicRestriction ρ μ) := by
  ext x
  refine groupCohomology.H1_induction_on x ?_
  intro τ
  constructor
  · rintro ⟨σ, hσ⟩
    have hz := (nativeCyclicRestriction_H1π_eq_zero_iff ρ μ σ.val).mpr σ.property
    change nativeCyclicRestriction ρ μ (meridionalProjection ρ μ σ) = 0 at hz
    change nativeCyclicRestriction ρ μ (groupCohomology.H1π (adjointRep ρ) τ) = 0
    simpa only [hσ] using hz
  · intro hτ
    refine ⟨⟨τ, (nativeCyclicRestriction_H1π_eq_zero_iff ρ μ τ).mp hτ⟩, rfl⟩

/-- The proved birth dimension is the dimension of this actual restriction kernel. -/
theorem birth_nativeCyclicRestriction_ker_finrank_two (m : ℕ) (hm : 2 ≤ m) :
    Module.finrank ℝ (LinearMap.ker (nativeCyclicRestriction
      (birthAbelianRepresentation m (birthStarAngle m)) (CPresentation.meridian m))) = 2 := by
  rw [← meridionalH1Image_eq_ker_nativeCyclicRestriction]
  exact birth_meridionalH1Image_finrank_two m hm

theorem birth_nativeCyclicRestriction_ker_finiteDimensional (m : ℕ) (hm : 2 ≤ m) :
    FiniteDimensional ℝ (LinearMap.ker (nativeCyclicRestriction
      (birthAbelianRepresentation m (birthStarAngle m)) (CPresentation.meridian m))) := by
  rw [← meridionalH1Image_eq_ker_nativeCyclicRestriction]
  exact birth_meridionalH1Image_finiteDimensional m hm

end KnotHolonomy.Handoff20261011.BirthMeridionalRestriction
