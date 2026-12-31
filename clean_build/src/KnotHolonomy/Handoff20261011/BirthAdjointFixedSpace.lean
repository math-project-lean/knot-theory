import KnotHolonomy.Dots.Development.FlatCorrespondence.AbelianStabilizer
import KnotHolonomy.Dots.Development.FlatCorrespondence.IntegerPeriodCocycle

/-!
# The actual birth endpoint stabilizer and H0

The representation is the frozen full-SU2 birth endpoint on CPresentation.
Its generator value, noncentrality, and image commutation are produced from the
literal formula. The existing matrix centralizer proof then identifies its
actual real invariant submodule and actual group-cohomological H0. No dimension,
fixed-space equality, peripheral identification, or analytical kernel is input.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Family
open KnotHolonomy.Dots.Development.FlatCorrespondence
namespace KnotHolonomy.Handoff20261011.BirthAdjointFixedSpace

attribute [local instance] LieRing.ofAssociativeRing
local instance birthFixedSpaceSU2Module : Module ℝ su2 :=
  (inferInstance : NormedSpace ℝ su2).toModule

/-- The literal angle at the reducible birth endpoint. -/
def birthStarAngle (m : ℕ) : ℝ := Real.arcsin (1 / (2 * (m : ℝ)))

@[simp] theorem sin_birthStarAngle (m : ℕ) (hm : 2 ≤ m) :
    Real.sin (birthStarAngle m) = 1 / (2 * (m : ℝ)) := by
  obtain ⟨hpos, hle⟩ := birth_reciprocal_bounds m hm
  exact Real.sin_arcsin (by linarith) (by linarith)

/-- Noncentrality is proved from m≥2, rather than supplied as a certificate. -/
theorem sin_birthStarAngle_ne_zero (m : ℕ) (hm : 2 ≤ m) :
    Real.sin (birthStarAngle m) ≠ 0 := by
  rw [sin_birthStarAngle m hm]
  exact ne_of_gt (birth_reciprocal_bounds m hm).1

@[simp] theorem birthAbelian_meridian (m : ℕ) (θ : ℝ) :
    birthAbelianRepresentation m θ (CPresentation.meridian m) =
      SU2Characters.meridian θ := by
  exact birthAbelianRepresentation_generator m θ CPresentation.Generator.a

/-- Every actual image element commutes with the actual meridian: the proven
integer character formula expresses it as an integer power of that element. -/
theorem birthAbelian_image_commute_meridian (m : ℕ) (θ : ℝ)
    (g : CPresentation.Presented m) :
    Commute (birthAbelianRepresentation m θ g)
      (birthAbelianRepresentation m θ (CPresentation.meridian m)) := by
  rw [birthAbelian_meridian, birthAbelianRepresentation_eq_integerCharacter]
  change Commute ((SU2Characters.meridian θ) ^
    (presentationIntegerCharacter m g).toAdd) (SU2Characters.meridian θ)
  exact Commute.zpow_self _ _

/-- The actual birth invariant submodule in the unchanged real su2 carrier. -/
theorem birth_adjoint_invariants_eq (m : ℕ) (hm : 2 ≤ m) :
    (adjointRep (birthAbelianRepresentation m (birthStarAngle m))).ρ.invariants =
      Submodule.span ℝ {diagonalLie} := by
  exact adjoint_invariants_eq_diagonal_span
    (birthAbelianRepresentation m (birthStarAngle m)) (CPresentation.meridian m)
    (birthStarAngle m) (birthAbelian_meridian m _) (sin_birthStarAngle_ne_zero m hm)
    (birthAbelian_image_commute_meridian m _)

/-- Membership is the actual fixed-space equation, with a literal scalar axis. -/
theorem mem_birth_adjoint_invariants_iff (m : ℕ) (hm : 2 ≤ m) (Y : su2) :
    Y ∈ (adjointRep (birthAbelianRepresentation m (birthStarAngle m))).ρ.invariants ↔
      ∃ a : ℝ, Y = a • diagonalLie := by
  rw [birth_adjoint_invariants_eq m hm]
  constructor
  · intro hY
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hY
    exact ⟨a, ha.symm⟩
  · rintro ⟨a, rfl⟩
    exact Submodule.smul_mem _ a (Submodule.subset_span (Set.mem_singleton diagonalLie))

/-- A visible generator of the actual stabilizer line. -/
theorem diagonalLie_mem_birth_adjoint_invariants (m : ℕ) (hm : 2 ≤ m) :
    diagonalLie ∈
      (adjointRep (birthAbelianRepresentation m (birthStarAngle m))).ρ.invariants := by
  exact (mem_birth_adjoint_invariants_iff m hm diagonalLie).mpr ⟨1, by simp⟩

/-- The stabilizer dimension uses the actual real invariant submodule. -/
theorem birth_adjoint_invariants_finrank_one (m : ℕ) (hm : 2 ≤ m) :
    Module.finrank ℝ
      (adjointRep (birthAbelianRepresentation m (birthStarAngle m))).ρ.invariants = 1 := by
  rw [birth_adjoint_invariants_eq m hm]
  apply finrank_span_singleton
  intro h
  have hi := congrArg (fun Y : su2 => (Y : Matrix2) 0 0) h
  simpa [diagonalLie, H] using hi

/-- Mathlib H0Iso identifies the actual group H0 with that actual fixed space. -/
theorem birth_adjoint_H0_finrank_one (m : ℕ) (hm : 2 ≤ m) :
    Module.finrank ℝ
      (groupCohomology.H0 (adjointRep (birthAbelianRepresentation m (birthStarAngle m)))) = 1 := by
  rw [(groupCohomology.H0Iso
    (adjointRep (birthAbelianRepresentation m (birthStarAngle m)))).toLinearEquiv.finrank_eq]
  exact birth_adjoint_invariants_finrank_one m hm

/-- The signed family at its literal u=0 has the same exact invariant submodule. -/
theorem signed_birth_adjoint_invariants_eq (m : ℕ) (hm : 2 ≤ m) :
    (adjointRep (birthRepresentation m hm
      ⟨0, zero_mem_birthParameterInterval m hm⟩)).ρ.invariants =
      Submodule.span ℝ {diagonalLie} := by
  rw [birthRepresentation_zero]
  exact birth_adjoint_invariants_eq m hm

/-- No family identification is an input to this signed endpoint dimension. -/
theorem signed_birth_adjoint_invariants_finrank_one (m : ℕ) (hm : 2 ≤ m) :
    Module.finrank ℝ (adjointRep (birthRepresentation m hm
      ⟨0, zero_mem_birthParameterInterval m hm⟩)).ρ.invariants = 1 := by
  rw [birthRepresentation_zero]
  exact birth_adjoint_invariants_finrank_one m hm

/-- The literal signed-family endpoint has actual group H0 real dimension one. -/
theorem signed_birth_adjoint_H0_finrank_one (m : ℕ) (hm : 2 ≤ m) :
    Module.finrank ℝ (groupCohomology.H0 (adjointRep (birthRepresentation m hm
      ⟨0, zero_mem_birthParameterInterval m hm⟩))) = 1 := by
  rw [birthRepresentation_zero]
  exact birth_adjoint_H0_finrank_one m hm

end KnotHolonomy.Handoff20261011.BirthAdjointFixedSpace
