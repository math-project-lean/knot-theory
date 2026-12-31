import KnotHolonomy.Dots.Development.FlatCorrespondence.BirthRepresentationFamily
import KnotHolonomy.Dots.Development.RepresentationDeformation.CanonicalSU2Slice

/-! The literal model integer character, its full-SU2 diagonal representation,
and its genuine native H-valued period cocycle for the trivial action. This
prepares the zero-connection de Rham construction; no period/holonomy sign or
actual geometric group identification is assumed here. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Family
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] LieRing.ofAssociativeRing
local instance integerPeriodSU2Module : Module ℝ su2 :=
  (inferInstance : NormedSpace ℝ su2).toModule

/-- Sending both literal generators to the positive integer generator kills
the actual frozen relator. -/
theorem presentationIntegerCharacter_relations (m : ℕ) :
    ∀ w ∈ CPresentation.relations m,
      FreeGroup.lift (fun _ : CPresentation.Generator => Multiplicative.ofAdd (1 : ℤ)) w = 1 := by
  intro w hw
  obtain rfl := Set.mem_singleton_iff.mp hw
  simp [CPresentation.relator, CPresentation.word]

def presentationIntegerCharacter (m : ℕ) : CPresentation.Presented m →* Multiplicative ℤ :=
  PresentedGroup.toGroup (presentationIntegerCharacter_relations m)

@[simp] theorem presentationIntegerCharacter_generator (m : ℕ) (gen : CPresentation.Generator) :
    presentationIntegerCharacter m (PresentedGroup.of gen) = Multiplicative.ofAdd (1 : ℤ) :=
  PresentedGroup.toGroup.of _ (x := gen)

@[simp] theorem presentationIntegerCharacter_meridian (m : ℕ) :
    (presentationIntegerCharacter m (CPresentation.meridian m)).toAdd = 1 := by
  simp [CPresentation.meridian]

/-- Integer powers of the actual diagonal SU2 meridian, retaining central values. -/
def integerMeridianPower (θ : ℝ) : Multiplicative ℤ →* SU2 where
  toFun n := SU2Characters.meridian θ ^ n.toAdd
  map_one' := by
    change SU2Characters.meridian θ ^ (0 : ℤ) = 1
    exact zpow_zero _
  map_mul' a b := by
    change SU2Characters.meridian θ ^ (a.toAdd + b.toAdd) = _
    exact zpow_add _ _ _

@[simp] theorem integerMeridianPower_apply (θ : ℝ) (n : ℤ) :
    integerMeridianPower θ (Multiplicative.ofAdd n) = SU2Characters.meridian θ ^ n := rfl

/-- The actual abelian endpoint representation is the full character formula,
proved on the genuine presented quotient. -/
theorem birthAbelianRepresentation_eq_integerCharacter (m : ℕ) (θ : ℝ) :
    birthAbelianRepresentation m θ = (integerMeridianPower θ).comp (presentationIntegerCharacter m) := by
  apply PresentedGroup.ext
  intro gen
  simp only [birthAbelianRepresentation_generator, MonoidHom.comp_apply,
    presentationIntegerCharacter_generator, integerMeridianPower_apply, zpow_one]

variable {G : Type} [Group G]

/-- The additive real-valued function of an actual integer character. -/
def integerCharacterReal (φ : G →* Multiplicative ℤ) (g : G) : ℝ := ((φ g).toAdd : ℤ)

theorem integerCharacterReal_mul (φ : G →* Multiplicative ℤ) (g h : G) :
    integerCharacterReal φ (g * h) = integerCharacterReal φ g + integerCharacterReal φ h := by
  simp [integerCharacterReal, map_mul]

/-- An actual native cocycle for the trivial full-SU2 representation. Scale is
left explicit until the exponential-holonomy convention is proved. -/
def integerDiagonalPeriodCocycle (φ : G →* Multiplicative ℤ) (scale : ℝ) :
    groupCohomology.cocycles₁ (adjointRep (1 : G →* SU2)) := by
  refine ⟨fun g => (scale * integerCharacterReal φ g) • diagonalLie, ?_⟩
  apply (groupCohomology.mem_cocycles₁_iff _).mpr
  intro g h
  change (scale * integerCharacterReal φ (g * h)) • diagonalLie =
    adjointLinear 1 ((scale * integerCharacterReal φ h) • diagonalLie) +
      (scale * integerCharacterReal φ g) • diagonalLie
  rw [integerCharacterReal_mul, mul_add, add_smul, adjointLinear_one]
  exact add_comm _ _

@[simp] theorem integerDiagonalPeriodCocycle_apply (φ : G →* Multiplicative ℤ) (scale : ℝ) (g : G) :
    integerDiagonalPeriodCocycle φ scale g = (scale * integerCharacterReal φ g) • diagonalLie := rfl

/-- Trivial-action coboundaries vanish as actual functions, not merely as H1 classes. -/
theorem trivialAdjoint_d01_eq_zero (X : su2) :
    groupCohomology.d₀₁ (adjointRep (1 : G →* SU2)) X = 0 := by
  funext g
  change adjointLinear 1 X - X = 0
  rw [adjointLinear_one]
  exact sub_self _

/-- Equality of native H1 classes determines the actual cocycle for the trivial
action. This is the exact step used to obtain prescribed periods. -/
theorem trivialAdjoint_H1π_injective :
    Function.Injective (groupCohomology.H1π (adjointRep (1 : G →* SU2))) := by
  intro τ σ h
  obtain ⟨X, hX⟩ := (groupCohomology.H1π_eq_iff τ σ).mp h
  apply Subtype.ext
  exact sub_eq_zero.mp (hX.symm.trans (trivialAdjoint_d01_eq_zero X))

/-- Native cocycle transport for a representation proved literally trivial. -/
def cocyclesOfTrivialRepresentation (ρ : G →* SU2) (hρ : ρ = 1) :
    groupCohomology.cocycles₁ (adjointRep ρ) ≃ₗ[ℝ]
      groupCohomology.cocycles₁ (adjointRep (1 : G →* SU2)) := by
  subst ρ
  exact LinearEquiv.refl ℝ _

@[simp] theorem cocyclesOfTrivialRepresentation_apply (ρ : G →* SU2) (hρ : ρ = 1)
    (c : groupCohomology.cocycles₁ (adjointRep ρ)) (g : G) :
    cocyclesOfTrivialRepresentation ρ hρ c g = c g := by
  subst ρ
  rfl

theorem H1Projection_injective_of_rep_eq_one (ρ : G →* SU2) (hρ : ρ = 1) :
    Function.Injective (groupCohomology.H1π (adjointRep ρ)) := by
  subst ρ
  exact trivialAdjoint_H1π_injective

end KnotHolonomy.Dots.Development.FlatCorrespondence
