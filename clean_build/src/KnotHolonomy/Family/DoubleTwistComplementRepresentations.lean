import KnotHolonomy.Family.DoubleTwistCanonicalPeripheral
import KnotHolonomy.Family.SU2Representation
import Mathlib.Algebra.Group.Equiv.Basic

/-! Genuine representations of the actual positive S3 knot complement group.
The frozen actual presentation equivalence removes the former exterior-group
input gap in the algebraic SU2 construction. This is transport of genuine group
homomorphisms, not a classification or smooth parameter-space theorem.
The pulled-back model longitude is distinguished from the actual preferred
boundary longitude. Their phase is transferred only under the explicit actual
cut-boundary/core-degree criterion. Flat connections, CS and Hessians are separate. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
noncomputable section
namespace KnotHolonomy.Family.DoubleTwistComplementRepresentations
open DoubleTwistCutMeridians DoubleTwistPresentationComparison
open KnotExteriorPeripheralLoops

abbrev ActualGroup (m : ℕ) := ComplementGroup (positiveRepresentative m)
abbrev SU2 := Matrix.specialUnitaryGroup (Fin 2) ℂ
abbrev CMatrix := Matrix (Fin 2) (Fin 2) ℂ

/-- Reuse Mathlib's homomorphism transport at the proved actual Phi, with both inverses. -/
def representationEquiv (m : ℕ) : (CPresentation.Presented m →* SU2) ≃ (ActualGroup m →* SU2) :=
  (positiveComplementPi1EquivCPresentation m).symm.monoidHomCongrLeftEquiv

def pullback (m : ℕ) (rho : CPresentation.Presented m →* SU2) : ActualGroup m →* SU2 :=
  representationEquiv m rho

def toModel (m : ℕ) (rho : ActualGroup m →* SU2) : CPresentation.Presented m →* SU2 :=
  (representationEquiv m).symm rho

@[simp] theorem pullback_apply (m : ℕ) (rho : CPresentation.Presented m →* SU2) (g : ActualGroup m) :
    pullback m rho g = rho (positiveComplementPi1EquivCPresentation m g) := rfl
@[simp] theorem toModel_apply (m : ℕ) (rho : ActualGroup m →* SU2) (g : CPresentation.Presented m) :
    toModel m rho g = rho ((positiveComplementPi1EquivCPresentation m).symm g) := rfl
@[simp] theorem toModel_pullback (m : ℕ) (rho : CPresentation.Presented m →* SU2) :
    toModel m (pullback m rho) = rho := (representationEquiv m).symm_apply_apply rho
@[simp] theorem pullback_toModel (m : ℕ) (rho : ActualGroup m →* SU2) :
    pullback m (toModel m rho) = rho := (representationEquiv m).apply_symm_apply rho

/-- The existing canonical positive meridian, not a formal generator alias. -/
def actualMeridian (m : ℕ) : ActualGroup m := complementMeridian (positiveRepresentative m)
/-- The genuine based-group preimage of the second presentation generator. -/
def actualSecondGenerator (m : ℕ) : ActualGroup m :=
  (positiveComplementPi1EquivCPresentation m).symm (CPresentation.secondGenerator m)
/-- A genuine actual-group element; no preferred-boundary interpretation is asserted. -/
def pulledModelLongitude (m : ℕ) : ActualGroup m :=
  (positiveComplementPi1EquivCPresentation m).symm (CPresentation.longitude m)

@[simp] theorem actualMeridian_image (m : ℕ) :
    positiveComplementPi1EquivCPresentation m (actualMeridian m) = CPresentation.meridian m :=
  positiveComplementPi1EquivCPresentation_meridian m
@[simp] theorem actualSecondGenerator_image (m : ℕ) :
    positiveComplementPi1EquivCPresentation m (actualSecondGenerator m) = CPresentation.secondGenerator m :=
  (positiveComplementPi1EquivCPresentation m).apply_symm_apply _
@[simp] theorem pulledModelLongitude_image (m : ℕ) :
    positiveComplementPi1EquivCPresentation m (pulledModelLongitude m) = CPresentation.longitude m :=
  (positiveComplementPi1EquivCPresentation m).apply_symm_apply _

theorem actualMeridian_preimage (m : ℕ) :
    (positiveComplementPi1EquivCPresentation m).symm (CPresentation.meridian m) = actualMeridian m := by
  rw [← actualMeridian_image m]
  exact (positiveComplementPi1EquivCPresentation m).symm_apply_apply _

/-- Explicit actual cut-quotient value; it is not a free-group presentation assumption. -/
theorem actualSecondGenerator_cut_image (m : ℕ) :
    DoubleTwistComplementPushout.positiveComplementPi1EquivCutPresented m (actualSecondGenerator m) =
      ((cutP m)^m)⁻¹ * cutA m * (cutP m)^m := by
  change DoubleTwistComplementPushout.positiveComplementPi1EquivCutPresented m
    ((DoubleTwistComplementPushout.positiveComplementPi1EquivCutPresented m).symm
      ((cutPresentedEquivCPresentation m).symm (CPresentation.secondGenerator m))) = _
  rw [MulEquiv.apply_symm_apply, cutPresentedEquivCPresentation_symm_secondGenerator]

theorem pulledModelLongitude_cut_image (m : ℕ) :
    DoubleTwistComplementPushout.positiveComplementPi1EquivCutPresented m (pulledModelLongitude m) =
      ((cutP m)^m)⁻¹ * ((cutS m)^m)⁻¹ := by
  change DoubleTwistComplementPushout.positiveComplementPi1EquivCutPresented m
    ((DoubleTwistComplementPushout.positiveComplementPi1EquivCutPresented m).symm
      ((cutPresentedEquivCPresentation m).symm (CPresentation.longitude m))) = _
  rw [MulEquiv.apply_symm_apply, modelLongitude_preimage_word]

@[simp] theorem toModel_meridian (m : ℕ) (rho : ActualGroup m →* SU2) :
    toModel m rho (CPresentation.meridian m) = rho (actualMeridian m) := by
  rw [toModel_apply, actualMeridian_preimage]
@[simp] theorem toModel_secondGenerator (m : ℕ) (rho : ActualGroup m →* SU2) :
    toModel m rho (CPresentation.secondGenerator m) = rho (actualSecondGenerator m) := rfl

/-- These two actual based classes determine a homomorphism; no classification is needed. -/
theorem actual_representation_ext (m : ℕ) (rho sigma : ActualGroup m →* SU2)
    (hmu : rho (actualMeridian m) = sigma (actualMeridian m))
    (hsecond : rho (actualSecondGenerator m) = sigma (actualSecondGenerator m)) : rho = sigma := by
  apply (representationEquiv m).symm.injective
  apply PresentedGroup.ext
  intro g
  cases g
  · change toModel m rho (CPresentation.meridian m) = toModel m sigma (CPresentation.meridian m)
    simpa only [toModel_meridian] using hmu
  · change toModel m rho (CPresentation.secondGenerator m) = toModel m sigma (CPresentation.secondGenerator m)
    simpa only [toModel_secondGenerator] using hsecond

section Physical
variable (m : ℕ) (hm : 2 ≤ m) (theta y : ℝ)
variable (hzero : 0 < theta) (hhalf : theta ≤ Real.pi / 2)
variable (hq : |SU2Characters.coordinate theta y| < 1)
variable (hF : rileyF (m : ℤ) (4 * Real.cos theta ^ 2) y = 0)

/-- Actual-group SU2 homomorphism at a physical Riley root. -/
def representation : ActualGroup m →* SU2 :=
  pullback m (SU2Representation.representation m hm theta y hzero hhalf hq hF)

@[simp] theorem representation_apply (g : ActualGroup m) :
    representation m hm theta y hzero hhalf hq hF g =
      SU2Representation.representation m hm theta y hzero hhalf hq hF
        (positiveComplementPi1EquivCPresentation m g) := rfl

@[simp] theorem representation_meridian :
    representation m hm theta y hzero hhalf hq hF (actualMeridian m) = SU2Characters.meridian theta := by
  rw [representation_apply, actualMeridian_image]
  exact SU2Representation.representation_meridian m hm theta y hzero hhalf hq hF

theorem representation_meridian_matrix :
    (representation m hm theta y hzero hhalf hq hF (actualMeridian m) : CMatrix) =
      SU2Characters.meridianMatrix theta := by
  rw [representation_meridian]
  rfl

theorem representation_meridian_eigenvalue :
    SU2Representation.eigenvector theta y hzero hhalf hq ≠ 0 ∧
      (representation m hm theta y hzero hhalf hq hF (actualMeridian m) : CMatrix).mulVec
        (SU2Representation.eigenvector theta y hzero hhalf hq) =
          diagonalMeridian theta • SU2Representation.eigenvector theta y hzero hhalf hq := by
  refine ⟨SU2Representation.eigenvector_ne_zero theta y hzero hhalf hq, ?_⟩
  rw [representation_meridian]
  exact SU2Representation.meridian_eigenvector theta y hzero hhalf hq

end Physical

/-- Explicit strict physical-strip input version, with no extra geometric assumption. -/
def physicalRepresentation (m : ℕ) (hm : 2 ≤ m) (theta y : ℝ)
    (hzero : 0 < theta) (hhalf : theta ≤ Real.pi / 2)
    (hlower : 4 * Real.cos theta ^ 2 - 2 < y) (hupper : y < 2)
    (hF : rileyF (m : ℤ) (4 * Real.cos theta ^ 2) y = 0) : ActualGroup m →* SU2 :=
  pullback m (SU2Representation.physicalRepresentation m hm theta y hzero hhalf hlower hupper hF)

section Concrete
variable (m : ℕ) (hm : 2 ≤ m) (theta : ℝ)
variable (ht : theta ∈ Set.Ioc (2 * Real.pi * birthFrequency (m : ℝ)) (3 / (5 * (m : ℝ))))

/-- Genuine actual positive S3 complement representation on the strict birth chamber. -/
def concreteRepresentation : ActualGroup m →* SU2 :=
  pullback m (SU2Representation.concreteRepresentation m hm theta ht)

/-- Exactly the frozen concrete vector; no independent basis or eigenline choice. -/
def concreteEigenvector : Fin 2 → ℂ := SU2Representation.concreteEigenvector m hm theta ht

@[simp] theorem concreteRepresentation_apply (g : ActualGroup m) :
    concreteRepresentation m hm theta ht g = SU2Representation.concreteRepresentation m hm theta ht
      (positiveComplementPi1EquivCPresentation m g) := rfl

theorem toModel_concreteRepresentation :
    toModel m (concreteRepresentation m hm theta ht) = SU2Representation.concreteRepresentation m hm theta ht :=
  toModel_pullback m _

@[simp] theorem concreteRepresentation_meridian :
    concreteRepresentation m hm theta ht (actualMeridian m) = SU2Characters.meridian theta := by
  rw [concreteRepresentation_apply, actualMeridian_image]
  exact SU2Representation.representation_meridian m hm theta (SU2Representation.concreteY m hm theta) _ _ _ _

theorem concreteRepresentation_meridian_matrix :
    (concreteRepresentation m hm theta ht (actualMeridian m) : CMatrix) = SU2Characters.meridianMatrix theta := by
  rw [concreteRepresentation_meridian]
  rfl

theorem concreteRepresentation_meridian_exponential :
    (concreteRepresentation m hm theta ht (actualMeridian m) : CMatrix) =
      !![Complex.exp ((theta : ℂ) * Complex.I), 0; 0, Complex.exp ((-theta : ℝ) * Complex.I)] := by
  rw [concreteRepresentation_meridian_matrix]
  exact SU2Characters.meridianMatrix_exponential theta

theorem concreteRepresentation_secondGenerator :
    concreteRepresentation m hm theta ht (actualSecondGenerator m) =
      SU2Representation.concreteRepresentation m hm theta ht (CPresentation.secondGenerator m) := by
  rw [concreteRepresentation_apply, actualSecondGenerator_image]

theorem concreteRepresentation_noncommute :
    concreteRepresentation m hm theta ht (actualMeridian m) *
      concreteRepresentation m hm theta ht (actualSecondGenerator m) ≠
    concreteRepresentation m hm theta ht (actualSecondGenerator m) *
      concreteRepresentation m hm theta ht (actualMeridian m) := by
  simpa only [concreteRepresentation_apply, actualMeridian_image, actualSecondGenerator_image] using
    SU2Representation.concreteRepresentation_noncommute m hm theta ht

theorem concreteRepresentation_no_common_eigenvector (v : Fin 2 → ℂ) (hv : v ≠ 0) (z w : ℂ)
    (hA : (concreteRepresentation m hm theta ht (actualMeridian m) : CMatrix).mulVec v = z • v)
    (hB : (concreteRepresentation m hm theta ht (actualSecondGenerator m) : CMatrix).mulVec v = w • v) : False := by
  exact SU2Representation.concreteRepresentation_no_common_eigenvector m hm theta ht v hv z w
    (by simpa only [concreteRepresentation_apply, actualMeridian_image] using hA)
    (by simpa only [concreteRepresentation_apply, actualSecondGenerator_image] using hB)

/-- No nonzero vector spans a complex line invariant under every actual group image. -/
theorem concreteRepresentation_no_invariant_eigenline (v : Fin 2 → ℂ) (hv : v ≠ 0)
    (hline : ∀ g : ActualGroup m, ∃ z : ℂ,
      (concreteRepresentation m hm theta ht g : CMatrix).mulVec v = z • v) : False := by
  obtain ⟨z, hz⟩ := hline (actualMeridian m)
  obtain ⟨w, hw⟩ := hline (actualSecondGenerator m)
  exact concreteRepresentation_no_common_eigenvector m hm theta ht v hv z w hz hw

theorem concreteRepresentation_meridian_eigenvalue :
    (concreteRepresentation m hm theta ht (actualMeridian m) : CMatrix).mulVec
      (concreteEigenvector m hm theta ht) =
        diagonalMeridian theta • concreteEigenvector m hm theta ht := by
  simpa only [concreteRepresentation_apply, actualMeridian_image, concreteEigenvector] using
    SU2Representation.concreteRepresentation_meridian_eigenvalue m hm theta ht

/-- Only the pulled-back model word has an unconditional phase statement here. -/
theorem concreteRepresentation_modelLongitude_eigenvalue :
    concreteEigenvector m hm theta ht ≠ 0 ∧
      (concreteRepresentation m hm theta ht (pulledModelLongitude m) : CMatrix).mulVec
        (concreteEigenvector m hm theta ht) =
      Complex.exp ((((concretePhaseModel m hm).beta theta : ℝ) : ℂ) * Complex.I) •
        concreteEigenvector m hm theta ht := by
  simpa only [concreteRepresentation_apply, pulledModelLongitude_image, concreteEigenvector] using
    SU2Representation.concreteRepresentation_longitude_eigenvalue m hm theta ht

/-- Shared MAIN-to-Dots ABI: the same proved nonzero vector, exact actual positive mu, model-word phase. -/
theorem concreteRepresentation_same_vector_eigenvalues :
    concreteEigenvector m hm theta ht ≠ 0 ∧
      (concreteRepresentation m hm theta ht (actualMeridian m) : CMatrix).mulVec
        (concreteEigenvector m hm theta ht) = diagonalMeridian theta • concreteEigenvector m hm theta ht ∧
      (concreteRepresentation m hm theta ht (pulledModelLongitude m) : CMatrix).mulVec
        (concreteEigenvector m hm theta ht) =
      Complex.exp ((((concretePhaseModel m hm).beta theta : ℝ) : ℂ) * Complex.I) •
        concreteEigenvector m hm theta ht :=
  ⟨(concreteRepresentation_modelLongitude_eigenvalue m hm theta ht).1,
    concreteRepresentation_meridian_eigenvalue m hm theta ht,
    (concreteRepresentation_modelLongitude_eigenvalue m hm theta ht).2⟩

theorem concreteRepresentation_joint_eigenvalues : ∃ v : Fin 2 → ℂ, v ≠ 0 ∧
    (concreteRepresentation m hm theta ht (actualMeridian m) : CMatrix).mulVec v = diagonalMeridian theta • v ∧
    (concreteRepresentation m hm theta ht (pulledModelLongitude m) : CMatrix).mulVec v =
      Complex.exp ((((concretePhaseModel m hm).beta theta : ℝ) : ℂ) * Complex.I) • v :=
  ⟨concreteEigenvector m hm theta ht, concreteRepresentation_same_vector_eigenvalues m hm theta ht⟩

end Concrete

/-- Conditional actual preferred boundary identification; both geometric premises remain explicit. -/
theorem preferredLongitude_eq_pulledModel_of_cut_boundary_core (m : ℕ) (p : TorusGroup)
    (hcore : (torusDeckEquiv p).toAdd.2 = 1)
    (hword : DoubleTwistComplementPushout.positiveComplementPi1EquivCutPresented m
      (boundaryComplementHom (positiveRepresentative m) p) = ((cutP m)^m)⁻¹ * ((cutS m)^m)⁻¹) :
    DoubleTwistCanonicalPeripheral.preferredLongitude m = pulledModelLongitude m := by
  apply (positiveComplementPi1EquivCPresentation m).injective
  rw [DoubleTwistCanonicalPeripheral.presentation_preferredLongitude_of_cut_boundary_core m p hcore hword,
    pulledModelLongitude_image]

/-- Conditional preferred phase on the same vector; no framed/preferred/model equality is postulated. -/
theorem concreteRepresentation_preferred_eigenvalues_of_cut_boundary_core
    (m : ℕ) (hm : 2 ≤ m) (theta : ℝ)
    (ht : theta ∈ Set.Ioc (2 * Real.pi * birthFrequency (m : ℝ)) (3 / (5 * (m : ℝ))))
    (p : TorusGroup) (hcore : (torusDeckEquiv p).toAdd.2 = 1)
    (hword : DoubleTwistComplementPushout.positiveComplementPi1EquivCutPresented m
      (boundaryComplementHom (positiveRepresentative m) p) = ((cutP m)^m)⁻¹ * ((cutS m)^m)⁻¹) :
    concreteEigenvector m hm theta ht ≠ 0 ∧
      (concreteRepresentation m hm theta ht (actualMeridian m) : CMatrix).mulVec
        (concreteEigenvector m hm theta ht) = diagonalMeridian theta • concreteEigenvector m hm theta ht ∧
      (concreteRepresentation m hm theta ht (DoubleTwistCanonicalPeripheral.preferredLongitude m) : CMatrix).mulVec
        (concreteEigenvector m hm theta ht) =
      Complex.exp ((((concretePhaseModel m hm).beta theta : ℝ) : ℂ) * Complex.I) •
        concreteEigenvector m hm theta ht := by
  rw [preferredLongitude_eq_pulledModel_of_cut_boundary_core m p hcore hword]
  exact concreteRepresentation_same_vector_eigenvalues m hm theta ht

end KnotHolonomy.Family.DoubleTwistComplementRepresentations