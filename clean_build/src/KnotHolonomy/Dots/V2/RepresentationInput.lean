import KnotHolonomy.Dots.V2.Interface
import KnotHolonomy.Family.DoubleTwistComplementRepresentations

/-!
# Actual representation inputs at the unchanged Dots holonomy parameter

The spectral frequency is sent to exactly theta = 2*pi*omega. The concrete
representation is of the actual positive sphere complement and is the already
constructed shared pullback, with no new group/peripheral certificate. Its
meridian phase is exp(2*pi*i*omega) on the same vector as the MODEL longitude
phase. Preferred-longitude phase remains explicitly conditional on its actual
boundary/core word. No flat connection, CS functional, Hessian, grading or Gamma
construction is supplied here.
-/
noncomputable section
set_option autoImplicit false
open Set
namespace KnotHolonomy.Dots.V2.RepresentationInput
open KnotHolonomy.Dots.Interface
open KnotHolonomy.Family
open DoubleTwistCutMeridians KnotExteriorPeripheralLoops DoubleTwistPresentationComparison

/-- The exact angle for the existing holonomy frequency, with no parameter change. -/
def angle (m : ℕ) (x : ParameterInterval m) : ℝ := 2 * Real.pi * (x : ℝ)

theorem angle_eq_parameterHolonomy (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m) :
    angle m x = 2 * Real.pi * ((parameterHolonomy m hm x : HolonomyParameter) : ℝ) := rfl

theorem angle_mem_closed (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m) :
    angle m x ∈ Icc (2 * Real.pi * birthFrequency (m : ℝ)) (3 / (5 * (m : ℝ))) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hm)
  constructor
  · exact mul_le_mul_of_nonneg_left x.property.1 (by positivity)
  · have h := mul_le_mul_of_nonneg_left x.property.2 (by positivity : 0 ≤ 2 * Real.pi)
    simpa only [angle, scaled_holonomy_endpoint (m : ℝ) hm0] using h

theorem angle_mem_open (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m)
    (hx : x ∈ spectralParameters m) :
    angle m x ∈ Ioo (2 * Real.pi * birthFrequency (m : ℝ)) (3 / (5 * (m : ℝ))) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hm)
  constructor
  · exact mul_lt_mul_of_pos_left hx.1 (by positivity)
  · have h := mul_lt_mul_of_pos_left hx.2.1 (by positivity : 0 < 2 * Real.pi)
    simpa only [angle, scaled_holonomy_endpoint (m : ℝ) hm0] using h

theorem angle_mem_strict_birth (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m)
    (hx : x ∈ spectralParameters m) :
    angle m x ∈ Ioc (2 * Real.pi * birthFrequency (m : ℝ)) (3 / (5 * (m : ℝ))) :=
  ⟨(angle_mem_open m hm x hx).1, (angle_mem_open m hm x hx).2.le⟩

theorem angle_pos_le_pi_half (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m) :
    0 < angle m x ∧ angle m x ≤ Real.pi / 2 := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hb := smallPhase_angle_bounds hm2 (angle_mem_closed m hm x)
  exact ⟨hb.1, hb.2.le⟩


private theorem diagonalMeridian_exp (theta : ℝ) :
    diagonalMeridian theta = Complex.exp ((theta : ℂ) * Complex.I) := by
  have h := congrArg (fun A : Family.SU2Characters.CMatrix => A 0 0)
    (Family.SU2Characters.meridianMatrix_exponential theta)
  change diagonalMeridian theta = Complex.exp ((theta : ℂ) * Complex.I) at h
  exact h

/-- The actual phase normalization is exp(2 pi i omega), at the unchanged omega. -/
theorem angle_meridian_eigenvalue (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m) :
    diagonalMeridian (angle m x) =
      Complex.exp (((2 * Real.pi * ((parameterHolonomy m hm x : HolonomyParameter) : ℝ) : ℝ) : ℂ) * Complex.I) :=
  diagonalMeridian_exp _


/-- The actual group is the complement of exactly the representative used by v2. -/
theorem representative_class (m : ℕ) :
    KnotHolonomy.Unknotting.KnotType.mk (positiveRepresentative m) =
      OrientedDoubleTwistEmbedding.actualKnot m := rfl

def meridianPhase (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m) : ℂ :=
  Complex.exp (((2 * Real.pi * ((parameterHolonomy m hm x : HolonomyParameter) : ℝ) : ℝ) : ℂ) * Complex.I)

def modelLongitudePhase (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m) : ℂ :=
  Complex.exp ((((concretePhaseModel m hm).beta (angle m x) : ℝ) : ℂ) * Complex.I)

/-- Consume the shared actual-complement representation, rather than a new model. -/
def representation (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m)
    (hx : x ∈ spectralParameters m) :
    ComplementGroup (positiveRepresentative m) →* Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  DoubleTwistComplementRepresentations.concreteRepresentation m hm (angle m x)
    (angle_mem_strict_birth m hm x hx)

def eigenvector (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m)
    (hx : x ∈ spectralParameters m) : Fin 2 → ℂ :=
  DoubleTwistComplementRepresentations.concreteEigenvector m hm (angle m x)
    (angle_mem_strict_birth m hm x hx)

theorem representation_meridian (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m)
    (hx : x ∈ spectralParameters m) :
    representation m hm x hx (complementMeridian (positiveRepresentative m)) =
      SU2Characters.meridian (angle m x) :=
  DoubleTwistComplementRepresentations.concreteRepresentation_meridian m hm (angle m x)
    (angle_mem_strict_birth m hm x hx)

/-- The full actual meridian matrix has the two specified frequency phases. -/
theorem representation_meridian_exponential (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m)
    (hx : x ∈ spectralParameters m) :
    (representation m hm x hx (complementMeridian (positiveRepresentative m)) : SU2Characters.CMatrix) =
      !![meridianPhase m hm x, 0;
        0, Complex.exp (((-(2 * Real.pi * ((parameterHolonomy m hm x : HolonomyParameter) : ℝ)) : ℝ) : ℂ) * Complex.I)] := by
  exact DoubleTwistComplementRepresentations.concreteRepresentation_meridian_exponential m hm (angle m x)
    (angle_mem_strict_birth m hm x hx)

theorem representation_noncommute (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m)
    (hx : x ∈ spectralParameters m) :
    representation m hm x hx (complementMeridian (positiveRepresentative m)) *
      representation m hm x hx (DoubleTwistComplementRepresentations.actualSecondGenerator m) ≠
    representation m hm x hx (DoubleTwistComplementRepresentations.actualSecondGenerator m) *
      representation m hm x hx (complementMeridian (positiveRepresentative m)) :=
  DoubleTwistComplementRepresentations.concreteRepresentation_noncommute m hm (angle m x)
    (angle_mem_strict_birth m hm x hx)

theorem representation_no_invariant_eigenline (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m)
    (hx : x ∈ spectralParameters m) (v : Fin 2 → ℂ) (hv : v ≠ 0)
    (hline : ∀ g : ComplementGroup (positiveRepresentative m), ∃ z : ℂ,
      (representation m hm x hx g : SU2Characters.CMatrix).mulVec v = z • v) : False :=
  DoubleTwistComplementRepresentations.concreteRepresentation_no_invariant_eigenline m hm (angle m x)
    (angle_mem_strict_birth m hm x hx) v hv hline

/-- Both phases act on the identical explicitly supplied nonzero vector. -/
theorem same_vector_model_eigenvalues (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m)
    (hx : x ∈ spectralParameters m) :
    eigenvector m hm x hx ≠ 0 ∧
      (representation m hm x hx (complementMeridian (positiveRepresentative m)) : SU2Characters.CMatrix).mulVec
        (eigenvector m hm x hx) = meridianPhase m hm x • eigenvector m hm x hx ∧
      (representation m hm x hx (DoubleTwistComplementRepresentations.pulledModelLongitude m) : SU2Characters.CMatrix).mulVec
        (eigenvector m hm x hx) = modelLongitudePhase m hm x • eigenvector m hm x hx := by
  have hj := DoubleTwistComplementRepresentations.concreteRepresentation_same_vector_eigenvalues m hm (angle m x)
    (angle_mem_strict_birth m hm x hx)
  refine ⟨hj.1, ?_, hj.2.2⟩
  simpa only [representation, eigenvector, meridianPhase, DoubleTwistComplementRepresentations.actualMeridian, angle_meridian_eigenvalue m hm x] using hj.2.1

/-- A receiver for the remaining geometric word, not a proof of its premises. -/
theorem same_vector_preferred_eigenvalues_of_cut_boundary_core
    (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m) (hx : x ∈ spectralParameters m)
    (p : TorusGroup) (hcore : (torusDeckEquiv p).toAdd.2 = 1)
    (hword : DoubleTwistComplementPushout.positiveComplementPi1EquivCutPresented m
      (boundaryComplementHom (positiveRepresentative m) p) = ((cutP m)^m)⁻¹ * ((cutS m)^m)⁻¹) :
    eigenvector m hm x hx ≠ 0 ∧
      (representation m hm x hx (complementMeridian (positiveRepresentative m)) : SU2Characters.CMatrix).mulVec
        (eigenvector m hm x hx) = meridianPhase m hm x • eigenvector m hm x hx ∧
      (representation m hm x hx (DoubleTwistCanonicalPeripheral.preferredLongitude m) : SU2Characters.CMatrix).mulVec
        (eigenvector m hm x hx) = modelLongitudePhase m hm x • eigenvector m hm x hx := by
  rw [DoubleTwistComplementRepresentations.preferredLongitude_eq_pulledModel_of_cut_boundary_core m p hcore hword]
  exact same_vector_model_eigenvalues m hm x hx


/-- The actual rational spectral domain is inhabited for every target m. -/
theorem exists_spectral_parameter (m : ℕ) (hm : 2 ≤ m) :
    ∃ x : ParameterInterval m, x ∈ spectralParameters m := by
  have hab : birthFrequency (m : ℝ) < 3 / (10 * Real.pi * (m : ℝ)) :=
    birthFrequency_lt_endpoint (by exact_mod_cast hm)
  obtain ⟨q, hq0, hq1⟩ := exists_rat_btwn hab
  refine ⟨⟨(q : ℝ), hq0.le, hq1.le⟩, ?_⟩
  exact ⟨hq0, hq1, q, rfl⟩

/-- Genuine representations of the actual complement provide concrete
noncommuting image witnesses, not only a conditional spectral example. -/
theorem exists_actual_noncommuting_representation (m : ℕ) (hm : 2 ≤ m) :
    ∃ rho : ComplementGroup (positiveRepresentative m) →* Matrix.specialUnitaryGroup (Fin 2) ℂ,
      rho (complementMeridian (positiveRepresentative m)) *
        rho (DoubleTwistComplementRepresentations.actualSecondGenerator m) ≠
      rho (DoubleTwistComplementRepresentations.actualSecondGenerator m) *
        rho (complementMeridian (positiveRepresentative m)) := by
  obtain ⟨x, hx⟩ := exists_spectral_parameter m hm
  exact ⟨representation m hm x hx, representation_noncommute m hm x hx⟩

/-- An unconditional actual-group obstruction; no slice-genus claim follows here. -/
theorem actual_meridian_secondGenerator_not_commute (m : ℕ) (hm : 2 ≤ m) :
    complementMeridian (positiveRepresentative m) *
        DoubleTwistComplementRepresentations.actualSecondGenerator m ≠
      DoubleTwistComplementRepresentations.actualSecondGenerator m *
        complementMeridian (positiveRepresentative m) := by
  obtain ⟨rho, hrho⟩ := exists_actual_noncommuting_representation m hm
  intro he
  apply hrho
  rw [← map_mul, he, map_mul]

end KnotHolonomy.Dots.V2.RepresentationInput
