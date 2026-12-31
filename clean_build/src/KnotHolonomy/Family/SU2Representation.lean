import KnotHolonomy.Family.Presentation
import KnotHolonomy.Family.SU2Characters
import Mathlib.Algebra.Group.End

/-!
# Actual SU(2) representations of the algebraic C-family presentation

The physical-strip SU(2) generators are conjugate to the frozen Riley pair.
Injectivity of the inclusion in GL(2,C) transports the proved Riley relator to
SU(2), and Mathlib's quotient universal property gives an actual homomorphism.

This is an algebraic presented-group representation. An exterior-group
identification, topological peripheral identification, and classification of
all SU(2) representations are not asserted by this construction.
-/

set_option autoImplicit false
noncomputable section
namespace KnotHolonomy.Family.SU2Representation

abbrev CMatrix := SU2Characters.CMatrix
abbrev SU2 := SU2Characters.SU2
abbrev CGL := Matrix.GeneralLinearGroup (Fin 2) ℂ

/-- Inclusion of the actual SU(2) subgroup in the matrix unit group. -/
def inclusion : SU2 →* CGL :=
  (Matrix.specialUnitaryGroup (Fin 2) ℂ).subtype.toHomUnits

@[simp] theorem inclusion_coe (U : SU2) : (inclusion U : CMatrix) = (U : CMatrix) := rfl

theorem inclusion_injective : Function.Injective inclusion := by
  intro U V h
  apply Subtype.ext
  exact congrArg (fun g : CGL => (g : CMatrix)) h

/-- Conjugation of the inclusion by a genuine GL basis change. -/
def normalizedEmbedding (P : CGL) : SU2 →* CGL :=
  (MulAut.conj P).symm.toMonoidHom.comp inclusion

@[simp] theorem normalizedEmbedding_coe (P : CGL) (U : SU2) :
    (normalizedEmbedding P U : CMatrix) =
      (↑(P⁻¹) : CMatrix) * (U : CMatrix) * (P : CMatrix) := rfl

theorem normalizedEmbedding_injective (P : CGL) :
    Function.Injective (normalizedEmbedding P) :=
  (MulAut.conj P).symm.injective.comp inclusion_injective

def generators (theta y : ℝ) (hq : |SU2Characters.coordinate theta y| < 1) :
    CPresentation.Generator → SU2
  | .a => SU2Characters.meridian theta
  | .b => SU2Characters.partner theta y hq

/-- Both generator conjugacies use the same basis, with the exact frozen word signs. -/
theorem normalized_generators (theta y : ℝ)
    (hzero : 0 < theta) (hhalf : theta ≤ Real.pi / 2)
    (hq : |SU2Characters.coordinate theta y| < 1) (g : CPresentation.Generator) :
    normalizedEmbedding (SU2Characters.normalizingGL theta y hzero hhalf hq)
      (generators theta y hq g) =
    CPresentation.matrixGenerators (diagonalMeridian theta) (diagonalMeridian theta)⁻¹
      (y : ℂ) (mul_inv_cancel₀ (diagonalMeridian_ne_zero theta)) g := by
  cases g
  · apply Units.ext
    simpa only [generators, normalizedEmbedding_coe, Matrix.coe_units_inv,
      CPresentation.matrixGenerators, CPresentation.matrixAUnit_val] using
      SU2Characters.normalizingGL_meridian_conjugacy theta y hzero hhalf hq
  · apply Units.ext
    simpa only [generators, normalizedEmbedding_coe, Matrix.coe_units_inv,
      CPresentation.matrixGenerators, CPresentation.matrixBUnit_val] using
      SU2Characters.normalizingGL_partner_conjugacy theta y hzero hhalf hq

theorem normalized_free_lift (theta y : ℝ)
    (hzero : 0 < theta) (hhalf : theta ≤ Real.pi / 2)
    (hq : |SU2Characters.coordinate theta y| < 1) :
    (normalizedEmbedding (SU2Characters.normalizingGL theta y hzero hhalf hq)).comp
      (FreeGroup.lift (generators theta y hq)) =
    FreeGroup.lift (CPresentation.matrixGenerators (diagonalMeridian theta)
      (diagonalMeridian theta)⁻¹ (y : ℂ)
      (mul_inv_cancel₀ (diagonalMeridian_ne_zero theta))) := by
  apply FreeGroup.ext_hom
  intro g
  simpa only [MonoidHom.comp_apply, FreeGroup.lift_apply_of] using
    normalized_generators theta y hzero hhalf hq g

/-- The scalar root implies the already proved full matrix relation. -/
theorem matrix_relation (m : ℕ) (hm : 2 ≤ m) (theta y : ℝ)
    (hF : rileyF (m : ℤ) (4 * Real.cos theta ^ 2) y = 0) :
    rileyMatrixA (diagonalMeridian theta) (diagonalMeridian theta)⁻¹ *
      (rileyMatrixWord m (diagonalMeridian theta) (diagonalMeridian theta)⁻¹ (y : ℂ))^m =
    (rileyMatrixWord m (diagonalMeridian theta) (diagonalMeridian theta)⁻¹ (y : ℂ))^m *
      rileyMatrixB (diagonalMeridian theta) (diagonalMeridian theta)⁻¹ (y : ℂ) := by
  exact (riley_complex_matrix_relation_iff m hm _ _ _ _
    (mul_inv_cancel₀ (diagonalMeridian_ne_zero theta))
    (diagonalMeridian_trace_parameter theta)).mpr hF

/-- Relator vanishing in SU(2) is derived by injective GL conjugacy. -/
theorem su2_relations (m : ℕ) (hm : 2 ≤ m) (theta y : ℝ)
    (hzero : 0 < theta) (hhalf : theta ≤ Real.pi / 2)
    (hq : |SU2Characters.coordinate theta y| < 1)
    (hF : rileyF (m : ℤ) (4 * Real.cos theta ^ 2) y = 0) :
    ∀ r ∈ CPresentation.relations m, FreeGroup.lift (generators theta y hq) r = 1 := by
  intro r hr
  apply normalizedEmbedding_injective (SU2Characters.normalizingGL theta y hzero hhalf hq)
  calc
    normalizedEmbedding (SU2Characters.normalizingGL theta y hzero hhalf hq)
        (FreeGroup.lift (generators theta y hq) r) =
      FreeGroup.lift (CPresentation.matrixGenerators (diagonalMeridian theta)
        (diagonalMeridian theta)⁻¹ (y : ℂ)
        (mul_inv_cancel₀ (diagonalMeridian_ne_zero theta))) r :=
      DFunLike.congr_fun (normalized_free_lift theta y hzero hhalf hq) r
    _ = 1 := CPresentation.matrix_relations m _ _ _
      (mul_inv_cancel₀ (diagonalMeridian_ne_zero theta))
      (matrix_relation m hm theta y hF) r hr
    _ = normalizedEmbedding (SU2Characters.normalizingGL theta y hzero hhalf hq) 1 :=
      (map_one _).symm

/-- Actual descent to Mathlib's special unitary group. No group relation is assumed. -/
def representation (m : ℕ) (hm : 2 ≤ m) (theta y : ℝ)
    (hzero : 0 < theta) (hhalf : theta ≤ Real.pi / 2)
    (hq : |SU2Characters.coordinate theta y| < 1)
    (hF : rileyF (m : ℤ) (4 * Real.cos theta ^ 2) y = 0) :
    CPresentation.Presented m →* Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  PresentedGroup.toGroup (su2_relations m hm theta y hzero hhalf hq hF)

/-- The real physical inequalities supply the unitary coordinate condition. -/
def physicalRepresentation (m : ℕ) (hm : 2 ≤ m) (theta y : ℝ)
    (hzero : 0 < theta) (hhalf : theta ≤ Real.pi / 2)
    (hlower : 4 * Real.cos theta ^ 2 - 2 < y) (hupper : y < 2)
    (hF : rileyF (m : ℤ) (4 * Real.cos theta ^ 2) y = 0) :
    CPresentation.Presented m →* Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  representation m hm theta y hzero hhalf
    (SU2Characters.coordinate_abs_lt_one hzero hhalf hlower hupper) hF

@[simp] theorem representation_generator (m : ℕ) (hm : 2 ≤ m) (theta y : ℝ)
    (hzero : 0 < theta) (hhalf : theta ≤ Real.pi / 2)
    (hq : |SU2Characters.coordinate theta y| < 1)
    (hF : rileyF (m : ℤ) (4 * Real.cos theta ^ 2) y = 0) (g : CPresentation.Generator) :
    representation m hm theta y hzero hhalf hq hF (PresentedGroup.of g) =
      generators theta y hq g := by
  simp [representation, PresentedGroup.toGroup.of]

@[simp] theorem representation_meridian (m : ℕ) (hm : 2 ≤ m) (theta y : ℝ)
    (hzero : 0 < theta) (hhalf : theta ≤ Real.pi / 2)
    (hq : |SU2Characters.coordinate theta y| < 1)
    (hF : rileyF (m : ℤ) (4 * Real.cos theta ^ 2) y = 0) :
    representation m hm theta y hzero hhalf hq hF (CPresentation.meridian m) =
      SU2Characters.meridian theta := by
  simp [CPresentation.meridian, generators]

@[simp] theorem representation_secondGenerator (m : ℕ) (hm : 2 ≤ m) (theta y : ℝ)
    (hzero : 0 < theta) (hhalf : theta ≤ Real.pi / 2)
    (hq : |SU2Characters.coordinate theta y| < 1)
    (hF : rileyF (m : ℤ) (4 * Real.cos theta ^ 2) y = 0) :
    representation m hm theta y hzero hhalf hq hF (CPresentation.secondGenerator m) =
      SU2Characters.partner theta y hq := by
  simp [CPresentation.secondGenerator, generators]

/-- Noncommutation of actual group images, with no classification hypothesis. -/
theorem representation_noncommute (m : ℕ) (hm : 2 ≤ m) (theta y : ℝ)
    (hzero : 0 < theta) (hhalf : theta ≤ Real.pi / 2)
    (hq : |SU2Characters.coordinate theta y| < 1)
    (hF : rileyF (m : ℤ) (4 * Real.cos theta ^ 2) y = 0) :
    representation m hm theta y hzero hhalf hq hF (CPresentation.meridian m) *
      representation m hm theta y hzero hhalf hq hF (CPresentation.secondGenerator m) ≠
    representation m hm theta y hzero hhalf hq hF (CPresentation.secondGenerator m) *
      representation m hm theta y hzero hhalf hq hF (CPresentation.meridian m) := by
  simpa only [representation_meridian, representation_secondGenerator] using
    SU2Characters.group_noncommute hzero hhalf hq

def rileyRepresentation (m : ℕ) (hm : 2 ≤ m) (theta y : ℝ)
    (hF : rileyF (m : ℤ) (4 * Real.cos theta ^ 2) y = 0) : CPresentation.Presented m →* CGL :=
  CPresentation.representation m (diagonalMeridian theta) (diagonalMeridian theta)⁻¹
    (y : ℂ) (mul_inv_cancel₀ (diagonalMeridian_ne_zero theta))
    (matrix_relation m hm theta y hF)

/-- The entire descended representation, not only its assigned generators,
is conjugate to the frozen Riley representation. -/
theorem normalized_representation (m : ℕ) (hm : 2 ≤ m) (theta y : ℝ)
    (hzero : 0 < theta) (hhalf : theta ≤ Real.pi / 2)
    (hq : |SU2Characters.coordinate theta y| < 1)
    (hF : rileyF (m : ℤ) (4 * Real.cos theta ^ 2) y = 0) :
    (normalizedEmbedding (SU2Characters.normalizingGL theta y hzero hhalf hq)).comp
      (representation m hm theta y hzero hhalf hq hF) =
    rileyRepresentation m hm theta y hF := by
  apply PresentedGroup.ext
  intro g
  simp only [MonoidHom.comp_apply, representation_generator, rileyRepresentation,
    CPresentation.representation, PresentedGroup.toGroup.of]
  exact normalized_generators theta y hzero hhalf hq g

theorem representation_conjugacy (m : ℕ) (hm : 2 ≤ m) (theta y : ℝ)
    (hzero : 0 < theta) (hhalf : theta ≤ Real.pi / 2)
    (hq : |SU2Characters.coordinate theta y| < 1)
    (hF : rileyF (m : ℤ) (4 * Real.cos theta ^ 2) y = 0)
    (g : CPresentation.Presented m) :
    (↑((SU2Characters.normalizingGL theta y hzero hhalf hq)⁻¹) : CMatrix) *
      (representation m hm theta y hzero hhalf hq hF g : CMatrix) *
      (SU2Characters.normalizingGL theta y hzero hhalf hq : CMatrix) =
    (rileyRepresentation m hm theta y hF g : CMatrix) := by
  exact congrArg (fun u : CGL => (u : CMatrix))
    (DFunLike.congr_fun (normalized_representation m hm theta y hzero hhalf hq hF) g)

/-- Evaluation of the actual inverse reversal-longitude in the SU(2) representation. -/
theorem representation_longitude_conjugacy (m : ℕ) (hm : 2 ≤ m) (theta y : ℝ)
    (hzero : 0 < theta) (hhalf : theta ≤ Real.pi / 2)
    (hq : |SU2Characters.coordinate theta y| < 1)
    (hF : rileyF (m : ℤ) (4 * Real.cos theta ^ 2) y = 0) :
    (↑((SU2Characters.normalizingGL theta y hzero hhalf hq)⁻¹) : CMatrix) *
      (representation m hm theta y hzero hhalf hq hF (CPresentation.longitude m) : CMatrix) *
      (SU2Characters.normalizingGL theta y hzero hhalf hq : CMatrix) =
    rileyMatrixLongitude m (diagonalMeridian theta) (diagonalMeridian theta)⁻¹ (y : ℂ) := by
  rw [representation_conjugacy]
  exact CPresentation.representation_longitude m _ _ _ _ _

/-- A nonzero vector spanning the normalized meridian eigenline. -/
def eigenvector (theta y : ℝ)
    (hzero : 0 < theta) (hhalf : theta ≤ Real.pi / 2)
    (hq : |SU2Characters.coordinate theta y| < 1) : Fin 2 → ℂ :=
  (SU2Characters.normalizingGL theta y hzero hhalf hq : CMatrix).mulVec ![1, 0]

theorem eigenvector_ne_zero (theta y : ℝ)
    (hzero : 0 < theta) (hhalf : theta ≤ Real.pi / 2)
    (hq : |SU2Characters.coordinate theta y| < 1) :
    eigenvector theta y hzero hhalf hq ≠ 0 := by
  intro h
  have hi := Matrix.mulVec_injective_of_isUnit
    (SU2Characters.normalizingGL theta y hzero hhalf hq).isUnit
  have hv : (![1, 0] : Fin 2 → ℂ) = 0 := hi (by simpa [eigenvector] using h)
  have h0 := congrFun hv 0
  norm_num at h0

private theorem first_basis_eigenvalue (Q : CMatrix) (z : ℂ)
    (h00 : Q 0 0 = z) (h10 : Q 1 0 = 0) :
    Q.mulVec ![1, 0] = z • (![1, 0] : Fin 2 → ℂ) := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h00, h10]

/-- Transfer an actual eigenvector through the same GL conjugacy. -/
theorem eigenvector_transfer (P : CGL) (U Q : CMatrix) (z : ℂ)
    (hconj : (↑(P⁻¹) : CMatrix) * U * (P : CMatrix) = Q)
    (h00 : Q 0 0 = z) (h10 : Q 1 0 = 0) :
    U.mulVec ((P : CMatrix).mulVec ![1, 0]) =
      z • ((P : CMatrix).mulVec ![1, 0]) := by
  have hi : U * (P : CMatrix) = (P : CMatrix) * Q := by
    have h := congrArg (fun T : CMatrix => (P : CMatrix) * T) hconj
    simpa only [← Matrix.mul_assoc, Units.mul_inv, one_mul] using h
  calc
    U.mulVec ((P : CMatrix).mulVec ![1, 0]) =
        (U * (P : CMatrix)).mulVec ![1, 0] := Matrix.mulVec_mulVec (![1, 0] : Fin 2 → ℂ) U (P : CMatrix)
    _ = ((P : CMatrix) * Q).mulVec ![1, 0] := by rw [hi]
    _ = (P : CMatrix).mulVec (Q.mulVec ![1, 0]) := (Matrix.mulVec_mulVec (![1, 0] : Fin 2 → ℂ) (P : CMatrix) Q).symm
    _ = (P : CMatrix).mulVec (z • (![1, 0] : Fin 2 → ℂ)) := by
      rw [first_basis_eigenvalue Q z h00 h10]
    _ = z • ((P : CMatrix).mulVec ![1, 0]) := Matrix.mulVec_smul _ _ _

/-- The algebraically defined inverse-longitude has the printed scalar as an
actual eigenvalue of its special-unitary image, on a proved nonzero vector. -/
theorem representation_longitude_eigenvalue (m : ℕ) (hm : 2 ≤ m) (theta y : ℝ)
    (hzero : 0 < theta) (hhalf : theta ≤ Real.pi / 2)
    (hq : |SU2Characters.coordinate theta y| < 1)
    (hF : rileyF (m : ℤ) (4 * Real.cos theta ^ 2) y = 0) :
    let z := -((diagonalMeridian theta)⁻¹ * rileyLongitudeA (m : ℤ) (y : ℂ) -
      diagonalMeridian theta * rileyLongitudeB (m : ℤ) (y : ℂ)) /
      (diagonalMeridian theta * rileyLongitudeA (m : ℤ) (y : ℂ) -
      (diagonalMeridian theta)⁻¹ * rileyLongitudeB (m : ℤ) (y : ℂ))
    eigenvector theta y hzero hhalf hq ≠ 0 ∧
      (representation m hm theta y hzero hhalf hq hF (CPresentation.longitude m) : CMatrix).mulVec
        (eigenvector theta y hzero hhalf hq) =
      z • eigenvector theta y hzero hhalf hq := by
  dsimp only
  obtain ⟨_, h00, h10⟩ := riley_matrix_longitude_formula m hm
    (diagonalMeridian theta) (diagonalMeridian theta)⁻¹ (y : ℂ)
    (mul_inv_cancel₀ (diagonalMeridian_ne_zero theta)) (matrix_relation m hm theta y hF)
  refine ⟨eigenvector_ne_zero theta y hzero hhalf hq, ?_⟩
  exact eigenvector_transfer _ _ _ _
    (representation_longitude_conjugacy m hm theta y hzero hhalf hq hF) h00 h10


/-- The actual generator matrices have no common nonzero complex eigenvector.
This proves absence of an invariant complex line directly, without appealing
to a classification theorem for SU(2) representations. -/
theorem pair_no_common_eigenvector (theta y : ℝ)
    (hzero : 0 < theta) (hhalf : theta ≤ Real.pi / 2)
    (hq : |SU2Characters.coordinate theta y| < 1)
    (v : Fin 2 → ℂ) (hv : v ≠ 0) (z w : ℂ)
    (hA : (SU2Characters.meridianMatrix theta).mulVec v = z • v)
    (hB : (SU2Characters.partnerMatrix theta y).mulVec v = w • v) : False := by
  have hs := SU2Characters.sin_pos hzero hhalf
  have hr := SU2Characters.radius_pos hq
  have hOff : ((SU2Characters.radius theta y * Real.sin theta : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (mul_pos hr hs))
  by_cases hv0 : v 0 = 0
  · have hv1 : v 1 ≠ 0 := by
      intro h
      apply hv
      ext i
      fin_cases i <;> simp [hv0, h]
    have hb : ((SU2Characters.radius theta y * Real.sin theta : ℝ) : ℂ) * v 1 = 0 := by
      simpa [SU2Characters.partnerMatrix, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, hv0] using congrFun hB 0
    exact (mul_ne_zero hOff hv1) hb
  · by_cases hv1 : v 1 = 0
    · have hb : ((SU2Characters.radius theta y * Real.sin theta : ℝ) : ℂ) * v 0 = 0 := by
        simpa [SU2Characters.partnerMatrix, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two, hv1] using congrFun hB 1
      exact (mul_ne_zero hOff hv0) hb
    · have ha0 : diagonalMeridian theta * v 0 = z * v 0 := by
        simpa [SU2Characters.meridianMatrix, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two] using congrFun hA 0
      have ha1 : star (diagonalMeridian theta) * v 1 = z * v 1 := by
        simpa [SU2Characters.meridianMatrix, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two] using congrFun hA 1
      have hz0 := mul_right_cancel₀ hv0 ha0
      have hz1 := mul_right_cancel₀ hv1 ha1
      have hm : diagonalMeridian theta = star (diagonalMeridian theta) := hz0.trans hz1.symm
      have him := congrArg Complex.im hm
      simp [diagonalMeridian, Complex.sin_ofReal_re] at him
      linarith

/-- The two actual generator images preserve no common complex eigenline. -/
theorem representation_no_common_eigenvector (m : ℕ) (hm : 2 ≤ m) (theta y : ℝ)
    (hzero : 0 < theta) (hhalf : theta ≤ Real.pi / 2)
    (hq : |SU2Characters.coordinate theta y| < 1)
    (hF : rileyF (m : ℤ) (4 * Real.cos theta ^ 2) y = 0)
    (v : Fin 2 → ℂ) (hv : v ≠ 0) (z w : ℂ)
    (hA : (representation m hm theta y hzero hhalf hq hF
      (CPresentation.meridian m) : CMatrix).mulVec v = z • v)
    (hB : (representation m hm theta y hzero hhalf hq hF
      (CPresentation.secondGenerator m) : CMatrix).mulVec v = w • v) : False := by
  rw [representation_meridian] at hA
  rw [representation_secondGenerator] at hB
  exact pair_no_common_eigenvector theta y hzero hhalf hq v hv z w hA hB

/-- The diagonal parameter is positive throughout the strict birth chamber. -/
theorem diagonalParameter_pos_open (m : ℕ) (hm : 2 ≤ m) (t : ℝ)
    (ht : t ∈ Set.Ioc (2 * Real.pi * birthFrequency (m : ℝ)) (3 / (5 * (m : ℝ)))) :
    0 < diagonalParameter m hm t := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have htcc : t ∈ Set.Icc (2 * Real.pi * birthFrequency (m : ℝ))
      (3 / (5 * (m : ℝ))) := ⟨ht.1.le, ht.2⟩
  have ha := smallPhase_angle_bounds hm2 htcc
  have hb := (birthFrequency_bounds hm2).1
  have hx0 : (0 : ℝ) < 1 / (2 * (m : ℝ)) := by positivity
  have hx1 : (1 : ℝ) / (2 * (m : ℝ)) ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * (m : ℝ))).mpr
    linarith
  have hsin : 1 / (2 * (m : ℝ)) < Real.sin t := by
    have hs := Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (show -(Real.pi / 2) ≤ 2 * Real.pi * birthFrequency (m : ℝ) by
        have hb0 : 0 < 2 * Real.pi * birthFrequency (m : ℝ) := by positivity
        linarith [Real.pi_pos])
      ha.2.le ht.1
    rwa [phase_birth_angle, Real.sin_arcsin (by linarith) hx1] at hs
  have hsq : diagonalQ m 0 < Real.sin t ^ 2 := by
    rw [diagonalQ_zero]
    have hid : (1 / (2 * (m : ℝ))) ^ 2 = 1 / (4 * (m : ℝ)^2) := by ring
    rw [← hid]
    exact pow_lt_pow_left₀ hsin hx0.le (by norm_num)
  have hmem := diagonalQ_contains_phase m hm t htcc
  exact unitIntervalInverse_pos _ _ _ hsq hmem.2

def concreteY (m : ℕ) (hm : 2 ≤ m) (t : ℝ) : ℝ :=
  2 * Real.cos ((concretePhaseModel m hm).u t / (m : ℝ))

/-- Both strict physical-strip inequalities follow from the constructed root. -/
theorem concreteY_physical (m : ℕ) (hm : 2 ≤ m) (t : ℝ)
    (ht : t ∈ Set.Ioc (2 * Real.pi * birthFrequency (m : ℝ)) (3 / (5 * (m : ℝ)))) :
    4 * Real.cos t ^ 2 - 2 < concreteY m hm t ∧ concreteY m hm t < 2 := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have htcc : t ∈ Set.Icc (2 * Real.pi * birthFrequency (m : ℝ))
      (3 / (5 * (m : ℝ))) := ⟨ht.1.le, ht.2⟩
  have hu := diagonalParameter_mem m hm t
  have hu0 := diagonalParameter_pos_open m hm t ht
  have hdiag := diagonalRiley_of_q m hm (diagonalParameter m hm t) t hu
    (diagonalQ_diagonalParameter m hm t htcc)
  have hlo : 0 < 2 * Real.cos (diagonalParameter m hm t / (m : ℝ)) + 2 -
      4 * Real.cos t ^ 2 := by
    by_contra hn
    have hnonpos := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn)
      (sq_nonneg (chebyshevS ((m : ℤ) - 1)
        (2 * Real.cos (diagonalParameter m hm t / (m : ℝ)))))
    linarith
  have hphi0 : 0 < diagonalParameter m hm t / (m : ℝ) := div_pos hu0 hm0
  have hphi1 : diagonalParameter m hm t / (m : ℝ) ≤ 1 := by
    apply (div_le_iff₀ hm0).mpr
    linarith [hu.2]
  have hcos := Real.cos_lt_cos_of_nonneg_of_le_pi (by norm_num : (0 : ℝ) ≤ 0)
    (le_trans hphi1 (by linarith [Real.pi_gt_three])) hphi0
  simp only [Real.cos_zero] at hcos
  change 4 * Real.cos t ^ 2 - 2 <
      2 * Real.cos (diagonalParameter m hm t / (m : ℝ)) ∧
    2 * Real.cos (diagonalParameter m hm t / (m : ℝ)) < 2
  constructor <;> linarith

private theorem concrete_angles (m : ℕ) (hm : 2 ≤ m) (t : ℝ)
    (ht : t ∈ Set.Ioc (2 * Real.pi * birthFrequency (m : ℝ)) (3 / (5 * (m : ℝ)))) :
    0 < t ∧ t ≤ Real.pi / 2 := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have ha := smallPhase_angle_bounds hm2 ⟨ht.1.le, ht.2⟩
  exact ⟨ha.1, ha.2.le⟩

private theorem concrete_coordinate (m : ℕ) (hm : 2 ≤ m) (t : ℝ)
    (ht : t ∈ Set.Ioc (2 * Real.pi * birthFrequency (m : ℝ)) (3 / (5 * (m : ℝ)))) :
    |SU2Characters.coordinate t (concreteY m hm t)| < 1 :=
  SU2Characters.coordinate_abs_lt_one (concrete_angles m hm t ht).1
    (concrete_angles m hm t ht).2 (concreteY_physical m hm t ht).1
    (concreteY_physical m hm t ht).2

private theorem concrete_root (m : ℕ) (hm : 2 ≤ m) (t : ℝ)
    (ht : t ∈ Set.Ioc (2 * Real.pi * birthFrequency (m : ℝ)) (3 / (5 * (m : ℝ)))) :
    rileyF (m : ℤ) (4 * Real.cos t ^ 2) (concreteY m hm t) = 0 :=
  concretePhaseModel_riley_root m hm t ⟨ht.1.le, ht.2⟩

/-- A genuine special-unitary representation on the entire strict birth chamber.
Its only inputs are m≥2 and the constructed angle interval. -/
def concreteRepresentation (m : ℕ) (hm : 2 ≤ m) (t : ℝ)
    (ht : t ∈ Set.Ioc (2 * Real.pi * birthFrequency (m : ℝ)) (3 / (5 * (m : ℝ)))) :
    CPresentation.Presented m →* Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  representation m hm t (concreteY m hm t) (concrete_angles m hm t ht).1
    (concrete_angles m hm t ht).2 (concrete_coordinate m hm t ht)
    (concrete_root m hm t ht)

def concreteEigenvector (m : ℕ) (hm : 2 ≤ m) (t : ℝ)
    (ht : t ∈ Set.Ioc (2 * Real.pi * birthFrequency (m : ℝ)) (3 / (5 * (m : ℝ)))) :
    Fin 2 → ℂ :=
  eigenvector t (concreteY m hm t) (concrete_angles m hm t ht).1
    (concrete_angles m hm t ht).2 (concrete_coordinate m hm t ht)

/-- The concrete representation has noncommuting actual generator images. -/
theorem concreteRepresentation_noncommute (m : ℕ) (hm : 2 ≤ m) (t : ℝ)
    (ht : t ∈ Set.Ioc (2 * Real.pi * birthFrequency (m : ℝ)) (3 / (5 * (m : ℝ)))) :
    concreteRepresentation m hm t ht (CPresentation.meridian m) *
      concreteRepresentation m hm t ht (CPresentation.secondGenerator m) ≠
    concreteRepresentation m hm t ht (CPresentation.secondGenerator m) *
      concreteRepresentation m hm t ht (CPresentation.meridian m) :=
  representation_noncommute m hm t (concreteY m hm t) _ _ _ _

/-- The concrete generator images preserve no common complex eigenline. -/
theorem concreteRepresentation_no_common_eigenvector (m : ℕ) (hm : 2 ≤ m) (t : ℝ)
    (ht : t ∈ Set.Ioc (2 * Real.pi * birthFrequency (m : ℝ)) (3 / (5 * (m : ℝ))))
    (v : Fin 2 → ℂ) (hv : v ≠ 0) (z w : ℂ)
    (hA : (concreteRepresentation m hm t ht (CPresentation.meridian m) : CMatrix).mulVec v = z • v)
    (hB : (concreteRepresentation m hm t ht (CPresentation.secondGenerator m) : CMatrix).mulVec v =
      w • v) : False :=
  representation_no_common_eigenvector m hm t (concreteY m hm t) _ _ _ _ v hv z w hA hB

/-- The constructed phase is an actual longitude eigenvalue in the SU(2)
representation, on a proved nonzero vector. -/
theorem concreteRepresentation_longitude_eigenvalue (m : ℕ) (hm : 2 ≤ m) (t : ℝ)
    (ht : t ∈ Set.Ioc (2 * Real.pi * birthFrequency (m : ℝ)) (3 / (5 * (m : ℝ)))) :
    concreteEigenvector m hm t ht ≠ 0 ∧
      (concreteRepresentation m hm t ht (CPresentation.longitude m) : CMatrix).mulVec
        (concreteEigenvector m hm t ht) =
      Complex.exp ((((concretePhaseModel m hm).beta t : ℝ) : ℂ) * Complex.I) •
        concreteEigenvector m hm t ht := by
  have hp := concretePeripheral_eigenvalue m hm t ⟨ht.1.le, ht.2⟩
  refine ⟨eigenvector_ne_zero _ _ _ _ _, ?_⟩
  exact eigenvector_transfer _ _ _ _
    (representation_longitude_conjugacy m hm t (concreteY m hm t)
      (concrete_angles m hm t ht).1 (concrete_angles m hm t ht).2
      (concrete_coordinate m hm t ht) (concrete_root m hm t ht)) hp.1 hp.2


/-- The transferred nonzero vector is the actual meridian eigenline. -/
theorem meridian_eigenvector (theta y : ℝ)
    (hzero : 0 < theta) (hhalf : theta ≤ Real.pi / 2)
    (hq : |SU2Characters.coordinate theta y| < 1) :
    (SU2Characters.meridian theta : CMatrix).mulVec (eigenvector theta y hzero hhalf hq) =
      diagonalMeridian theta • eigenvector theta y hzero hhalf hq := by
  apply eigenvector_transfer (SU2Characters.normalizingGL theta y hzero hhalf hq)
    (SU2Characters.meridian theta : CMatrix)
    (rileyMatrixA (diagonalMeridian theta) (diagonalMeridian theta)⁻¹)
  · simpa only [Matrix.coe_units_inv] using
      SU2Characters.normalizingGL_meridian_conjugacy theta y hzero hhalf hq
  · simp [rileyMatrixA]
  · simp [rileyMatrixA]

/-- The meridian and longitude phase are measured on the same actual eigenline. -/
theorem concreteRepresentation_meridian_eigenvalue (m : ℕ) (hm : 2 ≤ m) (t : ℝ)
    (ht : t ∈ Set.Ioc (2 * Real.pi * birthFrequency (m : ℝ)) (3 / (5 * (m : ℝ)))) :
    (concreteRepresentation m hm t ht (CPresentation.meridian m) : CMatrix).mulVec
      (concreteEigenvector m hm t ht) =
    diagonalMeridian t • concreteEigenvector m hm t ht := by
  change (representation m hm t (concreteY m hm t)
    (concrete_angles m hm t ht).1 (concrete_angles m hm t ht).2
    (concrete_coordinate m hm t ht) (concrete_root m hm t ht)
    (CPresentation.meridian m) : CMatrix).mulVec _ = _
  rw [representation_meridian]
  exact meridian_eigenvector _ _ _ _ _

/-- A concrete representation and a common peripheral-word eigenline, with only
m≥2 and the strict birth chamber as assumptions. The words are still the named
algebraic elements; geometric peripheral identification is a separate theorem. -/
theorem concreteRepresentation_joint_eigenvalues (m : ℕ) (hm : 2 ≤ m) (t : ℝ)
    (ht : t ∈ Set.Ioc (2 * Real.pi * birthFrequency (m : ℝ)) (3 / (5 * (m : ℝ)))) :
    ∃ v : Fin 2 → ℂ, v ≠ 0 ∧
      (concreteRepresentation m hm t ht (CPresentation.meridian m) : CMatrix).mulVec v =
        diagonalMeridian t • v ∧
      (concreteRepresentation m hm t ht (CPresentation.longitude m) : CMatrix).mulVec v =
        Complex.exp ((((concretePhaseModel m hm).beta t : ℝ) : ℂ) * Complex.I) • v := by
  exact ⟨concreteEigenvector m hm t ht, (concreteRepresentation_longitude_eigenvalue m hm t ht).1,
    concreteRepresentation_meridian_eigenvalue m hm t ht,
    (concreteRepresentation_longitude_eigenvalue m hm t ht).2⟩

end KnotHolonomy.Family.SU2Representation




