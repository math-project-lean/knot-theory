import KnotHolonomy.Dots.Development.FlatCorrespondence.BirthCanonicalMatrices
import KnotHolonomy.Family.Presentation

/-! A fixed full-SU2 diagonal conjugation implements signed-parameter reversal
on both actual generators. This transports the positive relation to the
negative half-interval without assuming an extension of the relation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Family
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

def birthSignGauge : SU2 := SU2Characters.meridian (Real.pi / 2)

theorem birthSignGauge_coe : (birthSignGauge : Matrix2) = H := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [birthSignGauge, SU2Characters.meridianMatrix, diagonalMeridian, H]

theorem birthSignGauge_inverse_coe : ((birthSignGauge⁻¹ : SU2) : Matrix2) = -H := by
  change (birthSignGauge : Matrix2)ᴴ = -H
  rw [birthSignGauge_coe]
  exact H_mem_su2.1

theorem birthSignGauge_meridian (θ : ℝ) :
    birthSignGauge * SU2Characters.meridian θ * birthSignGauge⁻¹ =
      SU2Characters.meridian θ := by
  apply Subtype.ext
  change (birthSignGauge : Matrix2) * SU2Characters.meridianMatrix θ *
    ((birthSignGauge⁻¹ : SU2) : Matrix2) = SU2Characters.meridianMatrix θ
  rw [birthSignGauge_coe, birthSignGauge_inverse_coe]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [H, SU2Characters.meridianMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp

theorem birthSignGauge_rotation (s : ℝ) :
    birthSignGauge * birthRotation s * birthSignGauge⁻¹ = birthRotation (-s) := by
  apply Subtype.ext
  change (birthSignGauge : Matrix2) * birthRotationMatrix s *
    ((birthSignGauge⁻¹ : SU2) : Matrix2) = birthRotationMatrix (-s)
  rw [birthSignGauge_coe, birthSignGauge_inverse_coe]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [H, birthRotationMatrix, Matrix.mul_apply, Fin.sum_univ_two,
      Real.arcsin_neg, Real.cos_neg, Real.sin_neg, Complex.mul_re, Complex.mul_im]

theorem birthMeridian_neg (m : ℕ) (u : ℝ) : birthMeridian m (-u) = birthMeridian m u := by
  simp only [birthMeridian, birthPhaseAngle_even]

theorem birthPartner_neg (m : ℕ) (u : ℝ) :
    birthPartner m (-u) = birthSignGauge * birthPartner m u * birthSignGauge⁻¹ := by
  have hP : MulAut.conj birthSignGauge (birthRotation (birthPhaseS m u)) =
      birthRotation (-birthPhaseS m u) := birthSignGauge_rotation _
  have hM : MulAut.conj birthSignGauge (SU2Characters.meridian (birthPhaseAngle m u)) =
      SU2Characters.meridian (birthPhaseAngle m u) := birthSignGauge_meridian _
  change birthPartner m (-u) = MulAut.conj birthSignGauge (birthPartner m u)
  simp only [birthPartner, birthConjugatedMeridian, map_mul, map_inv,
    hP, hM, birthPhaseAngle_even, birthPhaseS_odd]

def birthGenerators (m : ℕ) (u : ℝ) : CPresentation.Generator → SU2
  | .a => birthMeridian m u
  | .b => birthPartner m u

@[simp] theorem birthGenerators_a (m : ℕ) (u : ℝ) :
    birthGenerators m u CPresentation.Generator.a = birthMeridian m u := rfl
@[simp] theorem birthGenerators_b (m : ℕ) (u : ℝ) :
    birthGenerators m u CPresentation.Generator.b = birthPartner m u := rfl

theorem birthGenerators_neg (m : ℕ) (u : ℝ) (gen : CPresentation.Generator) :
    birthGenerators m (-u) gen = birthSignGauge * birthGenerators m u gen * birthSignGauge⁻¹ := by
  cases gen with
  | a => simpa only [birthGenerators_a, birthMeridian, birthPhaseAngle_even] using
      (birthSignGauge_meridian (birthPhaseAngle m u)).symm
  | b => exact birthPartner_neg m u

end KnotHolonomy.Dots.Development.FlatCorrespondence
