import KnotHolonomy.Dots.Development.FlatCorrespondence.SignedBirthCoordinates
import KnotHolonomy.Dots.Development.GaugeGeometry.PointwiseCalculus

/-! A genuine determinant-one unitary rotation through the endpoint. Its
matrix entries are analytic at zero and its velocity is the actual X(i). -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

def birthRotationMatrix (s : ℝ) : Matrix2 :=
  !![(Real.cos (Real.arcsin s) : ℂ), Complex.I * (Real.sin (Real.arcsin s) : ℂ);
     Complex.I * (Real.sin (Real.arcsin s) : ℂ), (Real.cos (Real.arcsin s) : ℂ)]

theorem birthRotationMatrix_mem_unitary (s : ℝ) :
    birthRotationMatrix s ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [birthRotationMatrix, Matrix.star_eq_conjTranspose, Matrix.mul_apply,
      Fin.sum_univ_two, Complex.mul_re, Complex.mul_im, Complex.cos_ofReal_re,
      Complex.sin_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im] <;>
    nlinarith [Real.sin_sq_add_cos_sq (Real.arcsin s)]

theorem birthRotationMatrix_det (s : ℝ) : (birthRotationMatrix s).det = 1 := by
  apply Complex.ext <;>
    simp [birthRotationMatrix, Matrix.det_fin_two, Complex.mul_re, Complex.mul_im,
      Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im] <;>
    nlinarith [Real.sin_sq_add_cos_sq (Real.arcsin s)]

def birthRotation (s : ℝ) : SU2 :=
  ⟨birthRotationMatrix s, Matrix.mem_specialUnitaryGroup_iff.mpr
    ⟨birthRotationMatrix_mem_unitary s, birthRotationMatrix_det s⟩⟩

@[simp] theorem birthRotation_coe (s : ℝ) : (birthRotation s : Matrix2) = birthRotationMatrix s := rfl

@[simp] theorem birthRotation_zero : birthRotation 0 = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [birthRotationMatrix]

theorem birthRotation_contDiffAt_zero :
    ContDiffAt ℝ ω (fun s => (birthRotation s : Matrix2)) 0 := by
  have ha : ContDiffAt ℝ ω Real.arcsin 0 := Real.contDiffAt_arcsin (by norm_num) (by norm_num)
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j <;> dsimp [birthRotation, birthRotationMatrix] <;> fun_prop

theorem birthRotation_hasDerivAt_zero :
    HasDerivAt (fun s => (birthRotation s : Matrix2)) (X Complex.I) 0 := by
  have ha : HasDerivAt Real.arcsin 1 0 := by
    simpa using Real.hasDerivAt_arcsin (x := 0) (by norm_num) (by norm_num)
  have hc : HasDerivAt (fun s => (Real.cos (Real.arcsin s) : ℂ)) 0 0 := by
    simpa using ha.cos.ofReal_comp
  have hs : HasDerivAt (fun s => Complex.I * (Real.sin (Real.arcsin s) : ℂ)) Complex.I 0 := by
    simpa using ha.sin.ofReal_comp.const_mul Complex.I
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j
  · simpa [birthRotationMatrix, X] using hc
  · simpa [birthRotationMatrix, X] using hs
  · simpa [birthRotationMatrix, X] using hs
  · simpa [birthRotationMatrix, X] using hc

theorem birthRotation_neg (s : ℝ) : birthRotation (-s) = (birthRotation s)⁻¹ := by
  apply Subtype.ext
  change birthRotationMatrix (-s) = (birthRotationMatrix s)ᴴ
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [birthRotationMatrix, Matrix.conjTranspose, Real.arcsin_neg, Real.cos_neg,
      Real.sin_neg, Complex.mul_re, Complex.mul_im]

def birthConjugatedMeridian (θ s : ℝ) : SU2 :=
  birthRotation s * Family.SU2Characters.meridian θ * (birthRotation s)⁻¹

end KnotHolonomy.Dots.Development.FlatCorrespondence
