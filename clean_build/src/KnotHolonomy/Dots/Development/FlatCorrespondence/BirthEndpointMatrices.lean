import KnotHolonomy.Dots.Development.FlatCorrespondence.BirthSU2Rotation

/-! Actual SU2 generator curves and their raw endpoint velocities. The second
velocity here is a matrix velocity; the later native cocycle must multiply it
by the inverse endpoint meridian to obtain the right logarithmic derivative. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.GaugeGeometry
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

def birthMeridian (m : ℕ) (u : ℝ) : SU2 := Family.SU2Characters.meridian (birthPhaseAngle m u)
def birthPartner (m : ℕ) (u : ℝ) : SU2 :=
  birthConjugatedMeridian (birthPhaseAngle m u) (birthPhaseS m u)

@[simp] theorem birthMeridian_zero (m : ℕ) (hm : 2 ≤ m) :
    birthMeridian m 0 = Family.SU2Characters.meridian (Real.arcsin (1 / (2 * (m : ℝ)))) := by
  simp only [birthMeridian, birthPhaseAngle_zero m hm]

@[simp] theorem birthPartner_zero (m : ℕ) : birthPartner m 0 = birthMeridian m 0 := by
  simp [birthPartner, birthConjugatedMeridian, birthMeridian]

theorem birthMeridian_contDiffAt_zero (m : ℕ) (hm : 2 ≤ m) :
    ContDiffAt ℝ ω (fun u => (birthMeridian m u : Matrix2)) 0 :=
  Family.RileyImplicitBranch.Point.canonical_meridian_contDiff.contDiffAt.comp 0
    (birthPhaseAngle_contDiffAt_zero m hm)

theorem birthPartner_contDiffAt_zero (m : ℕ) (hm : 2 ≤ m) :
    ContDiffAt ℝ ω (fun u => (birthPartner m u : Matrix2)) 0 := by
  have hp : ContDiffAt ℝ ω (fun u => (birthRotation (birthPhaseS m u) : Matrix2)) 0 := by
    have hr : ContDiffAt ℝ ω (fun s => (birthRotation s : Matrix2)) (birthPhaseS m 0) := by
      simpa using birthRotation_contDiffAt_zero
    simpa only [Function.comp_def] using! hr.comp 0 (birthPhaseS_contDiffAt_zero m hm)
  exact matrix_contDiffAt_mul_coordinates
    (matrix_contDiffAt_mul_coordinates hp (birthMeridian_contDiffAt_zero m hm))
    (su2Inverse_contDiffAt (fun u => birthRotation (birthPhaseS m u)) hp)

theorem birthMeridian_hasDerivAt_zero (m : ℕ) (hm : 2 ≤ m) :
    HasDerivAt (fun u => (birthMeridian m u : Matrix2)) 0 0 := by
  have hm' := Family.RileyImplicitBranch.Point.canonical_meridian_contDiff.differentiable (by simp)
  simpa using! (hm' (birthPhaseAngle m 0)).hasDerivAt.scomp 0
    (birthPhaseAngle_hasDerivAt_zero m hm)

theorem birthRotation_meridian_velocity (θ : ℝ) :
    X Complex.I * Family.SU2Characters.meridianMatrix θ +
      Family.SU2Characters.meridianMatrix θ * (X Complex.I)ᴴ =
        (2 * Real.sin θ) • X 1 := by
  rw [(X_mem_su2 Complex.I).1, mul_neg]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [X, Family.SU2Characters.meridianMatrix, diagonalMeridian, Matrix.mul_apply,
      Fin.sum_univ_two, Complex.mul_re, Complex.mul_im, Complex.real_smul] <;> ring

theorem birthPartner_hasDerivAt_zero (m : ℕ) (hm : 2 ≤ m) :
    HasDerivAt (fun u => (birthPartner m u : Matrix2)) ((1 / (m : ℝ)) • X 1) 0 := by
  have hp : HasDerivAt (fun u => (birthRotation (birthPhaseS m u) : Matrix2)) (X Complex.I) 0 := by
    have hr : HasDerivAt (fun s => (birthRotation s : Matrix2)) (X Complex.I) (birthPhaseS m 0) := by
      simpa using birthRotation_hasDerivAt_zero
    simpa using! hr.scomp 0 (birthPhaseS_hasDerivAt_zero m hm)
  have hi := matrix_hasDerivAt_conjTranspose hp
  have h := matrix_hasDerivAt_mul
    (matrix_hasDerivAt_mul hp (birthMeridian_hasDerivAt_zero m hm)) hi
  have hvel : (2 * Real.sin (birthPhaseAngle m 0)) = 1 / (m : ℝ) := by
    rw [sin_birthPhaseAngle_zero m hm]
    ring
  simpa [birthPartner, birthConjugatedMeridian, birthMeridian,
    birthRotation_meridian_velocity, hvel] using! h

theorem birthPartner_velocity_ne_zero (m : ℕ) (hm : 2 ≤ m) :
    ((1 / (m : ℝ)) • X (1 : ℂ) : Matrix2) ≠ 0 := by
  intro hz
  have he := congrArg (fun A : Matrix2 => (A 0 1).re) hz
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hn : (1 / (m : ℝ)) ≠ 0 := by positivity
  exact hn (by simpa [X, Complex.real_smul] using he)

end KnotHolonomy.Dots.Development.FlatCorrespondence
