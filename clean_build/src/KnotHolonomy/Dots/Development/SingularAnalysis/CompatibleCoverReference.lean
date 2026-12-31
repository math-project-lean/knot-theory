import KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCoverGaugeDerivative
import KnotHolonomy.Dots.Development.SingularAnalysis.NormalConeNativeExterior
import KnotHolonomy.Dots.Development.GaugeGeometry.ManifoldGauge

/-! The genuine full-SU2 gauge transformation of the pulled-back original
normal reference. The auxiliary holonomy is arbitrary real on the same cover;
the exact inverse-radius residual is retained until compatibility is imposed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold Matrix Matrix.Norms.Elementwise
namespace KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Family KnotHolonomy.Family.SU2Characters
open ReferenceConnection NormalCone FlatCorrespondence BoundaryTransport
open SU2HilbertTrace GaugeGeometry ManifoldConnections
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

/-- Every actual diagonal full-SU2 matrix centralizes the unchanged original H. -/
theorem circleDiagonal_commutes_H (c : Circle) :
    (circleDiagonal c : Matrix2) * H = H * (circleDiagonal c : Matrix2) := by
  rw [circleDiagonal_coe]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [H, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

theorem killingGauge_conjugates_H (ell : ℕ) (z : E2) :
    (killingGauge ell z : Matrix2) * H * (((killingGauge ell z)⁻¹ : SU2) : Matrix2) = H := by
  have hc : (killingGauge ell z : Matrix2) * H = H * (killingGauge ell z : Matrix2) :=
    circleDiagonal_commutes_H _
  rw [hc, mul_assoc]
  have hi : (killingGauge ell z : Matrix2) * (((killingGauge ell z)⁻¹ : SU2) : Matrix2) = 1 := by
    change ((killingGauge ell z * (killingGauge ell z)⁻¹ : SU2) : Matrix2) = 1
    simp
  rw [hi, mul_one]

/-- The true right logarithmic derivative, with the negative integer phase sign. -/
theorem killingGauge_logDerivative (ell : ℕ) {z : E2} (hz : z ≠ 0) (u : E2) :
    fderiv ℝ (fun w => (killingGauge ell w : Matrix2)) z u *
        (((killingGauge ell z)⁻¹ : SU2) : Matrix2) =
      (-(ell : ℝ) * thetaForm z u) • H := by
  rw [killingGauge_fderiv ell hz u, Matrix.smul_mul, mul_assoc]
  have hi : (killingGauge ell z : Matrix2) * (((killingGauge ell z)⁻¹ : SU2) : Matrix2) = 1 := by
    change ((killingGauge ell z * (killingGauge ell z)⁻¹ : SU2) : Matrix2) = 1
    simp
  rw [hi, mul_one]

/-- Pullback of the already defined actual Hilbert-su2 normal reference, in its original matrix realization. -/
def coveredReference (n : ℕ) (omega : ℝ) : TangentMatrixForm 𝓘(ℝ, E2) (M := E2) := fun z =>
  (toMatrix.comp (referenceNormal omega (coverMap n z))).comp (fderiv ℝ (coverMap n) z)

/-- The true angle map multiplies the original coefficient by its integer degree. -/
theorem coveredReference_apply (n : ℕ) (omega : ℝ) {z : E2} (hz : z ≠ 0) (u : E2) :
    coveredReference n omega z u = (-(n : ℝ) * omega * thetaForm z u) • H := by
  change toMatrix (referenceNormal omega (coverMap n z) (fderiv ℝ (coverMap n) z u)) = _
  rw [referenceNormal_matrix]
  change thetaForm (coverMap n z) (fderiv ℝ (coverMap n) z u) • (-omega • H) = _
  rw [coverMap_thetaForm n hz, smul_smul]
  congr 1
  ring

/-- Actual gauge-transformed native tangent form at every arbitrary real auxiliary holonomy. -/
theorem killedReference_residual (n ell : ℕ) (omega : ℝ) {z : E2} (hz : z ≠ 0) (u : E2) :
    manifoldGaugeTransform 𝓘(ℝ, E2) (coveredReference n omega) (killingGauge ell) z u =
      toMatrix (referenceNormal ((n : ℝ) * omega - (ell : ℝ)) z u) := by
  rw [manifoldGaugeTransform_apply, coveredReference_apply n omega hz u, mvfderiv_eq_fderiv]
  change (killingGauge ell z : Matrix2) * ((-(n : ℝ) * omega * thetaForm z u) • H) *
      (((killingGauge ell z)⁻¹ : SU2) : Matrix2) -
      fderiv ℝ (fun w => (killingGauge ell w : Matrix2)) z u *
        (((killingGauge ell z)⁻¹ : SU2) : Matrix2) = _
  rw [Matrix.mul_smul, Matrix.smul_mul, killingGauge_conjugates_H,
    killingGauge_logDerivative ell hz u, referenceNormal_matrix]
  change (-(n : ℝ) * omega * thetaForm z u) • H - (-(ell : ℝ) * thetaForm z u) • H =
    thetaForm z u • (-((n : ℝ) * omega - (ell : ℝ)) • H)
  rw [← sub_smul, smul_smul]
  congr 1
  ring

/-- At the fixed compatible target the actual pulled-back reference connection is killed. -/
theorem killedReference_eq_zero (n ell : ℕ) (q : ℝ) (hcompat : (n : ℝ) * q = (ell : ℝ))
    {z : E2} (hz : z ≠ 0) :
    manifoldGaugeTransform 𝓘(ℝ, E2) (coveredReference n q) (killingGauge ell) z = 0 := by
  apply ContinuousLinearMap.ext
  intro u
  rw [killedReference_residual n ell q hz u, hcompat, sub_self]
  have he : referenceNormal 0 z u = 0 := by simp [referenceNormal]
  rw [he, map_zero, zero_apply]

/-- The actual residual remains an inverse-radius principal coefficient for auxiliary real holonomy. -/
theorem killedReference_angular (n ell : ℕ) (omega : ℝ) {z : E2} (hz : z ≠ 0) :
    manifoldGaugeTransform 𝓘(ℝ, E2) (coveredReference n omega) (killingGauge ell) z (angularUnit z) =
      (-(((n : ℝ) * omega - (ell : ℝ)) / ‖z‖)) • H := by
  rw [killedReference_residual n ell omega hz]
  rw [← show coneAngularUnit 1 z = angularUnit z by simp [coneAngularUnit]]
  rw [referenceNormal_angular _ 1 hz, map_smul, SU2SingularModel.hilbertGenerator_matrix, one_mul]

/-- Auxiliary real holonomies stay on this same fixed cover, with their exact residual relative to q. -/
theorem killedReference_auxiliary (n ell : ℕ) (q omega : ℝ)
    (hcompat : (n : ℝ) * q = (ell : ℝ)) {z : E2} (hz : z ≠ 0) (u : E2) :
    manifoldGaugeTransform 𝓘(ℝ, E2) (coveredReference n omega) (killingGauge ell) z u =
      toMatrix (referenceNormal ((n : ℝ) * (omega-q)) z u) := by
  rw [killedReference_residual n ell omega hz u]
  have he : (n : ℝ) * omega - (ell : ℝ) = (n : ℝ) * (omega-q) := by
    rw [← hcompat]
    ring
  rw [he]

/-- Positive compatible rational targets give a genuine positive integer full-SU2 charge. -/
theorem compatible_nat_charge {n : ℕ} {q : ℝ} (hn : 0 < n) (hq : 0 < q)
    (hcompat : ∃ ell : ℤ, (n : ℝ) * q = (ell : ℝ)) :
    ∃ ell : ℕ, 0 < ell ∧ (n : ℝ) * q = (ell : ℝ) := by
  obtain ⟨ell, he⟩ := hcompat
  have hp : (0 : ℝ) < ell := by rw [← he]; exact mul_pos (by exact_mod_cast hn) hq
  have hi : (0 : ℤ) < ell := by exact_mod_cast hp
  refine ⟨ell.toNat, by omega, ?_⟩
  have hc : (ell.toNat : ℤ) = ell := Int.toNat_of_nonneg hi.le
  calc
    (n : ℝ) * q = (ell : ℝ) := he
    _ = (ell.toNat : ℝ) := by exact_mod_cast hc.symm

/-- The compatible cone arithmetic supplies an actual full-SU2 gauge killing the reference off-axis. -/
theorem exists_compatible_killingGauge {n : ℕ} {q : ℝ} (hn : 0 < n) (hq : 0 < q)
    (hcompat : ∃ ell : ℤ, (n : ℝ) * q = (ell : ℝ)) :
    ∃ ell : ℕ, 0 < ell ∧ (n : ℝ) * q = (ell : ℝ) ∧
      ∀ z : E2, z ≠ 0 → manifoldGaugeTransform 𝓘(ℝ, E2)
        (coveredReference n q) (killingGauge ell) z = 0 := by
  obtain ⟨ell, hp, he⟩ := compatible_nat_charge hn hq hcompat
  exact ⟨ell, hp, he, fun _ hz => killedReference_eq_zero n ell q he hz⟩

end KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
