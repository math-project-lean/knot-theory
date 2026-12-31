import KnotHolonomy.Dots.Development.MatrixNormBridge.Basic
import KnotHolonomy.Analysis.SU2BoundaryPlane
import KnotHolonomy.Analysis.ChernSimonsLocalVariation

/-!
# Specialization to the frozen angular/plane connection and actual local CS calculus

All untagged matrix calculus statements in this file explicitly select
`Matrix.Norms.Operator`, as does `ChernSimonsLocalVariation`. Existing elementwise
calculus results are first assigned to the elementwise tag and then composed with
the proved continuous-linear identity. No matrix-norm instance is identified with
another one. No extension of the plane connection to a knot exterior is asserted.
-/

noncomputable section
open scoped Matrix Matrix.Norms.Operator

namespace KnotHolonomy.Dots.Development.MatrixNormBridge

open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane

/-- The original angular generator has operator norm one. -/
theorem operator_norm_H : ‖asOperator H‖ = 1 := by
  rw [operator_norm_formula]
  simp [OperatorMatrix.toMatrix, asOperator, H]

/-- The original offdiagonal map has its original scalar norm also in the operator norm. -/
theorem operator_norm_X (z : ℂ) : ‖asOperator (X z)‖ = ‖z‖ := by
  rw [operator_norm_formula]
  simp [OperatorMatrix.toMatrix, asOperator, X]

/-- The two real/complex coordinates have the sum norm in the CS convention. -/
theorem operator_norm_coordinateMatrix (p : ℝ × ℂ) :
    ‖asOperator (coordinateMatrix p)‖ = ‖p.1‖ + ‖p.2‖ := by
  rw [operator_norm_formula]
  simp [OperatorMatrix.toMatrix, asOperator, coordinateMatrix, add_comm]

/-- The same unchanged coordinates have the max norm in the angular convention. -/
theorem elementwise_norm_coordinateMatrix (p : ℝ × ℂ) :
    ‖asElementwise (coordinateMatrix p)‖ = max ‖p.1‖ ‖p.2‖ := by
  rw [elementwise_norm_formula]
  simp [ElementwiseMatrix.toMatrix, asElementwise, coordinateMatrix, max_comm]

/-- A concrete original su(2) matrix witnesses that the two norms are different;
the factor 2 in the bound is attained. -/
theorem coordinateMatrix_norms_differ :
    ‖asElementwise (coordinateMatrix (1, 1))‖ = 1 ∧
      ‖asOperator (coordinateMatrix (1, 1))‖ = 2 := by
  rw [elementwise_norm_coordinateMatrix, operator_norm_coordinateMatrix]
  norm_num

/-- Actual smoothness of the frozen transport, with its original elementwise norm explicitly tagged. -/
theorem planeTransportMatrix_contDiff_elementwise (ω v : ℝ) :
    ContDiff ℝ ⊤ (fun p : Plane => asElementwise (planeTransportMatrix ω v p)) :=
  planeTransportMatrix_contDiff ω v

/-- Actual smoothness of exactly the frozen transport with the local-CS operator norm. -/
theorem planeTransportMatrix_contDiff_operator (ω v : ℝ) :
    ContDiff ℝ ⊤ (planeTransportMatrix ω v) := by
  have h := (contDiff_operator_iff).mpr (planeTransportMatrix_contDiff_elementwise ω v)
  exact h

/-- Transfer of the actual frozen offdiagonal derivative into the local-CS matrix norm. -/
theorem hasDerivAt_X_operator {z : ℝ → ℂ} {dz : ℂ} {t : ℝ} (hz : HasDerivAt z dz t) :
    HasDerivAt (fun s : ℝ => X (z s)) (X dz) t := by
  have he : HasDerivAt (fun s : ℝ => asElementwise (X (z s))) (asElementwise (X dz)) t :=
    hasDerivAt_X hz
  exact hasDerivAt_operator he

/-- Transfer of the actual path derivative of the frozen plane transport. -/
theorem hasDerivAt_planeTransport_path_operator (ω v : ℝ)
    {γ : ℝ → Plane} {dγ : Plane} {t : ℝ} (hγ : HasDerivAt γ dγ t) :
    HasDerivAt (fun s : ℝ => planeTransportMatrix ω v (γ s))
      (phaseFunctional ω v dγ • (H * planeTransportMatrix ω v (γ t))) t := by
  have he : HasDerivAt (fun s : ℝ => asElementwise (planeTransportMatrix ω v (γ s)))
      (asElementwise (phaseFunctional ω v dγ • (H * planeTransportMatrix ω v (γ t)))) t :=
    hasDerivAt_planeTransport_path ω v hγ
  exact hasDerivAt_operator he

/-- The original plane one-form, carried through the bounded identity to the CS matrix norm. -/
def constantConnectionOperator (ω v : ℝ) : Plane →L[ℝ] Matrix2 := by
  let elem : Plane →L[ℝ] ElementwiseMatrix := constantConnection ω v
  exact toOperatorCLM.comp elem

/-- The bridge changes no connection coefficient. -/
@[simp] theorem constantConnectionOperator_apply (ω v : ℝ) (w : Plane) :
    constantConnectionOperator ω v w = constantConnection ω v w := rfl

/-- The exact negative-connection parallel equation now uses operator-norm differentiation. -/
theorem planeTransport_path_parallel_equation_operator (ω v : ℝ)
    {γ : ℝ → Plane} {dγ : Plane} {t : ℝ} (hγ : HasDerivAt γ dγ t) :
    deriv (fun s : ℝ => planeTransportMatrix ω v (γ s)) t +
      constantConnectionOperator ω v dγ * planeTransportMatrix ω v (γ t) = 0 := by
  have hd : deriv (fun s : ℝ => planeTransportMatrix ω v (γ s)) t =
      phaseFunctional ω v dγ • (H * planeTransportMatrix ω v (γ t)) :=
    (hasDerivAt_planeTransport_path_operator ω v hγ).deriv
  calc
    _ = phaseFunctional ω v dγ • (H * planeTransportMatrix ω v (γ t)) +
        constantConnectionOperator ω v dγ * planeTransportMatrix ω v (γ t) :=
      congrArg (fun M : Matrix2 => M +
        constantConnectionOperator ω v dγ * planeTransportMatrix ω v (γ t)) hd
    _ = 0 := by
      rw [constantConnectionOperator_apply, constantConnection_apply,
        Algebra.smul_mul_assoc, neg_smul]
      simp

open KnotHolonomy.Analysis.ChernSimonsJet
open KnotHolonomy.Analysis.ChernSimonsLocalVariation

/-- A connection coefficient smooth in the angular/plane matrix norm is smooth in the
exact norm used by the existing CS derivative theorem. -/
theorem localCS_contDiff_of_elementwise {n : WithTop ℕ∞} (f : Spacetime → CMatrix)
    (hf : ContDiff ℝ n (fun p => asElementwise (f p))) : ContDiff ℝ n f := by
  have h := (contDiff_operator_iff).mpr hf
  exact h

/-- The actual local-CS directional derivative has exactly the entries obtained using
an elementwise matrix derivative. This equality also respects Lean's totalized derivative. -/
theorem localCS_directionalDerivative_eq_elementwise (f : Spacetime → CMatrix)
    (d p : Spacetime) :
    directionalDerivative f d p =
      (fderiv ℝ (fun q => asElementwise (f q)) p d).toMatrix := by
  exact fderiv_operator_entries (fun q => asElementwise (f q)) p d

/-- The existing local CS variation theorem genuinely accepts elementwise C² coefficients
through the proved bridge. The conclusion is the frozen CS density, curvature, and divergence. -/
theorem localCS_variation_of_elementwise (A : Connection) (p : Spacetime)
    (hA : ∀ i, ContDiff ℝ 2 (fun q => asElementwise (A i q))) :
    directionalDerivative (csDensity A) timeDirection p =
      2 * cyclicSum (fun i j k => Matrix.trace (timeJet A p i *
        KnotHolonomy.Analysis.ChernSimonsLocalVariation.curvature A j k p)) -
        currentDivergence A p :=
  csDensity_variation A p (fun i => localCS_contDiff_of_elementwise (A i) (hA i))

end KnotHolonomy.Dots.Development.MatrixNormBridge
