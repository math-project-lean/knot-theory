import KnotHolonomy.Dots.Development.GaugeGeometry.Curvature

/-!
# Actual uniqueness for the accepted gauge-transformed parallel transport

The integrating factor is the inverse of an actual SU(2)-valued parallel
frame. Its derivative follows from conjugate transpose and the proved su(2)
range, with the same elementwise matrix norm. The final theorems classify all
differentiable matrix solutions along real plane paths and identify the
identity-initial solution with the existing gaugedTransport.
-/
noncomputable section
open scoped Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
namespace KnotHolonomy.Dots.Development.GaugeGeometry

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] boundaryPlaneAddCommGroup boundaryPlaneModule boundaryPlaneTopology

/-- The inverse of an actual SU(2) parallel frame has the differentiated
inverse equation. Its derivative is obtained from conjugate transpose. -/
theorem su2_parallelFrame_inverse_hasDerivAt (F : ℝ → SU2) {B : Matrix2} {t : ℝ}
    (hB : B ∈ su2)
    (hF : HasDerivAt (fun s => (F s : Matrix2)) (-(B * (F t : Matrix2))) t) :
    HasDerivAt (fun s => (((F s)⁻¹ : SU2) : Matrix2))
      (((F t)⁻¹ : SU2) * B) t := by
  have h := matrix_hasDerivAt_conjTranspose hF
  apply h.congr_deriv
  simp only [Matrix.conjTranspose_neg, Matrix.conjTranspose_mul, hB.1, mul_neg, neg_neg]
  rfl

/-- Multiplying an actual solution by the actual inverse parallel frame gives
zero derivative; both differential equations are explicit hypotheses. -/
theorem su2_parallelFrame_integratingFactor_hasDerivAt_zero
    (F : ℝ → SU2) {B dU : Matrix2} {U : ℝ → Matrix2} {t : ℝ}
    (hB : B ∈ su2)
    (hF : HasDerivAt (fun s => (F s : Matrix2)) (-(B * (F t : Matrix2))) t)
    (hU : HasDerivAt U dU t) (hODE : dU + B * U t = 0) :
    HasDerivAt (fun s => (((F s)⁻¹ : SU2) : Matrix2) * U s) 0 t := by
  have h := matrix_hasDerivAt_mul (su2_parallelFrame_inverse_hasDerivAt F hB hF) hU
  apply h.congr_deriv
  rw [eq_neg_of_add_eq_zero_left hODE]
  simp only [mul_assoc, mul_neg, add_neg_cancel]

/-- A genuine identity-normalized SU(2) parallel frame classifies every
actual differentiable matrix solution, with arbitrary initial matrix value. -/
theorem su2_parallelFrame_solution_formula
    (F : ℝ → SU2) (B : ℝ → Matrix2) (U : ℝ → Matrix2)
    (hB : ∀ t, B t ∈ su2)
    (hF : ∀ t, HasDerivAt (fun s => (F s : Matrix2)) (-(B t * (F t : Matrix2))) t)
    (hU : Differentiable ℝ U)
    (hODE : ∀ t, deriv U t + B t * U t = 0)
    (t₀ : ℝ) (hinit : F t₀ = 1) (t : ℝ) :
    U t = (F t : Matrix2) * U t₀ := by
  have hzero : ∀ s, HasDerivAt
      (fun r => (((F r)⁻¹ : SU2) : Matrix2) * U r) 0 s := fun s =>
    su2_parallelFrame_integratingFactor_hasDerivAt_zero F (hB s) (hF s)
      (hU s).hasDerivAt (hODE s)
  have hc : (((F t)⁻¹ : SU2) : Matrix2) * U t =
      (((F t₀)⁻¹ : SU2) : Matrix2) * U t₀ := by
    ext i j
    have hij : ∀ s, HasDerivAt
        (fun r => ((((F r)⁻¹ : SU2) : Matrix2) * U r) i j) (0 : ℂ) s :=
      fun s => hasDerivAt_pi.mp (hasDerivAt_pi.mp (hzero s) i) j
    exact is_const_of_deriv_eq_zero (fun s => (hij s).differentiableAt)
      (fun s => (hij s).deriv) t t₀
  have hi : (F t : Matrix2) * ((F t)⁻¹ : SU2) = 1 := by
    change ((F t * (F t)⁻¹ : SU2) : Matrix2) = 1
    simp
  have hmul := congrArg (fun M : Matrix2 => (F t : Matrix2) * M) hc
  simpa only [← mul_assoc, hi, one_mul, hinit, inv_one, Submonoid.coe_one, mul_one]
    using hmul

/-- Every differentiable solution of the actual transformed path ODE equals
existing gauged transport times its initial matrix. The gauge only needs
actual differentiability, not an additional assumed transport uniqueness. -/
theorem gaugedTransport_solution_formula (ω v : ℝ) (g : PeriodicGauge)
    (hg : Differentiable ℝ (gaugeMatrix g)) (γ : ℝ → Plane) (U : ℝ → Matrix2)
    (hγ : Differentiable ℝ γ) (hU : Differentiable ℝ U)
    (hODE : ∀ t, deriv U t + boundaryGaugeConnection ω v g (γ t) (deriv γ t) * U t = 0)
    (t₀ t : ℝ) :
    U t = (gaugedTransport ω v g (pathArrow γ t₀ t) : Matrix2) * U t₀ := by
  apply su2_parallelFrame_solution_formula
    (fun s => gaugedTransport ω v g (liftedArrow (γ t₀) (γ s)))
    (fun s => boundaryGaugeConnection ω v g (γ s) (deriv γ s)) U
    (fun s => boundaryGaugeConnection_mem_su2 ω v g (γ s) (deriv γ s) (hg (γ s)))
    (fun s => gaugedTransport_hasDerivAt_parallel ω v g (hg (γ s)) (hγ s).hasDerivAt (γ t₀))
    hU hODE t₀
  exact gaugedTransport_identity ω v g (γ t₀)

/-- The actual identity-initial solution is uniquely the already accepted
SU(2) gauged transport, among all differentiable complex matrix solutions. -/
theorem gaugedTransport_unique_solution (ω v : ℝ) (g : PeriodicGauge)
    (hg : Differentiable ℝ (gaugeMatrix g)) (γ : ℝ → Plane) (U : ℝ → Matrix2)
    (hγ : Differentiable ℝ γ) (hU : Differentiable ℝ U)
    (hODE : ∀ t, deriv U t + boundaryGaugeConnection ω v g (γ t) (deriv γ t) * U t = 0)
    (t₀ : ℝ) (hinit : U t₀ = 1) (t : ℝ) :
    U t = (gaugedTransport ω v g (pathArrow γ t₀ t) : Matrix2) := by
  simpa only [hinit, mul_one] using
    gaugedTransport_solution_formula ω v g hg γ U hγ hU hODE t₀ t

end KnotHolonomy.Dots.Development.GaugeGeometry
