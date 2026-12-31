import KnotHolonomy.Dots.Development.BoundaryTransport.Gauge
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Differentiable periodic gauge covariance of the actual boundary-plane transport

All matrix derivatives in this file use the **elementwise** norm, exactly as in
`SU2BoundaryPlane`. Matrix multiplication is differentiated entrywise; no
operator-norm derivative is silently substituted. The input is an actual
periodic SU(2)-valued map, with differentiability/smoothness assumptions on its
matrix entries. The endpoint convention is `g(q) U(p,q) g(p)⁻¹`, hence the
connection term is `g A g⁻¹ - (dg) g⁻¹`.

This is a boundary-local adapter for the existing constant plane connection,
not a general connection model or a smooth quotient-bundle construction.
-/
noncomputable section
open scoped Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
namespace KnotHolonomy.Dots.Development.BoundaryTransport

-- Pin the norm-induced algebra/topology projections explicitly: generic
-- Fréchet calculus lemmas quantify over these projections, whereas bare
-- concrete `fderiv` may otherwise select the matrix/product base instances.
local instance boundaryMatrixAddCommGroup : AddCommGroup Matrix2 := Matrix.normedAddCommGroup.toAddCommGroup
local instance boundaryMatrixModule : Module ℝ Matrix2 := (Matrix.normedSpace (R := ℝ)).toModule
local instance boundaryMatrixTopology : TopologicalSpace Matrix2 :=
  (Matrix.normedAddCommGroup : NormedAddCommGroup Matrix2).toUniformSpace.toTopologicalSpace
local instance boundaryPlaneAddCommGroup : AddCommGroup Plane := (inferInstance : NormedAddCommGroup Plane).toAddCommGroup
local instance boundaryPlaneModule : Module ℝ Plane := (inferInstance : NormedSpace ℝ Plane).toModule
local instance boundaryPlaneTopology : TopologicalSpace Plane :=
  (inferInstance : NormedAddCommGroup Plane).toUniformSpace.toTopologicalSpace

/-- The matrix-valued function underlying the already defined periodic gauge. -/
def gaugeMatrix (g : PeriodicGauge) (p : Plane) : Matrix2 := g.val p

/-- The inverse is taken in the actual SU(2) group, not as a partial matrix inverse. -/
def gaugeInverseMatrix (g : PeriodicGauge) (p : Plane) : Matrix2 := ((g.val p)⁻¹ : SU2)

@[simp] theorem gaugeMatrix_mul_inverse (g : PeriodicGauge) (p : Plane) :
    gaugeMatrix g p * gaugeInverseMatrix g p = 1 := by
  change ((g.val p * (g.val p)⁻¹ : SU2) : Matrix2) = _
  simp

@[simp] theorem gaugeInverseMatrix_mul (g : PeriodicGauge) (p : Plane) :
    gaugeInverseMatrix g p * gaugeMatrix g p = 1 := by
  change (((g.val p)⁻¹ * g.val p : SU2) : Matrix2) = _
  simp

@[simp] theorem gaugeMatrix_deck (g : PeriodicGauge) (p : Plane) (k : ℤ × ℤ) :
    gaugeMatrix g (p + deckEmbedding k) = gaugeMatrix g p := by
  simp only [gaugeMatrix, g.property]

@[simp] theorem gaugeInverseMatrix_deck (g : PeriodicGauge) (p : Plane) (k : ℤ × ℤ) :
    gaugeInverseMatrix g (p + deckEmbedding k) = gaugeInverseMatrix g p := by
  simp only [gaugeInverseMatrix, g.property]

/-- Periodicity of the actual Fréchet derivative follows from translation;
it is not included as an assumption on the gauge. -/
theorem gaugeMatrix_fderiv_deck (g : PeriodicGauge) (p : Plane) (k : ℤ × ℤ) :
    fderiv ℝ (gaugeMatrix g) (p + deckEmbedding k) = fderiv ℝ (gaugeMatrix g) p := by
  rw [← fderiv_comp_add_right (𝕜 := ℝ) (f := gaugeMatrix g) (x := p) (deckEmbedding k)]
  simp only [gaugeMatrix_deck]

/-- Matrix product rule in the frozen elementwise matrix norm. -/
theorem matrix_hasDerivAt_mul {f h : ℝ → Matrix2} {df dh : Matrix2} {t : ℝ}
    (hf : HasDerivAt f df t) (hh : HasDerivAt h dh t) :
    HasDerivAt (fun s => f s * h s) (df * h t + f t * dh) t := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  have h0 := (hasDerivAt_pi.mp (hasDerivAt_pi.mp hf i) 0).mul
    (hasDerivAt_pi.mp (hasDerivAt_pi.mp hh 0) j)
  have h1 := (hasDerivAt_pi.mp (hasDerivAt_pi.mp hf i) 1).mul
    (hasDerivAt_pi.mp (hasDerivAt_pi.mp hh 1) j)
  convert h0.add h1 using 1
  · funext s
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Pi.add_apply, Pi.mul_apply]
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply]
    ring

/-- Pointwise evaluation of the gauge-transformed *existing* plane connection.
The derivative is computed from the actual gauge function. -/
def boundaryGaugeConnection (ω v : ℝ) (g : PeriodicGauge) (p w : Plane) : Matrix2 :=
  gaugeMatrix g p * constantConnection ω v w * gaugeInverseMatrix g p -
    fderiv ℝ (gaugeMatrix g) p w * gaugeInverseMatrix g p

/-- The transformed coefficients are periodic, including their derivative term. -/
theorem boundaryGaugeConnection_deck (ω v : ℝ) (g : PeriodicGauge)
    (p w : Plane) (k : ℤ × ℤ) :
    boundaryGaugeConnection ω v g (p + deckEmbedding k) w =
      boundaryGaugeConnection ω v g p w := by
  simp only [boundaryGaugeConnection, gaugeMatrix_deck, gaugeInverseMatrix_deck,
    gaugeMatrix_fderiv_deck]

/-- The elementary noncommutative cancellation behind ODE covariance. -/
theorem boundaryGaugeConnection_cancel (ω v : ℝ) (g : PeriodicGauge)
    (p w : Plane) (U dU C : Matrix2)
    (hODE : dU + constantConnection ω v w * U = 0) :
    (fderiv ℝ (gaugeMatrix g) p w * U + gaugeMatrix g p * dU) * C +
      boundaryGaugeConnection ω v g p w * (gaugeMatrix g p * U * C) = 0 := by
  have hd : dU = -(constantConnection ω v w * U) := eq_neg_of_add_eq_zero_left hODE
  rw [hd, boundaryGaugeConnection]
  have hi := gaugeInverseMatrix_mul g p
  have hcancel : gaugeInverseMatrix g p * (gaugeMatrix g p * (U * C)) = U * C := by
    rw [← mul_assoc, hi, one_mul]
  simp only [sub_mul, mul_assoc, hcancel]
  noncomm_ring

/-- Differential covariance for every actual differentiable matrix solution
along a supplied differentiable real plane path. -/
theorem boundaryGauge_hasDerivAt_parallel (ω v : ℝ) (g : PeriodicGauge)
    {γ : ℝ → Plane} {dγ : Plane} {U : ℝ → Matrix2} {dU : Matrix2} {t : ℝ}
    (hg : DifferentiableAt ℝ (gaugeMatrix g) (γ t))
    (hγ : HasDerivAt γ dγ t) (hU : HasDerivAt U dU t)
    (hODE : dU + constantConnection ω v dγ * U t = 0) (C : Matrix2) :
    HasDerivAt (fun s => gaugeMatrix g (γ s) * U s * C)
      (-(boundaryGaugeConnection ω v g (γ t) dγ *
        (gaugeMatrix g (γ t) * U t * C))) t := by
  have hG := hg.hasFDerivAt.comp_hasDerivAt t hγ
  have hprod := matrix_hasDerivAt_mul (matrix_hasDerivAt_mul hG hU)
    (hasDerivAt_const t C)
  have hc := boundaryGaugeConnection_cancel ω v g (γ t) dγ (U t) dU C hODE
  apply hprod.congr_deriv
  simpa only [mul_zero, add_zero, Function.comp_apply] using eq_neg_of_add_eq_zero_left hc

/-- The coefficient evaluation really is a continuous-linear one-form in its
plane tangent variable; finite dimensionality supplies continuity. -/
def boundaryGaugeConnectionForm (ω v : ℝ) (g : PeriodicGauge) (p : Plane) :
    Plane →L[ℝ] Matrix2 := LinearMap.toContinuousLinearMap {
  toFun := boundaryGaugeConnection ω v g p
  map_add' := by
    intro u w
    simp only [boundaryGaugeConnection, map_add, mul_add, add_mul]
    abel
  map_smul' := by
    intro r w
    simp only [boundaryGaugeConnection, map_smul, Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc, smul_sub, RingHom.id_apply] }

@[simp] theorem boundaryGaugeConnectionForm_apply (ω v : ℝ) (g : PeriodicGauge)
    (p w : Plane) :
    boundaryGaugeConnectionForm ω v g p w = boundaryGaugeConnection ω v g p w := rfl

theorem boundaryGaugeConnectionForm_deck (ω v : ℝ) (g : PeriodicGauge)
    (p : Plane) (k : ℤ × ℤ) :
    boundaryGaugeConnectionForm ω v g (p + deckEmbedding k) =
      boundaryGaugeConnectionForm ω v g p := by
  apply ContinuousLinearMap.ext
  intro w
  exact boundaryGaugeConnection_deck ω v g p w k

/-- The already accepted SU(2) endpoint action is the actual matrix product
used by the differential covariance theorem. -/
theorem gaugedTransport_matrix (ω v : ℝ) (g : PeriodicGauge) (p q : Plane) :
    (gaugedTransport ω v g (liftedArrow p q) : Matrix2) =
      gaugeMatrix g q * (normalizedTransport ω v p q : Matrix2) *
        gaugeInverseMatrix g p := rfl

/-- Actual derivative of the existing explicit normalized solution, in negative
connection form, requiring a path derivative only at the point. -/
theorem normalizedTransport_hasDerivAt_parallel (ω v : ℝ)
    {γ : ℝ → Plane} {dγ : Plane} {t : ℝ} (hγ : HasDerivAt γ dγ t) (p : Plane) :
    HasDerivAt (fun s => (normalizedTransport ω v p (γ s) : Matrix2))
      (-(constantConnection ω v dγ * (normalizedTransport ω v p (γ t) : Matrix2))) t := by
  have h := hasDerivAt_planeTransport_path ω v (hγ.sub_const p)
  apply h.congr_deriv
  simp only [constantConnection_apply, neg_smul, neg_mul, neg_neg,
    Algebra.smul_mul_assoc]
  rfl

/-- The derivative of the accepted gauged endpoint transport is computed from
its actual smooth gauge matrix and the explicit frozen transport solution. -/
theorem gaugedTransport_hasDerivAt_parallel (ω v : ℝ) (g : PeriodicGauge)
    {γ : ℝ → Plane} {dγ : Plane} {t : ℝ}
    (hg : DifferentiableAt ℝ (gaugeMatrix g) (γ t))
    (hγ : HasDerivAt γ dγ t) (p : Plane) :
    HasDerivAt (fun s => (gaugedTransport ω v g (liftedArrow p (γ s)) : Matrix2))
      (-(boundaryGaugeConnection ω v g (γ t) dγ *
        (gaugedTransport ω v g (liftedArrow p (γ t)) : Matrix2))) t := by
  simp only [gaugedTransport_matrix]
  exact boundaryGauge_hasDerivAt_parallel ω v g hg hγ
    (normalizedTransport_hasDerivAt_parallel ω v hγ p)
    (by simp) (gaugeInverseMatrix g p)

/-- Genuine parallel ODE for the already descended gauged transport along any
supplied differentiable lift. No ODE conclusion is assumed in the gauge data. -/
theorem gaugedTransport_path_parallel_equation (ω v : ℝ) (g : PeriodicGauge)
    (hg : Differentiable ℝ (gaugeMatrix g)) (γ : ℝ → Plane)
    (hγ : Differentiable ℝ γ) (t₀ t : ℝ) :
    deriv (fun s => (gaugedTransport ω v g (pathArrow γ t₀ s) : Matrix2)) t +
      boundaryGaugeConnection ω v g (γ t) (deriv γ t) *
        (gaugedTransport ω v g (pathArrow γ t₀ t) : Matrix2) = 0 := by
  change deriv (fun s => (gaugedTransport ω v g (liftedArrow (γ t₀) (γ s)) : Matrix2)) t +
    boundaryGaugeConnection ω v g (γ t) (deriv γ t) *
      (gaugedTransport ω v g (liftedArrow (γ t₀) (γ t)) : Matrix2) = 0
  rw [(gaugedTransport_hasDerivAt_parallel ω v g (hg (γ t))
    (hγ t).hasDerivAt (γ t₀)).deriv]
  exact neg_add_cancel _

/-- Smoothness of matrix multiplication in the same elementwise convention. -/
theorem matrix_contDiff_mul {f h : Plane → Matrix2} {n : WithTop ℕ∞}
    (hf : ContDiff ℝ n f) (hh : ContDiff ℝ n h) :
    ContDiff ℝ n (fun p => f p * h p) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  have h0 := ((contDiff_pi.mp (contDiff_pi.mp hf i)) 0).mul
    ((contDiff_pi.mp (contDiff_pi.mp hh 0)) j)
  have h1 := ((contDiff_pi.mp (contDiff_pi.mp hf i)) 1).mul
    ((contDiff_pi.mp (contDiff_pi.mp hh 1)) j)
  simpa only [Matrix.mul_apply, Fin.sum_univ_two, Pi.add_apply, Pi.mul_apply] using h0.add h1

/-- For actual SU(2) matrices inverse is conjugate transpose, hence smoothness
of the inverse follows from smoothness of the given gauge. -/
theorem gaugeInverseMatrix_contDiff (g : PeriodicGauge) {n : WithTop ℕ∞}
    (hg : ContDiff ℝ n (gaugeMatrix g)) : ContDiff ℝ n (gaugeInverseMatrix g) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  exact Complex.conjCLE.contDiff.comp ((contDiff_pi.mp (contDiff_pi.mp hg j)) i)

/-- Under a genuine C∞ assumption on the gauge, every transformed connection
coefficient is C∞. Only the actual matrix map's regularity is an assumption. -/
theorem boundaryGaugeConnection_contDiff (ω v : ℝ) (g : PeriodicGauge)
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (gaugeMatrix g)) (w : Plane) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p => boundaryGaugeConnection ω v g p w) := by
  have hi := gaugeInverseMatrix_contDiff g hg
  have hd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p => fderiv ℝ (gaugeMatrix g) p w) := by
    exact (hg.contDiff_fderiv_apply (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)).comp (contDiff_id.prodMk contDiff_const)
  exact (matrix_contDiff_mul (matrix_contDiff_mul hg contDiff_const) hi).sub
    (matrix_contDiff_mul hd hi)

/-- The actual gauged endpoint transport is smooth in its terminal plane point. -/
theorem gaugedTransport_contDiff (ω v : ℝ) (g : PeriodicGauge)
    {n : WithTop ℕ∞} (hg : ContDiff ℝ n (gaugeMatrix g)) (p : Plane) :
    ContDiff ℝ n (fun q => (gaugedTransport ω v g (liftedArrow p q) : Matrix2)) := by
  simp only [gaugedTransport_matrix]
  apply matrix_contDiff_mul _ contDiff_const
  apply matrix_contDiff_mul hg
  exact ((planeTransportMatrix_contDiff ω v).of_le (by simp)).comp
    (contDiff_id.sub contDiff_const)

/-- Simultaneous deck shifts preserve the actual gauged endpoint solution. -/
theorem gaugedTransport_deck (ω v : ℝ) (g : PeriodicGauge) (p q : Plane)
    (k : ℤ × ℤ) :
    gaugedTransport ω v g (liftedArrow (p + deckEmbedding k) (q + deckEmbedding k)) =
      gaugedTransport ω v g (liftedArrow p q) := by
  rw [liftedArrow_deck]

/-- Smooth periodic matrix gauges satisfy the actual ODE; differentiability
is derived from the C∞ assumption, not separately postulated. -/
theorem smooth_gaugedTransport_path_parallel_equation (ω v : ℝ) (g : PeriodicGauge)
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (gaugeMatrix g))
    (γ : ℝ → Plane) (hγ : Differentiable ℝ γ) (t₀ t : ℝ) :
    deriv (fun s => (gaugedTransport ω v g (pathArrow γ t₀ s) : Matrix2)) t +
      boundaryGaugeConnection ω v g (γ t) (deriv γ t) *
        (gaugedTransport ω v g (pathArrow γ t₀ t) : Matrix2) = 0 :=
  gaugedTransport_path_parallel_equation ω v g (hg.differentiable (by simp)) γ hγ t₀ t

end KnotHolonomy.Dots.Development.BoundaryTransport
