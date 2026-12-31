import KnotHolonomy.Dots.Development.GaugeGeometry.LieAlgebra
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# Genuine curvature of the accepted gauged boundary-plane connection

The curvature below is the actual antisymmetrized Fréchet derivative of the
accepted CLM-valued connection field, plus its matrix commutator. Its vanishing
is derived from the existing smooth SU(2) parallel frame and symmetry of second
Fréchet derivatives, in the frozen elementwise norm. There is no assumed
flatness field and no claim of a smooth torus or exterior bundle construction.
-/
noncomputable section
open scoped Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
namespace KnotHolonomy.Dots.Development.GaugeGeometry

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] boundaryPlaneAddCommGroup boundaryPlaneModule boundaryPlaneTopology

/-- The real affine line has its actual given tangent vector. -/
theorem affineLine_hasDerivAt (p w : Plane) :
    HasDerivAt (fun s : ℝ => p + s • w) w 0 := by
  simpa only [boundaryPlaneAddCommGroup, boundaryPlaneModule, boundaryPlaneTopology,
    one_smul, id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add p

/-- Directional matrix differentiation is the actual real curve derivative. -/
theorem matrix_hasDerivAt_affineLine {f : Plane → Matrix2} {p w : Plane}
    (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun s : ℝ => f (p + s • w)) (fderiv ℝ f p w) 0 := by
  have hf0 : HasFDerivAt f (fderiv ℝ f p) (p + (0 : ℝ) • w) := by
    simpa only [zero_smul, add_zero] using hf.hasFDerivAt
  simpa only [boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology,
    Function.comp_def] using hf0.comp_hasDerivAt 0 (affineLine_hasDerivAt p w)

/-- Differentiate evaluation of the actual CLM field, keeping both tangent
slots visible. This does not replace the field derivative by a formal symbol. -/
theorem form_coefficient_hasDerivAt_affineLine (B : Plane → Plane →L[ℝ] Matrix2)
    {p u w : Plane} (hB : DifferentiableAt ℝ B p) :
    HasDerivAt (fun s : ℝ => B (p + s • u) w) ((fderiv ℝ B p u) w) 0 := by
  have heval := hB.hasFDerivAt.clm_apply (hasFDerivAt_const w p)
  have heval' : HasFDerivAt (fun q => B q w) ((fderiv ℝ B p).flip w) p := by
    simpa only [ContinuousLinearMap.comp_zero, zero_add] using heval
  have hl := matrix_hasDerivAt_affineLine (w := u) heval'.differentiableAt
  simpa only [heval'.fderiv, ContinuousLinearMap.flip_apply] using hl

/-- The existing actual gauged transport has the required full directional
parallel-frame equation, obtained from its already proved path ODE. -/
theorem gaugedTransport_fderiv_parallel (ω v : ℝ) (g : PeriodicGauge)
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (gaugeMatrix g)) (p₀ p w : Plane) :
    fderiv ℝ (fun q => (gaugedTransport ω v g (liftedArrow p₀ q) : Matrix2)) p w =
      -(boundaryGaugeConnectionForm ω v g p w *
        (gaugedTransport ω v g (liftedArrow p₀ p) : Matrix2)) := by
  have hf := (gaugedTransport_contDiff ω v g hg p₀).differentiable (by simp)
  have hd := matrix_hasDerivAt_affineLine (w := w) (hf p)
  have hgp : DifferentiableAt ℝ (gaugeMatrix g) (p + (0 : ℝ) • w) := by
    simpa only [zero_smul, add_zero] using (hg.differentiable (by simp)) p
  have hp := gaugedTransport_hasDerivAt_parallel ω v g
    (γ := fun s : ℝ => p + s • w) (dγ := w) (t := 0) hgp (affineLine_hasDerivAt p w) p₀
  have h := hd.unique hp
  simpa only [zero_smul, add_zero, boundaryGaugeConnectionForm_apply] using h

/-- A genuine C∞ SU(2) parallel frame forces the actual curvature of a
C¹ matrix one-form field to vanish. The displayed differential equation is
an explicit input of this general theorem; the boundary application below
proves that input from the accepted transport, rather than assuming it. -/
theorem matrix_form_curvature_zero_of_parallelFrame
    (B : Plane → Plane →L[ℝ] Matrix2) (F : Plane → SU2)
    (hB : Differentiable ℝ B)
    (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q => (F q : Matrix2)))
    (hparallel : ∀ p w, fderiv ℝ (fun q => (F q : Matrix2)) p w =
      -(B p w * (F p : Matrix2))) (p u w : Plane) :
    (fderiv ℝ B p u) w - (fderiv ℝ B p w) u +
      (B p u * B p w - B p w * B p u) = 0 := by
  have hDF : Differentiable ℝ (fderiv ℝ (fun q => (F q : Matrix2))) :=
    (hF.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)).differentiable (by simp)
  have hsecond (u w : Plane) :
      (fderiv ℝ (fderiv ℝ (fun q => (F q : Matrix2))) p u) w =
        -((fderiv ℝ B p u) w * (F p : Matrix2) +
          B p w * (-(B p u * (F p : Matrix2)))) := by
    have hleft := form_coefficient_hasDerivAt_affineLine
      (fderiv ℝ (fun q => (F q : Matrix2))) (p := p) (u := u) (w := w) (hDF p)
    have hcoeff := form_coefficient_hasDerivAt_affineLine B
      (p := p) (u := u) (w := w) (hB p)
    have hframe := matrix_hasDerivAt_affineLine (w := u) ((hF.differentiable (by simp)) p)
    have hright := (matrix_hasDerivAt_mul hcoeff hframe).neg
    have heq : (fun s : ℝ => fderiv ℝ (fun q => (F q : Matrix2)) (p + s • u) w) =
        fun s => -(B (p + s • u) w * (F (p + s • u) : Matrix2)) := by
      funext s
      exact hparallel (p + s • u) w
    rw [heq] at hleft
    simpa only [zero_smul, add_zero, hparallel] using hleft.unique hright
  have hsym := ((hF.contDiffAt (x := p)).isSymmSndFDerivAt (by simp)).eq u w
  rw [hsecond u w, hsecond w u] at hsym
  have hmul : ((fderiv ℝ B p u) w - (fderiv ℝ B p w) u +
      (B p u * B p w - B p w * B p u)) * (F p : Matrix2) = 0 := by
    calc
      _ = -((fderiv ℝ B p w) u * (F p : Matrix2) +
          B p u * (-(B p w * (F p : Matrix2)))) -
        (-((fderiv ℝ B p u) w * (F p : Matrix2) +
          B p w * (-(B p u * (F p : Matrix2))))) := by noncomm_ring
      _ = 0 := sub_eq_zero.mpr hsym.symm
  have hi : (F p : Matrix2) * ((F p)⁻¹ : SU2) = 1 := by
    change ((F p * (F p)⁻¹ : SU2) : Matrix2) = 1
    simp
  have hcancel := congrArg (fun M : Matrix2 => M * ((F p)⁻¹ : SU2)) hmul
  simpa only [mul_assoc, hi, mul_one, zero_mul] using hcancel

/-- The genuine curvature of the already accepted gauge-transformed connection. -/
def boundaryGaugeCurvature (ω v : ℝ) (g : PeriodicGauge) (p u w : Plane) : Matrix2 :=
  (fderiv ℝ (boundaryGaugeConnectionForm ω v g) p u) w -
    (fderiv ℝ (boundaryGaugeConnectionForm ω v g) p w) u +
    (boundaryGaugeConnectionForm ω v g p u * boundaryGaugeConnectionForm ω v g p w -
      boundaryGaugeConnectionForm ω v g p w * boundaryGaugeConnectionForm ω v g p u)

/-- Actual flatness after every actual smooth periodic SU(2) gauge change.
All derivatives and the frame equation are proved for the same accepted form. -/
theorem boundaryGaugeCurvature_zero (ω v : ℝ) (g : PeriodicGauge)
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (gaugeMatrix g)) (p u w : Plane) :
    boundaryGaugeCurvature ω v g p u w = 0 := by
  exact matrix_form_curvature_zero_of_parallelFrame (boundaryGaugeConnectionForm ω v g)
    (fun q => gaugedTransport ω v g (liftedArrow 0 q))
    ((boundaryGaugeConnectionForm_contDiff ω v g hg).differentiable (by simp))
    (gaugedTransport_contDiff ω v g hg 0)
    (gaugedTransport_fderiv_parallel ω v g hg 0) p u w

/-- Curvature covariance for the frozen constant connection and its genuine
smooth gauge transform. Both curvature terms are the actual derivatives. -/
theorem boundaryGaugeCurvature_covariant (ω v : ℝ) (g : PeriodicGauge)
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (gaugeMatrix g)) (p u w : Plane) :
    boundaryGaugeCurvature ω v g p u w =
      gaugeMatrix g p * curvature ω v p u w * gaugeInverseMatrix g p := by
  rw [boundaryGaugeCurvature_zero ω v g hg, curvature_zero]
  simp

end KnotHolonomy.Dots.Development.GaugeGeometry
