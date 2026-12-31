import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeReferenceCoefficients
import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeCoefficientPullback

/-! The actual reference derivative in source coordinates, retaining its singular angular coefficient. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Module Manifold Bundle
open scoped Manifold ContDiff Matrix.Norms.Elementwise
namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace

/-- Ordinary actual manifold derivative in the normalized open-source frame. -/
def nativeTubePrincipalDerivative {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (K : Representative) (nu : ℝ) (f : nativeTubeSourceOpen K → V)
    (x : nativeTubeSourceOpen K) (i : Fin 3) : V :=
  mvfderiv sourceModel f x (nativeTubeSourceConeFrame K nu x i)

/-- The longitudinal principal derivative retains the actual positive speed reciprocal. -/
theorem nativeTubePrincipalDerivative_longitude {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (K : Representative) (nu : ℝ) (f : nativeTubeSourceOpen K → V) (x : nativeTubeSourceOpen K) :
    nativeTubePrincipalDerivative K nu f x 0 = (tubeLongitudinalSpeed K x.1.1)⁻¹ •
      mvfderiv sourceModel f x ((nativeTubeSourceDerivativeEquiv K x).symm
        (KnotHolonomy.Unknotting.DiagramEquivalence.DiagramReparametrization.angularDirection x.1.1, 0)) := by
  rw [nativeTubePrincipalDerivative, nativeTubeSourceConeFrame_longitude, map_smul]

/-- Scalar normalization of the actual original-H action in the fixed trace Hilbert carrier. -/
theorem hilbertAdjoint_angularConnection (c : ℝ) (X : HilbertSU2) :
    adjoint (angularConnection c) X = c • adjoint (angularConnection 1) X := by
  apply toActual.injective
  apply Subtype.val_injective
  change toMatrix (adjoint (angularConnection c) X) = toMatrix (c • adjoint (angularConnection 1) X)
  rw [map_smul, toMatrix_adjoint, toMatrix_adjoint]
  change (c • H) * toMatrix X - toMatrix X * (c • H) =
    c • ((1 • H) * toMatrix X - toMatrix X * (1 • H))
  simp only [one_smul, smul_mul_assoc, mul_smul_comm, smul_sub]

/-- The original generator has its actual factor-two root action and zero diagonal action. -/
theorem hilbertAdjoint_generator_coordinates (X : HilbertSU2) :
    adjoint (angularConnection 1) X = root ((2 : ℂ) * Complex.I * X.snd) := by
  have h : toActual (diagonal 1) = angularConnection 1 := by
    apply Subtype.ext
    exact toMatrix_diagonal 1
  rw [← h, adjoint_eq_bracketCoordinates]
  simp [bracketCoordinates, KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.diagonal, root]

/-- Faithful su2-valued frame coefficients of the unchanged reference. -/
theorem nativeTubeReferenceCoefficient_su2 (K : Representative) (omega nu : ℝ)
    (x : nativeTubeSourceOpen K) (hx : ‖x.1.2‖ ≤ innerRadius K) (i : Fin 3) :
    tangentFormToSU2 (𝓡 3) (referenceConnection K omega) (referenceConnection_mem_su2 K omega)
      (nativeTubeParam K x) (nativeTubeConeFrame K nu x i) =
      angularConnection (if i = 2 then -(nu * omega / ‖x.1.2‖) else 0) := by
  apply Subtype.ext
  fin_cases i
  · change referenceConnection K omega (nativeTubeParam K x) (nativeTubeConeFrame K nu x 0) = (0 : ℝ) • H
    rw [referenceConnection_nativeTubeFrame_longitude K omega nu x hx, zero_smul]
  · change referenceConnection K omega (nativeTubeParam K x) (nativeTubeConeFrame K nu x 1) = (0 : ℝ) • H
    rw [referenceConnection_nativeTubeFrame_radial K omega nu x hx, zero_smul]
  · exact referenceConnection_nativeTubeFrame_angular K omega nu x hx

/-- Exact principal plus singular reference action, for arbitrary source coefficients. -/
theorem nativeTubeReferenceDerivative_frame (K : Representative) (omega nu : ℝ)
    (f : nativeTubeSourceOpen K → HilbertSU2) (x : nativeTubeSourceOpen K)
    (hx : ‖x.1.2‖ ≤ innerRadius K) (i : Fin 3) :
    nativeTubeCoefficientDerivative K nu (referenceConnection K omega)
      (referenceConnection_mem_su2 K omega) f x i =
      nativeTubePrincipalDerivative K nu f x i +
      (if i = 2 then -(nu * omega / ‖x.1.2‖) else 0) • adjoint (angularConnection 1) (f x) := by
  rw [nativeTubeCoefficientDerivative_apply, nativeTubeReferenceCoefficient_su2 K omega nu x hx,
    hilbertAdjoint_angularConnection]
  rfl

theorem nativeTubeReferenceDerivative_longitude (K : Representative) (omega nu : ℝ)
    (f : nativeTubeSourceOpen K → HilbertSU2) (x : nativeTubeSourceOpen K)
    (hx : ‖x.1.2‖ ≤ innerRadius K) :
    nativeTubeCoefficientDerivative K nu (referenceConnection K omega)
      (referenceConnection_mem_su2 K omega) f x 0 = nativeTubePrincipalDerivative K nu f x 0 := by
  rw [nativeTubeReferenceDerivative_frame K omega nu f x hx]
  simp

theorem nativeTubeReferenceDerivative_radial (K : Representative) (omega nu : ℝ)
    (f : nativeTubeSourceOpen K → HilbertSU2) (x : nativeTubeSourceOpen K)
    (hx : ‖x.1.2‖ ≤ innerRadius K) :
    nativeTubeCoefficientDerivative K nu (referenceConnection K omega)
      (referenceConnection_mem_su2 K omega) f x 1 = nativeTubePrincipalDerivative K nu f x 1 := by
  rw [nativeTubeReferenceDerivative_frame K omega nu f x hx]
  simp

theorem nativeTubeReferenceDerivative_angular (K : Representative) (omega nu : ℝ)
    (f : nativeTubeSourceOpen K → HilbertSU2) (x : nativeTubeSourceOpen K)
    (hx : ‖x.1.2‖ ≤ innerRadius K) :
    nativeTubeCoefficientDerivative K nu (referenceConnection K omega)
      (referenceConnection_mem_su2 K omega) f x 2 = nativeTubePrincipalDerivative K nu f x 2 -
      (nu * omega / ‖x.1.2‖) • adjoint (angularConnection 1) (f x) := by
  rw [nativeTubeReferenceDerivative_frame K omega nu f x hx]
  simp only [ite_true, neg_smul, sub_eq_add_neg]

end KnotHolonomy.Dots.Development.SphereIntegration
