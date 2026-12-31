import KnotHolonomy.Dots.Development.GaugeGeometry.ManifoldGauge

/-!
# Gauge covariance of actual native adjoint connections

Covariance is asserted on genuinely differentiable sections. No equality of
native CovariantDerivative objects on all arbitrary totalized sections is
inferred. Actual SU2 gauges and the fixed su2 carrier are retained throughout.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Bundle Manifold Function
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Unknotting.KnotType
namespace KnotHolonomy.Dots.Development.GaugeGeometry
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ V H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [I.Boundaryless]

/-- Literal native gauge covariance for an actually differentiable section.
The product and inverse derivatives are actual manifold derivatives. -/
theorem nativeAdjointConnection_manifoldGauge_covariance
    (A : TangentMatrixForm I (M := M)) (hA : ∀ p u, A p u ∈ su2)
    (g : M → SU2) (hg : MDifferentiable I 𝓘(ℝ, Matrix2) (fun q => (g q : Matrix2)))
    (σ : M → su2) (p : M) (u : TangentSpace I p)
    (hσ : MDifferentiableAt I 𝓘(ℝ, su2) σ p) :
    nativeAdjointConnection I (manifoldGaugeTransform I A g)
        (fun q v => manifoldGaugeTransform_mem_su2 I A g q v (hA q v) (hg q))
        (fun q => adjointLinear (g q) (σ q)) p u =
      adjointLinear (g p) (nativeAdjointConnection I A hA σ p u) := by
  have hs : MDifferentiableAt I 𝓘(ℝ, Matrix2) (fun q => (σ q : Matrix2)) p :=
    SU2Coordinates.inclusion.differentiable.comp_mdifferentiableAt hσ
  have hi := su2Inverse_mdifferentiableAt I g (hg p)
  have hd : mvfderiv I (fun q => (g q : Matrix2) * σ q * ((g q)⁻¹ : SU2)) p u =
      (mvfderiv I (fun q => (g q : Matrix2)) p u * σ p +
        (g p : Matrix2) * mvfderiv I (fun q => (σ q : Matrix2)) p u) * ((g p)⁻¹ : SU2) +
      ((g p : Matrix2) * σ p) *
        (-(((g p)⁻¹ : SU2) * mvfderiv I (fun q => (g q : Matrix2)) p u * ((g p)⁻¹ : SU2))) := by
    rw [matrix_mvfderiv_mul_apply I u (matrix_mdifferentiableAt_mul I (hg p) hs) hi,
      matrix_mvfderiv_mul_apply I u (hg p) hs, su2Inverse_mvfderiv_apply I g u (hg p)]
  have hinv : (((g p)⁻¹ : SU2) : Matrix2) * (g p : Matrix2) = 1 := by
    change (((g p)⁻¹ * g p : SU2) : Matrix2) = 1
    simp
  apply Subtype.ext
  rw [nativeAdjointConnection_matrix_apply I _ _ _ p u
      (adjointLinear_mdifferentiableAt I g σ (hg p) hσ)]
  simp only [adjointLinear_apply, manifoldGaugeTransform_apply]
  rw [nativeAdjointConnection_matrix_apply I A hA σ p u hσ, hd]
  exact adjoint_covariance_algebra _ _ _ _ _ _ hinv

/-- The transformed native connection has the genuine separate C∞ predicate
from actual tangent-evaluation and gauge smoothness. -/
theorem nativeAdjointConnection_manifoldGauge_contMDiff [FiniteDimensional ℝ V]
    [IsManifold I ∞ M] (A : TangentMatrixForm I (M := M))
    (hA : ∀ p u, A p u ∈ su2) (g : M → SU2)
    (hreg : ContMDiff I.tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle I M => A z.proj z.2))
    (hg : ContMDiff I 𝓘(ℝ, Matrix2) ∞ (fun q => (g q : Matrix2))) :
    CovariantDerivative.ContMDiffCovariantDerivative
      (nativeAdjointConnection I (manifoldGaugeTransform I A g)
        (fun p u => manifoldGaugeTransform_mem_su2 I A g p u (hA p u)
          (hg.mdifferentiable (by simp) p))) ∞ :=
  nativeAdjointConnection_contMDiff I _ _ (manifoldGaugeTransform_contMDiff I A g hreg hg)

omit [I.Boundaryless] in
/-- A genuine smooth su2 section remains smooth under actual SU2 conjugation. -/
theorem adjointLinear_contMDiff (g : M → SU2) (σ : M → su2)
    (hg : ContMDiff I 𝓘(ℝ, Matrix2) ∞ (fun q => (g q : Matrix2)))
    (hσ : ContMDiff I 𝓘(ℝ, su2) ∞ σ) :
    ContMDiff I 𝓘(ℝ, su2) ∞ (fun q => adjointLinear (g q) (σ q)) := by
  apply (su2_contMDiff_iff_inclusion _).mpr
  have hs := SU2Coordinates.inclusion.contDiff.comp_contMDiff hσ
  exact matrix_contMDiff_mul I (matrix_contMDiff_mul I hg hs) (su2Inverse_contMDiff I g hg)

/-- An actual SU2 gauge of the constructed knot reference connection on the
same actual complement and trivial adjoint bundle. -/
def gaugedKnotReferenceNativeAdjointConnection (K : Representative) (omega : ℝ)
    (g : Complement K → SU2)
    (hg : MDifferentiable (𝓡 3) 𝓘(ℝ, Matrix2) (fun q => (g q : Matrix2))) :
    CovariantDerivative (𝓡 3) su2 (Bundle.Trivial (Complement K) su2) :=
  nativeAdjointConnection (𝓡 3) (manifoldGaugeTransform (𝓡 3) (referenceConnection K omega) g)
    (fun p u => manifoldGaugeTransform_mem_su2 (𝓡 3) _ g p u
      (referenceConnection_mem_su2 K omega p u) (hg p))

/-- The actual gauged knot reference is a genuine native smooth connection
whenever the actual SU2 gauge has smooth matrix entries. -/
theorem gaugedKnotReferenceNativeAdjointConnection_contMDiff (K : Representative) (omega : ℝ)
    (g : Complement K → SU2)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, Matrix2) ∞ (fun q => (g q : Matrix2))) :
    CovariantDerivative.ContMDiffCovariantDerivative
      (gaugedKnotReferenceNativeAdjointConnection K omega g (hg.mdifferentiable (by simp))) ∞ :=
  nativeAdjointConnection_manifoldGauge_contMDiff (𝓡 3) _
    (referenceConnection_mem_su2 K omega) g (referenceConnection_contMDiff K omega) hg

/-- Actual covariance on the fixed knot complement retains differentiability
of the section; no native-object extensional equality is asserted. -/
theorem gaugedKnotReferenceNativeAdjointConnection_covariance (K : Representative) (omega : ℝ)
    (g : Complement K → SU2)
    (hg : MDifferentiable (𝓡 3) 𝓘(ℝ, Matrix2) (fun q => (g q : Matrix2)))
    (σ : Complement K → su2) (p : Complement K) (u : TangentSpace (𝓡 3) p)
    (hσ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, su2) σ p) :
    gaugedKnotReferenceNativeAdjointConnection K omega g hg
      (fun q => adjointLinear (g q) (σ q)) p u =
      adjointLinear (g p) (knotReferenceNativeAdjointConnection K omega σ p u) :=
  nativeAdjointConnection_manifoldGauge_covariance (𝓡 3) _
    (referenceConnection_mem_su2 K omega) g hg σ p u hσ

end KnotHolonomy.Dots.Development.GaugeGeometry
