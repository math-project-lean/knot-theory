import KnotHolonomy.Dots.Development.GaugeGeometry.NativeRegularity
import KnotHolonomy.Dots.Development.SmoothTorusDescent.GaugedSmoothness
import KnotHolonomy.Family.KnotComplement
import KnotHolonomy.Dots.Development.ReferenceConnection.GlobalForm

/-!
# Native adjoint connections on the existing torus and knot complement

The matrix-action bridge uses the already proved genuine su2 inclusion and
manifold derivative bridge. The torus form is the existing actual constructed
gauged form, so its range and smoothness inputs are discharged. The complement
adapter consumes a supplied actual tangent form: it does not assert existence
of the required flat family extension or principal-bundle triviality.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Bundle Manifold
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.SmoothTorusDescent
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Unknotting.KnotType
namespace KnotHolonomy.Dots.Development.GaugeGeometry

attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module

section MatrixAction
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ V H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The native su2 connection has exactly the actual matrix derivative and
matrix commutator formula through the existing bounded inclusion. -/
theorem nativeAdjointConnection_matrix_apply (A : TangentMatrixForm I (M := M))
    (hA : ∀ x u, A x u ∈ su2) (σ : M → su2) (x : M) (u : TangentSpace I x)
    (hσ : MDifferentiableAt I 𝓘(ℝ, su2) σ x) :
    (nativeAdjointConnection I A hA σ x u : Matrix2) =
      mvfderiv I (fun q => (σ q : Matrix2)) x u +
        (A x u * (σ x : Matrix2) - (σ x : Matrix2) * A x u) := by
  have hd := congrArg (fun L : TangentSpace I x →L[ℝ] Matrix2 => L u)
    (inclusion_mvfderiv I hσ)
  rw [nativeAdjointConnection_apply]
  change SU2Coordinates.inclusion (mvfderiv I σ x u) +
    SU2Coordinates.inclusion ⁅tangentFormToSU2 I A hA x u, σ x⁆ = _
  rw [inclusion_lie]
  rw [hd]
  rfl

end MatrixAction

section Torus
local instance nativeTorusCircleDimension : Fact (Module.finrank ℝ ℂ = 1 + 1) :=
  Complex.finrank_real_complex_fact

/-- A native adjoint connection for the already constructed actual gauged
torus form, with its entire su2 range hypothesis discharged. -/
def gaugedTorusNativeAdjointConnection (omega v : ℝ) (g : PeriodicGauge)
    (hg : ContDiff ℝ 1 (gaugeMatrix g)) :
    CovariantDerivative torusModel su2 (Bundle.Trivial TorusSource su2) :=
  nativeAdjointConnection torusModel (gaugedTorusConnection omega v g)
    (gaugedTorusConnection_mem_su2 omega v g hg)

/-- The native torus connection acts by the actual accepted torus matrix form. -/
theorem gaugedTorusNativeAdjointConnection_matrix_apply (omega v : ℝ) (g : PeriodicGauge)
    (hg : ContDiff ℝ 1 (gaugeMatrix g)) (σ : TorusSource → su2)
    (q : TorusSource) (u : TangentSpace torusModel q)
    (hσ : MDifferentiableAt torusModel 𝓘(ℝ, su2) σ q) :
    (gaugedTorusNativeAdjointConnection omega v g hg σ q u : Matrix2) =
      mvfderiv torusModel (fun r => (σ r : Matrix2)) q u +
        (gaugedTorusConnection omega v g q u * (σ q : Matrix2) -
          (σ q : Matrix2) * gaugedTorusConnection omega v g q u) :=
  nativeAdjointConnection_matrix_apply torusModel _ _ σ q u hσ

/-- For an actual smooth periodic gauge, the separate native C∞ connection
predicate is proved for the concrete existing gauged torus form. -/
theorem gaugedTorusNativeAdjointConnection_contMDiff (omega v : ℝ) (g : PeriodicGauge)
    (hg : ContDiff ℝ ∞ (gaugeMatrix g)) :
    CovariantDerivative.ContMDiffCovariantDerivative
      (gaugedTorusNativeAdjointConnection omega v g (hg.of_le (by simp))) ∞ :=
  nativeAdjointConnection_contMDiff torusModel _ _ (gaugedTorusConnection_contMDiff omega v g hg)

end Torus

/-- Construction on the frozen actual open knot complement, from a supplied
actual su2-valued tangent form. No exterior extension or flatness is implied. -/
def complementNativeAdjointConnection (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ x u, A x u ∈ su2) :
    CovariantDerivative (𝓡 3) su2 (Bundle.Trivial (Complement K) su2) :=
  nativeAdjointConnection (𝓡 3) A hA

/-- Actual smooth tangent evaluation on the existing complement supplies the
native smooth-connection property; smoothness is proved, not postulated on
this output object. -/
theorem complementNativeAdjointConnection_contMDiff (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ x u, A x u ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2)) :
    CovariantDerivative.ContMDiffCovariantDerivative (complementNativeAdjointConnection K A hA) ∞ :=
  nativeAdjointConnection_contMDiff (𝓡 3) A hA hreg

/-- Exact matrix formula on the actual complement, using its actual manifold derivative. -/
theorem complementNativeAdjointConnection_matrix_apply (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ x u, A x u ∈ su2)
    (σ : Complement K → su2) (x : Complement K) (u : TangentSpace (𝓡 3) x)
    (hσ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, su2) σ x) :
    (complementNativeAdjointConnection K A hA σ x u : Matrix2) =
      mvfderiv (𝓡 3) (fun q => (σ q : Matrix2)) x u +
        (A x u * (σ x : Matrix2) - (σ x : Matrix2) * A x u) :=
  nativeAdjointConnection_matrix_apply (𝓡 3) A hA σ x u hσ

/-- The native adjoint connection of the genuinely constructed cutoff angular
reference form on the actual knot complement. Its input is the actual knot
representative and real holonomy coefficient, not an arbitrary form witness. -/
def knotReferenceNativeAdjointConnection (K : Representative) (omega : ℝ) :
    CovariantDerivative (𝓡 3) su2 (Bundle.Trivial (Complement K) su2) :=
  complementNativeAdjointConnection K (referenceConnection K omega)
    (referenceConnection_mem_su2 K omega)

/-- The actual constructed reference adjoint connection is natively C∞.
This is not a claim that its cutoff curvature is globally zero. -/
theorem knotReferenceNativeAdjointConnection_contMDiff (K : Representative) (omega : ℝ) :
    CovariantDerivative.ContMDiffCovariantDerivative (knotReferenceNativeAdjointConnection K omega) ∞ :=
  complementNativeAdjointConnection_contMDiff K (referenceConnection K omega)
    (referenceConnection_mem_su2 K omega) (referenceConnection_contMDiff K omega)

/-- Exact actual matrix action of the concrete knot reference adjoint connection. -/
theorem knotReferenceNativeAdjointConnection_matrix_apply (K : Representative) (omega : ℝ)
    (σ : Complement K → su2) (x : Complement K) (u : TangentSpace (𝓡 3) x)
    (hσ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, su2) σ x) :
    (knotReferenceNativeAdjointConnection K omega σ x u : Matrix2) =
      mvfderiv (𝓡 3) (fun q => (σ q : Matrix2)) x u +
        (referenceConnection K omega x u * (σ x : Matrix2) -
          (σ x : Matrix2) * referenceConnection K omega x u) :=
  complementNativeAdjointConnection_matrix_apply K (referenceConnection K omega)
    (referenceConnection_mem_su2 K omega) σ x u hσ

end KnotHolonomy.Dots.Development.GaugeGeometry
