import KnotHolonomy.Dots.Development.GaugeGeometry.NativeHilbertConnection
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Genuine native metric compatibility for the tagged adjoint connection

The metric is the separately proved real trace-Hilbert metric. The unchanged
actual su2 connection satisfies the equivalent normalized trace-pairing
Leibniz identity. Native IsMetricCompatible is proved on the tagged Hilbert
bundle, where the inner product really induces the existing fiber norm.
No unbounded differential adjoint or integration-by-parts domain is claimed.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise InnerProductSpace
open Bundle Manifold Function
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Unknotting.KnotType
namespace KnotHolonomy.Dots.Development.GaugeGeometry
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ V H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [I.Boundaryless]

/-- The actual manifold derivative of a real inner product, proved in the
existing preferred chart with actual pointwise section differentiability. -/
theorem mvfderiv_real_inner_apply {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (σ τ : M → F) (p : M) (u : TangentSpace I p)
    (hσ : MDifferentiableAt I 𝓘(ℝ, F) σ p) (hτ : MDifferentiableAt I 𝓘(ℝ, F) τ p) :
    mvfderiv I (fun q => ⟪σ q, τ q⟫_ℝ) p u =
      ⟪σ p, mvfderiv I τ p u⟫_ℝ + ⟪mvfderiv I σ p u, τ p⟫_ℝ := by
  have hi : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun q => ⟪σ q, τ q⟫_ℝ) p :=
    (differentiable_inner (𝕜 := ℝ) (E := F)).comp_mdifferentiableAt
      (f := fun q => (σ q, τ q)) (hσ.prodMk_space hτ)
  rw [mvfderiv_eq_chart_fderiv I hi, mvfderiv_eq_chart_fderiv I hσ,
    mvfderiv_eq_chart_fderiv I hτ]
  have hc := fderiv_inner_apply ℝ (differentiableAt_chart_of_mdifferentiableAt I hσ)
    (differentiableAt_chart_of_mdifferentiableAt I hτ) (show V from u)
  simp only [extChartAt_to_inv] at hc
  convert hc using 1

/-- The tagged native adjoint connection obeys the genuine pointwise metric
Leibniz law, using the separately proved infinitesimal trace invariance. -/
theorem hilbertNativeAdjointConnection_inner_derivative
    (A : TangentMatrixForm I (M := M)) (hA : ∀ p u, A p u ∈ su2)
    (σ τ : M → HilbertSU2) (p : M) (u : TangentSpace I p)
    (hσ : MDifferentiableAt I 𝓘(ℝ, HilbertSU2) σ p)
    (hτ : MDifferentiableAt I 𝓘(ℝ, HilbertSU2) τ p) :
    mvfderiv I (fun q => ⟪σ q, τ q⟫_ℝ) p u =
      ⟪hilbertNativeAdjointConnection I A hA σ p u, τ p⟫_ℝ +
        ⟪σ p, hilbertNativeAdjointConnection I A hA τ p u⟫_ℝ := by
  rw [mvfderiv_real_inner_apply I σ τ p u hσ hτ]
  simp only [hilbertNativeAdjointConnection_apply, inner_add_left, inner_add_right,
    adjoint_inner_skew]
  ring

/-- The actual max-norm su2 connection has the corresponding invariant
pairing identity through the genuine Hilbert CLE, without changing its norm. -/
theorem nativeAdjointConnection_pairing_derivative
    (A : TangentMatrixForm I (M := M)) (hA : ∀ p u, A p u ∈ su2)
    (σ τ : M → su2) (p : M) (u : TangentSpace I p)
    (hσ : MDifferentiableAt I 𝓘(ℝ, su2) σ p)
    (hτ : MDifferentiableAt I 𝓘(ℝ, su2) τ p) :
    mvfderiv I (fun q => ⟪toActual.symm (σ q), toActual.symm (τ q)⟫_ℝ) p u =
      ⟪toActual.symm (nativeAdjointConnection I A hA σ p u), toActual.symm (τ p)⟫_ℝ +
        ⟪toActual.symm (σ p), toActual.symm (nativeAdjointConnection I A hA τ p u)⟫_ℝ := by
  have h := hilbertNativeAdjointConnection_inner_derivative I A hA
    (fun q => toActual.symm (σ q)) (fun q => toActual.symm (τ q)) p u
    (toActual.symm.differentiable.comp_mdifferentiableAt hσ)
    (toActual.symm.differentiable.comp_mdifferentiableAt hτ)
  rw [hilbertNativeAdjointConnection_fromActual I A hA σ p u hσ,
    hilbertNativeAdjointConnection_fromActual I A hA τ p u hτ] at h
  exact h

/-- Literal normalized negative-real-trace metric compatibility for the
unchanged actual su2 connection, retaining the exact factor one half. -/
theorem nativeAdjointConnection_trace_derivative
    (A : TangentMatrixForm I (M := M)) (hA : ∀ p u, A p u ∈ su2)
    (σ τ : M → su2) (p : M) (u : TangentSpace I p)
    (hσ : MDifferentiableAt I 𝓘(ℝ, su2) σ p)
    (hτ : MDifferentiableAt I 𝓘(ℝ, su2) τ p) :
    mvfderiv I (fun q => -(1 / 2 : ℝ) *
      (Matrix.trace ((σ q : Matrix2) * (τ q : Matrix2))).re) p u =
      -(1 / 2 : ℝ) * (Matrix.trace
        ((nativeAdjointConnection I A hA σ p u : Matrix2) * (τ p : Matrix2))).re +
      -(1 / 2 : ℝ) * (Matrix.trace
        ((σ p : Matrix2) * (nativeAdjointConnection I A hA τ p u : Matrix2))).re := by
  simpa only [actual_inner_trace] using nativeAdjointConnection_pairing_derivative I A hA σ τ p u hσ hτ

/-- The tagged connection satisfies Mathlib's native metric-compatibility
predicate on its actual real Hilbert trivial bundle. -/
theorem hilbertNativeAdjointConnection_isMetricCompatible [IsManifold I 1 M]
    (A : TangentMatrixForm I (M := M)) (hA : ∀ p u, A p u ∈ su2) :
    (hilbertNativeAdjointConnection I A hA).IsMetricCompatible := by
  apply (CovariantDerivative.isMetricCompatible_iff (I := I) _).mpr
  intro p X σ τ _hX hσ hτ
  exact hilbertNativeAdjointConnection_inner_derivative I A hA σ τ p (X p)
    ((mdifferentiableAt_trivial_section_iff I HilbertSU2 σ p).mp hσ)
    ((mdifferentiableAt_trivial_section_iff I HilbertSU2 τ p).mp hτ)

/-- Actual tagged trace-Hilbert realization of the constructed knot reference
connection on the original open complement. -/
def knotReferenceHilbertNativeConnection (K : Representative) (omega : ℝ) :
    CovariantDerivative (𝓡 3) HilbertSU2 (Bundle.Trivial (Complement K) HilbertSU2) :=
  hilbertNativeAdjointConnection (𝓡 3) (referenceConnection K omega)
    (referenceConnection_mem_su2 K omega)

/-- Actual knot-reference smoothness, with no supplied coefficient regularity. -/
theorem knotReferenceHilbertNativeConnection_contMDiff (K : Representative) (omega : ℝ) :
    CovariantDerivative.ContMDiffCovariantDerivative (knotReferenceHilbertNativeConnection K omega) ∞ :=
  hilbertNativeAdjointConnection_contMDiff (𝓡 3) _ _ (referenceConnection_contMDiff K omega)

/-- The actual constructed knot reference is natively metric compatible in
the separately tagged invariant trace-Hilbert realization. -/
theorem knotReferenceHilbertNativeConnection_isMetricCompatible (K : Representative) (omega : ℝ) :
    (knotReferenceHilbertNativeConnection K omega).IsMetricCompatible :=
  hilbertNativeAdjointConnection_isMetricCompatible (𝓡 3) _ _

end KnotHolonomy.Dots.Development.GaugeGeometry
