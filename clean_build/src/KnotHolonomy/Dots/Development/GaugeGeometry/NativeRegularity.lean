import KnotHolonomy.Dots.Development.GaugeGeometry.TangentFormRegularity
import KnotHolonomy.Dots.Development.ManifoldConnections.SU2Inclusion

/-!
# Native smoothness of the actual adjoint connection

The actual tangent-evaluation regularity of the supplied matrix one-form is
transferred to its genuine su2 range through the bounded inclusion and a
proved continuous left inverse. The actual differentiated-section evaluation
and Lie bracket are smooth. These facts discharge Mathlib's separate native
ContMDiffCovariantDerivative predicate; it is not a field in the input data.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Bundle Manifold Set Function
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.SingularAnalysis
namespace KnotHolonomy.Dots.Development.GaugeGeometry

attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module

section RangeRegularity
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : WithTop ℕ∞}

/-- Smoothness into the existing su2 space is equivalent to smoothness of its
actual matrix inclusion. The reverse implication uses a proved bounded linear
left inverse, available since the ambient matrix space is finite dimensional. -/
theorem su2_contMDiff_iff_inclusion (σ : M → su2) :
    ContMDiff I 𝓘(ℝ, su2) n σ ↔
      ContMDiff I 𝓘(ℝ, Matrix2) n (fun q => (σ q : Matrix2)) := by
  constructor
  · intro hσ
    exact SU2Coordinates.inclusion.contDiff.comp_contMDiff hσ
  · intro hσ
    obtain ⟨P, hP⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional
      SU2Coordinates.inclusion_injective
    have h := P.contDiff.comp_contMDiff hσ
    convert h using 1
    funext q
    exact (hP (σ q)).symm

end RangeRegularity

/-- The actual Lie bracket as a bounded bilinear operation on inherited su2.
The construction is real-linear, not a complex structure on su2. -/
def su2BracketCLM : su2 →L[ℝ] (su2 →L[ℝ] su2) :=
  LinearMap.toContinuousLinearMap {
    toFun a := LinearMap.toContinuousLinearMap (LieAlgebra.ad ℝ su2 a)
    map_add' := by
      intro a b
      apply ContinuousLinearMap.ext
      intro c
      change ⁅a + b, c⁆ = ⁅a, c⁆ + ⁅b, c⁆
      exact add_lie a b c
    map_smul' := by
      intro r a
      apply ContinuousLinearMap.ext
      intro b
      change ⁅r • a, b⁆ = r • ⁅a, b⁆
      exact smul_lie r a b }

@[simp] theorem su2BracketCLM_apply (a b : su2) : su2BracketCLM a b = ⁅a, b⁆ := rfl

section NativeSmoothness
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ V H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ V] in
/-- Smooth actual matrix evaluation transfers to smooth actual su2 evaluation
of the same canonical tangent form, using its proved range restriction. -/
theorem tangentFormToSU2_evaluation_contMDiff
    (A : TangentMatrixForm I (M := M)) (hA : ∀ x u, A x u ∈ su2)
    (hreg : ContMDiff I.tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle I M => A z.proj z.2)) :
    ContMDiff I.tangent 𝓘(ℝ, su2) ∞
      (fun z : TangentBundle I M => tangentFormToSU2 I A hA z.proj z.2) := by
  apply (su2_contMDiff_iff_inclusion _).mpr
  simpa only [tangentFormToSU2_coe] using hreg

omit [FiniteDimensional ℝ V] in
/-- Actual smooth evaluation of the native adjoint derivative on every smooth
actual su2 section, derived from tangent-map calculus and the bounded Lie bracket. -/
theorem nativeAdjointConnection_evaluation_contMDiff
    (A : TangentMatrixForm I (M := M)) (hA : ∀ x u, A x u ∈ su2)
    (hreg : ContMDiff I.tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle I M => A z.proj z.2))
    (σ : M → su2) (hσ : ContMDiff I 𝓘(ℝ, su2) ∞ σ) :
    ContMDiff I.tangent 𝓘(ℝ, su2) ∞
      (fun z : TangentBundle I M => nativeAdjointConnection I A hA σ z.proj z.2) := by
  have hbase : ContMDiff I.tangent I ∞ (fun z : TangentBundle I M => z.proj) :=
    Bundle.contMDiff_proj (TangentSpace I)
  have hcoeff := tangentFormToSU2_evaluation_contMDiff I A hA hreg
  have hbracket := (su2BracketCLM.contDiff.comp_contMDiff hcoeff).clm_apply (hσ.comp hbase)
  have hderiv := mvfderiv_evaluation_contMDiff I σ hσ
  simp only [nativeAdjointConnection_apply]
  convert hderiv.add hbracket using 1
  funext z
  rfl

/-- The separate native smooth-connection predicate is proved from actual
smooth tangent evaluation of the supplied shared form. No connection-output
regularity is assumed as an input field or substituted for this conclusion. -/
theorem nativeAdjointConnection_contMDiff
    (A : TangentMatrixForm I (M := M)) (hA : ∀ x u, A x u ∈ su2)
    (hreg : ContMDiff I.tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle I M => A z.proj z.2)) :
    CovariantDerivative.ContMDiffCovariantDerivative (nativeAdjointConnection I A hA) ∞ := by
  refine ⟨⟨?_⟩⟩
  intro σ hσ
  have hσtotal : ContMDiff I (I.prod 𝓘(ℝ, su2)) ∞
      (fun q => (⟨q, σ q⟩ : Bundle.TotalSpace su2 (Bundle.Trivial M su2))) :=
    contMDiffOn_univ.mp (by simpa using hσ)
  have hσfiber := (contMDiff_trivial_section_iff I su2 σ).mp hσtotal
  exact (tangentForm_section_contMDiff_of_evaluation I _
    (nativeAdjointConnection_evaluation_contMDiff I A hA hreg σ hσfiber)).contMDiffOn

end NativeSmoothness
end KnotHolonomy.Dots.Development.GaugeGeometry
