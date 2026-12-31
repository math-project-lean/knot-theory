import KnotHolonomy.Dots.Development.ManifoldConnections.TangentForms
import KnotHolonomy.Dots.Development.SingularAnalysis.SU2Coordinates
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic

/-!
# Native covariant derivative on the actual trivial su(2) bundle

This module consumes the shared literal tangent-form type and an actual
su(2) range proof. It constructs Mathlib's existing CovariantDerivative,
proving its real differentiation additivity and Leibniz obligations. Native
smooth-connection regularity is a separate predicate and is not asserted by
this construction alone. No principal bundle triviality or required flat
exterior connection is inferred from the supplied one-form input.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Bundle Manifold Set
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.SingularAnalysis
namespace KnotHolonomy.Dots.Development.GaugeGeometry

attribute [local instance] LieRing.ofAssociativeRing
local instance nativeSU2Module : Module ℝ su2 := (inferInstance : NormedSpace ℝ su2).toModule

section TrivialDerivative
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ V H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Differentiability of an actual trivial-bundle section is exactly
manifold differentiability of its actual fiber-valued function. -/
theorem mdifferentiableAt_trivial_section_iff (σ : M → F) (x : M) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun q => (⟨q, σ q⟩ : Bundle.TotalSpace F (Bundle.Trivial M F))) x ↔
      MDifferentiableAt I 𝓘(ℝ, F) σ x := by
  exact mdifferentiableAt_section I (E := Bundle.Trivial M F) σ

/-- The genuine derivative of vector-valued functions is a native covariant
derivative on the actual trivial bundle; the defining rules are proved. -/
def trivialNativeCovariantDerivative : CovariantDerivative I F (Bundle.Trivial M F) where
  toFun σ := mvfderiv I σ
  isCovariantDerivativeOnUniv := {
    add := by
      intro σ σ' x hσ hσ' hx
      exact mvfderiv_add ((mdifferentiableAt_trivial_section_iff I F σ x).mp hσ)
        ((mdifferentiableAt_trivial_section_iff I F σ' x).mp hσ')
    leibniz := by
      intro σ g x hσ hg hx
      exact mvfderiv_smul hg ((mdifferentiableAt_trivial_section_iff I F σ x).mp hσ) }

@[simp] theorem trivialNativeCovariantDerivative_apply (σ : M → F) (x : M)
    (u : TangentSpace I x) :
    trivialNativeCovariantDerivative I F σ x u = mvfderiv I σ x u := rfl

end TrivialDerivative

section AdjointConstruction
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ V H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Pointwise genuine codomain restriction of the one shared tangent form.
Its matrix entries are unchanged; the range proof is the actual su2 predicate. -/
def tangentFormToSU2 (A : TangentMatrixForm I (M := M))
    (hA : ∀ x u, A x u ∈ su2) (x : M) : TangentSpace I x →L[ℝ] su2 :=
  (A x).codRestrict su2.toSubmodule (hA x)

@[simp] theorem tangentFormToSU2_coe (A : TangentMatrixForm I (M := M))
    (hA : ∀ x u, A x u ∈ su2) (x : M) (u : TangentSpace I x) :
    (tangentFormToSU2 I A hA x u : Matrix2) = A x u := rfl

/-- The actual fixed-section adjoint action as a continuous-linear map,
using the inherited finite-dimensional normed structure of existing su2. -/
def su2RightBracket (σ : su2) : su2 →L[ℝ] su2 :=
  -(LinearMap.toContinuousLinearMap (LieAlgebra.ad ℝ su2 σ))

@[simp] theorem su2RightBracket_apply (σ a : su2) : su2RightBracket σ a = ⁅a, σ⁆ := by
  change -⁅σ, a⁆ = ⁅a, σ⁆
  exact lie_skew a σ

/-- The actual endomorphism-valued form inserted into the native connection.
Both linearity directions are proved from the existing Lie algebra laws. -/
def su2AdjointOneForm (A : TangentMatrixForm I (M := M))
    (hA : ∀ x u, A x u ∈ su2) (x : M) : su2 →L[ℝ] (TangentSpace I x →L[ℝ] su2) :=
  LinearMap.toContinuousLinearMap {
    toFun σ := (su2RightBracket σ).comp (tangentFormToSU2 I A hA x)
    map_add' := by
      intro σ τ
      apply ContinuousLinearMap.ext
      intro u
      simp only [ContinuousLinearMap.comp_apply, su2RightBracket_apply, add_apply, lie_add]
    map_smul' := by
      intro r σ
      apply ContinuousLinearMap.ext
      intro u
      simp only [ContinuousLinearMap.comp_apply, su2RightBracket_apply, smul_apply, lie_smul,
        RingHom.id_apply] }

@[simp] theorem su2AdjointOneForm_apply (A : TangentMatrixForm I (M := M))
    (hA : ∀ x u, A x u ∈ su2) (x : M) (σ : su2) (u : TangentSpace I x) :
    su2AdjointOneForm I A hA x σ u = ⁅tangentFormToSU2 I A hA x u, σ⁆ := by
  change su2RightBracket σ (tangentFormToSU2 I A hA x u) = _
  exact su2RightBracket_apply _ _

/-- The actual native adjoint covariant derivative on the actual trivial su2
bundle. Algebraic connection laws are discharged by Mathlib's native operation;
regularity and required exterior flatness remain separate obligations. -/
def nativeAdjointConnection (A : TangentMatrixForm I (M := M))
    (hA : ∀ x u, A x u ∈ su2) : CovariantDerivative I su2 (Bundle.Trivial M su2) :=
  (trivialNativeCovariantDerivative I su2).addOneForm (su2AdjointOneForm I A hA)

/-- Its actual action has exactly the expected derivative-plus-commutator formula. -/
theorem nativeAdjointConnection_apply (A : TangentMatrixForm I (M := M))
    (hA : ∀ x u, A x u ∈ su2) (σ : M → su2) (x : M) (u : TangentSpace I x) :
    nativeAdjointConnection I A hA σ x u =
      mvfderiv I σ x u + ⁅tangentFormToSU2 I A hA x u, σ x⁆ := by
  simp only [nativeAdjointConnection, CovariantDerivative.addOneForm, add_apply,
    trivialNativeCovariantDerivative_apply, su2AdjointOneForm_apply]

end AdjointConstruction
end KnotHolonomy.Dots.Development.GaugeGeometry
