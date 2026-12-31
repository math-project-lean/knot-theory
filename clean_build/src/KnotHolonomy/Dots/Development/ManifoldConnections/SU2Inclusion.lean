import KnotHolonomy.Dots.Development.ManifoldConnections.ComplementForms
import KnotHolonomy.Dots.Development.SingularAnalysis.SU2Coordinates

/-!
# The genuine su(2) inclusion at the canonical tangent-form boundary

The only tangent-form boundary remains `TangentMatrixForm`. A su(2)-valued family
is included using the sealed inherited-subtype continuous-linear map. Conversely,
a genuine matrix form with proved su(2) range is recovered exactly after native
codRestrict and inclusion. These are maps and identities, not new form types.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Function Filter Set Topology Manifold

namespace KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Unknotting.KnotType

attribute [local instance] LieRing.ofAssociativeRing
local instance : Module ℝ su2 := (inferInstance : NormedSpace ℝ su2).toModule

variable {E V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ V H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Include a genuine su(2)-valued tangent family into the one canonical matrix-form type. -/
def su2FormToMatrix (A : (p : M) → TangentSpace I p →L[ℝ] su2) : TangentMatrixForm I (M := M) :=
  fun p => SU2Coordinates.inclusion.comp (A p)

@[simp] theorem su2FormToMatrix_apply (A : (p : M) → TangentSpace I p →L[ℝ] su2)
    (p : M) (u : TangentSpace I p) :
    su2FormToMatrix I A p u = (A p u : Matrix2) := rfl

theorem su2FormToMatrix_mem (A : (p : M) → TangentSpace I p →L[ℝ] su2)
    (p : M) (u : TangentSpace I p) : su2FormToMatrix I A p u ∈ su2 :=
  (A p u).property

/-- Restricting a genuine range-proved matrix form and including it changes no data. -/
theorem su2FormToMatrix_codRestrict (B : TangentMatrixForm I (M := M))
    (hB : ∀ p u, B p u ∈ su2) :
    su2FormToMatrix I (fun p => (B p).codRestrict su2.toSubmodule (hB p)) = B := by
  funext p
  apply ContinuousLinearMap.ext
  intro u
  rfl

/-- Explicit coordinate realization of a native su(2)-valued tangent family. -/
theorem coordinatePullback_su2FormToMatrix_apply
    (A : (p : M) → TangentSpace I p →L[ℝ] su2) (f : E → M) (p u : E) :
    coordinatePullback I (su2FormToMatrix I A) f p u =
      (A (f p) (mfderiv 𝓘(ℝ, E) I f p
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm u)) : Matrix2) := rfl

/-- The actual su(2) section derivative commutes with its genuine bounded inclusion. -/
theorem inclusion_mvfderiv {σ : M → su2} {p : M}
    (hσ : MDifferentiableAt I 𝓘(ℝ, su2) σ p) :
    mvfderiv I (fun q => (σ q : Matrix2)) p = SU2Coordinates.inclusion.comp (mvfderiv I σ p) := by
  have hi : MDifferentiableAt 𝓘(ℝ, su2) 𝓘(ℝ, Matrix2) SU2Coordinates.inclusion (σ p) :=
    SU2Coordinates.inclusion.differentiableAt.mdifferentiableAt
  change mvfderiv I (SU2Coordinates.inclusion ∘ σ) p = _
  rw [mvfderiv_comp p hi hσ, mvfderiv_eq_fderiv, SU2Coordinates.inclusion.fderiv]
  rfl

/-- The existing real Lie bracket is the literal matrix commutator under inclusion. -/
theorem inclusion_lie (X Y : su2) :
    SU2Coordinates.inclusion ⁅X, Y⁆ = SU2Coordinates.inclusion X * SU2Coordinates.inclusion Y -
      SU2Coordinates.inclusion Y * SU2Coordinates.inclusion X := rfl

/-- Native su(2) tangent forms use exactly the already proved actual complement chart API. -/
theorem complementChartForm_su2_apply (K : Representative)
    (A : (p : Complement K) → TangentSpace (𝓡 3) p →L[ℝ] su2)
    (a : Complement K) (x u : ComplementCoordinates) :
    complementChartForm K (su2FormToMatrix (𝓡 3) A) a x u =
      (A ((extChartAt (𝓡 3) a).symm x)
        (mfderiv 𝓘(ℝ, ComplementCoordinates) (𝓡 3) (extChartAt (𝓡 3) a).symm x
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)) : Matrix2) := rfl

end KnotHolonomy.Dots.Development.ManifoldConnections
