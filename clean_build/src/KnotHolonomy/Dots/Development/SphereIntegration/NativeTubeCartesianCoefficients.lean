import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeCartesianFrame
import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeCoveredOneForm

/-! Genuine Cartesian coefficients and connection derivatives of the actual pulled one-form. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Module Manifold Bundle
open scoped Manifold ContDiff Matrix.Norms.Elementwise
namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Literal pulled covector evaluated on the genuine true-speed/Cartesian frame. -/
def nativeTubeCoveredCartesianCoefficient (K : Representative) (n : ℕ)
    (α : (p : Complement K) → TangentSpace (𝓡 3) p →L[ℝ] V)
    (j : Fin 3) (x : nativeTubeSourceOpen K) : V :=
  nativeTubeCoveredOneForm K n α x (nativeTubeCartesianFrame K x j)

theorem nativeTubeCoveredCartesianCoefficient_zero (K : Representative) (n : ℕ)
    (α : (p : Complement K) → TangentSpace (𝓡 3) p →L[ℝ] V) (x : nativeTubeSourceOpen K) :
    nativeTubeCoveredCartesianCoefficient K n α 0 x = nativeTubeCoveredCoefficient K n α 0 x := rfl

theorem nativeTubeCoveredCartesianCoefficient_one (K : Representative) (n : ℕ)
    (α : (p : Complement K) → TangentSpace (𝓡 3) p →L[ℝ] V) (x : nativeTubeSourceOpen K) :
    nativeTubeCoveredCartesianCoefficient K n α 1 x =
      nativeTubeRotation K 0 x • nativeTubeCoveredCoefficient K n α 1 x -
      nativeTubeRotation K 1 x • nativeTubeCoveredCoefficient K n α 2 x := by
  rw [nativeTubeCoveredCartesianCoefficient, nativeTubeCartesianFrame_one, map_sub, map_smul, map_smul]
  rfl

theorem nativeTubeCoveredCartesianCoefficient_two (K : Representative) (n : ℕ)
    (α : (p : Complement K) → TangentSpace (𝓡 3) p →L[ℝ] V) (x : nativeTubeSourceOpen K) :
    nativeTubeCoveredCartesianCoefficient K n α 2 x =
      nativeTubeRotation K 1 x • nativeTubeCoveredCoefficient K n α 1 x +
      nativeTubeRotation K 0 x • nativeTubeCoveredCoefficient K n α 2 x := by
  rw [nativeTubeCoveredCartesianCoefficient, nativeTubeCartesianFrame_two, map_add, map_smul, map_smul]
  rfl

/-- Actual coefficient smoothness follows from the genuine smooth Hom-section and native Cartesian fields. -/
theorem nativeTubeCoveredCartesianCoefficient_contMDiff (K : Representative) (n : ℕ)
    (α : ConeSmoothOneForm K V) (j : Fin 3) :
    ContMDiff sourceModel 𝓘(ℝ, V) ∞ (nativeTubeCoveredCartesianCoefficient K n α j) := by
  have h := (nativeSmoothOneForm_evaluation_contMDiff (nativeTubeCoveredSmoothOneForm K n α)).comp
    (nativeTubeCartesianFrame_contMDiff K j)
  exact (contMDiff_trivial_section_iff sourceModel V _).mp h

/-- The actual covered native connection, evaluated along a genuine Cartesian source vector. -/
def nativeTubeCoveredCartesianDerivative (K : Representative) (n : ℕ)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p u, A p u ∈ su2)
    (f : nativeTubeSourceOpen K → HilbertSU2) (x : nativeTubeSourceOpen K) (i : Fin 3) : HilbertSU2 :=
  hilbertNativeAdjointConnection sourceModel (nativeTubeCoveredMatrix K n A)
    (nativeTubeCoveredMatrix_su2 K n A hA) f x (nativeTubeCartesianFrame K x i)

theorem nativeTubeCoveredCartesianDerivative_zero (K : Representative) (n : ℕ)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p u, A p u ∈ su2)
    (f : nativeTubeSourceOpen K → HilbertSU2) (x : nativeTubeSourceOpen K) :
    nativeTubeCoveredCartesianDerivative K n A hA f x 0 = nativeTubeCoveredDerivative K n A hA f x 0 := rfl

theorem nativeTubeCoveredCartesianDerivative_one (K : Representative) (n : ℕ)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p u, A p u ∈ su2)
    (f : nativeTubeSourceOpen K → HilbertSU2) (x : nativeTubeSourceOpen K) :
    nativeTubeCoveredCartesianDerivative K n A hA f x 1 =
      nativeTubeRotation K 0 x • nativeTubeCoveredDerivative K n A hA f x 1 -
      nativeTubeRotation K 1 x • nativeTubeCoveredDerivative K n A hA f x 2 := by
  rw [nativeTubeCoveredCartesianDerivative, nativeTubeCartesianFrame_one, map_sub, map_smul, map_smul]
  rfl

theorem nativeTubeCoveredCartesianDerivative_two (K : Representative) (n : ℕ)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p u, A p u ∈ su2)
    (f : nativeTubeSourceOpen K → HilbertSU2) (x : nativeTubeSourceOpen K) :
    nativeTubeCoveredCartesianDerivative K n A hA f x 2 =
      nativeTubeRotation K 1 x • nativeTubeCoveredDerivative K n A hA f x 1 +
      nativeTubeRotation K 0 x • nativeTubeCoveredDerivative K n A hA f x 2 := by
  rw [nativeTubeCoveredCartesianDerivative, nativeTubeCartesianFrame_two, map_add, map_smul, map_smul]
  rfl

end KnotHolonomy.Dots.Development.SphereIntegration
