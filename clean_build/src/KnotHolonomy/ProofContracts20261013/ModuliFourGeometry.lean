import KnotHolonomy.Dots.Development.GaugeGeometry.ManifoldGauge
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import Mathlib.Topology.Algebra.Module.Alternating.Basic

/-!
# Genuine smooth geometric inputs for the four-dimensional moduli construction

`CompletedPair` describes an actual boundaryless four-manifold and an actual
properly embedded oriented surface after cylindrical completion. It is NOT the
compact cobordism with boundary from task 07.04. That task must construct the
compact pair, collars, completion, and its identification with this data.

A metric is a smooth positive-definite tensor on the actual complement, not a
metric on the entire four-manifold: a cone metric need not extend smoothly
across the singular surface. Cone normal form, product ends, singular bundle
sectors, weighted Sobolev domains and the ASD equation remain separate work.
No desired Fredholm/regularity/compactification/gluing conclusion is a field.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry

namespace KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

abbrev Model (n : ℕ) := EuclideanSpace ℝ (Fin n)

section Tensors
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]

/-- Coordinate basis vectors pushed into the genuine tangent space by the
actual inverse-chart derivative. Regularity is required only on chart targets. -/
def chartFrame (a : M) (x : Model n) (i : Fin n) :
    TangentSpace (𝓡 n) ((extChartAt (𝓡 n) a).symm x) :=
  mfderiv 𝓘(ℝ, Model n) (𝓡 n) (extChartAt (𝓡 n) a).symm x
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm
      (EuclideanSpace.basisFun (Fin n) ℝ i))

/-- A smooth actual positive-definite tangent tensor. Its fields define a
metric; they do not encode any desired differential-operator conclusion. -/
structure SmoothMetric (M : Type*) [TopologicalSpace M] [ChartedSpace (Model n) M] where
  tensor : (p : M) → TangentSpace (𝓡 n) p →L[ℝ] TangentSpace (𝓡 n) p →L[ℝ] ℝ
  symmetric : ∀ p u v, tensor p u v = tensor p v u
  positive : ∀ p (v : TangentSpace (𝓡 n) p), v ≠ 0 → 0 < tensor p v v
  coefficients_smooth : ∀ (a : M) (i j : Fin n),
    ContDiffOn ℝ ∞
      (fun x : Model n => tensor ((extChartAt (𝓡 n) a).symm x)
        (chartFrame a x i) (chartFrame a x j))
      (extChartAt (𝓡 n) a).target

/-- An orientation specified by a genuine smooth nowhere-vanishing top form.
The form need not yet be the metric-normalized volume form. -/
structure SmoothOrientation (M : Type*) [TopologicalSpace M]
    [ChartedSpace (Model n) M] where
  topForm : (p : M) → ContinuousAlternatingMap ℝ (TangentSpace (𝓡 n) p) ℝ (Fin n)
  nonvanishing : ∀ p, topForm p ≠ 0
  coefficients_smooth : ∀ a : M,
    ContDiffOn ℝ ∞
      (fun x : Model n => topForm ((extChartAt (𝓡 n) a).symm x) (chartFrame a x))
      (extChartAt (𝓡 n) a).target

end Tensors

section CompletedPair
variable (W : Type*) [TopologicalSpace W] [T2Space W] [SecondCountableTopology W]
  [ChartedSpace (Model 4) W] [IsManifold (𝓡 4) ∞ W]
  (S : Type*) [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace (Model 2) S] [IsManifold (𝓡 2) ∞ S]

/-- Actual oriented embedded pair after attaching cylindrical ends. The closed
image is geometric input, not a substitute for compactification of ASD solutions. -/
structure CompletedPair
    (W : Type*) [TopologicalSpace W] [T2Space W] [SecondCountableTopology W]
    [ChartedSpace (Model 4) W] [IsManifold (𝓡 4) ∞ W]
    (S : Type*) [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace (Model 2) S] [IsManifold (𝓡 2) ∞ S] where
  surface : TauCeti.SmoothEmbedding (𝓡 2) (𝓡 4) ∞ S W
  surface_image_closed : IsClosed (Set.range surface)
  ambient_orientation : SmoothOrientation (n := 4) W
  surface_orientation : SmoothOrientation (n := 2) S

namespace CompletedPair
variable {W S}

/-- Remove the actual embedded surface, with the inherited open-manifold atlas. -/
def complementOpen (P : CompletedPair W S) : TopologicalSpace.Opens W :=
  ⟨(Set.range P.surface)ᶜ, P.surface_image_closed.isOpen_compl⟩

abbrev Complement (P : CompletedPair W S) := P.complementOpen

theorem complement_isManifold (P : CompletedPair W S) :
    IsManifold (𝓡 4) ∞ P.Complement := inferInstance

/-- The metric carrier on the genuine four-dimensional punctured space. No
smooth extension over the surface is imposed. -/
abbrev ComplementMetric (P : CompletedPair W S) := SmoothMetric (n := 4) P.Complement

/-- A smooth connection in the TRIVIAL SU(2) sector on the actual complement.
The nontrivial L ⊕ L⁻¹ sectors used in D.4 are not represented by this carrier. -/
def TrivialSU2Connection (P : CompletedPair W S) :=
  {A : TangentMatrixForm (𝓡 4) (M := P.Complement) //
    (∀ p u, A p u ∈ su2) ∧
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 4) P.Complement => A z.proj z.2)}

/-- The literal existing covariant derivative of a supplied trivial-sector form. -/
def trivialAdjointConnection (P : CompletedPair W S) (A : P.TrivialSU2Connection) :
    CovariantDerivative (𝓡 4) su2 (Bundle.Trivial P.Complement su2) :=
  nativeAdjointConnection (𝓡 4) A.1 A.2.1

/-- Basic smoothness of this actual derivative is already supplied by native
matrix calculus; no Sobolev or elliptic-regularity result is inferred. -/
theorem trivialAdjointConnection_smooth (P : CompletedPair W S)
    (A : P.TrivialSU2Connection) :
    CovariantDerivative.ContMDiffCovariantDerivative (P.trivialAdjointConnection A) ∞ :=
  nativeAdjointConnection_contMDiff (𝓡 4) A.1 A.2.1 A.2.2

end CompletedPair
end CompletedPair

end KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

