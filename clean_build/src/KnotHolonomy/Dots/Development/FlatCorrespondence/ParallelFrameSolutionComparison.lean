import KnotHolonomy.Dots.Development.FlatCorrespondence.ParallelFrameRealCurve
import KnotHolonomy.Dots.Development.FlatCorrespondence.MatrixODEUniqueness

/-! Actual full matrix ODE uniqueness identifies covering holonomy with any
genuine identity-initial parallel solution along a differentiable real curve. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Filter Manifold Bundle unitInterval
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {ι : Type*} (C : SimplyConnectedOpenCover M ι)
  (A : TangentMatrixForm 𝓘(ℝ, E) (M := M)) (U : ι → M → SU2)
  (hU : ∀ i x, x ∈ C.baseSet i →
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Matrix2) (fun y => (U i y : Matrix2)) x)
  (hPDE : ∀ i x, x ∈ C.baseSet i → ∀ v : TangentSpace 𝓘(ℝ, E) x,
    mvfderiv 𝓘(ℝ, E) (fun y => (U i y : Matrix2)) x v = -(A x v * (U i x : Matrix2)))

/-- Full matrix equality with any actual supplied parallel solution. Covering
transport itself was constructed independently from the proved local frames. -/
theorem parallelFrameRealTransport_eq_solution
    (hA : ∀ x v, A x v ∈ su2) (γ : C(ℝ, M))
    (hγ : MDifferentiable 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ) (Q : ℝ → Matrix2)
    (hQ : ∀ t, HasDerivAt Q (-(A (γ t) (realCurveTangent 𝓘(ℝ, E) γ t) * Q t)) t)
    (hinit : Q 0 = 1) (t : ℝ) :
    (parallelFrameRealTransport C A U hU hPDE γ t : Matrix2) = Q t := by
  apply Eq.symm
  apply matrixODE_solution_unique (convex_univ : Convex ℝ (univ : Set ℝ))
    (fun s => A (γ s) (realCurveTangent 𝓘(ℝ, E) γ s))
    (fun s => (parallelFrameRealTransport C A U hU hPDE γ s : Matrix2)) Q
    (fun s _ => hA _ _) (fun s _ =>
      (parallelFrameRealTransport_hasDerivAt C A U hU hPDE γ (hγ s)).hasDerivWithinAt)
    (fun s _ => (parallelFrameRealTransport C A U hU hPDE γ s).property)
    (fun s _ => (hQ s).hasDerivWithinAt) (mem_univ 0) ?_ (mem_univ t)
  rw [hinit, parallelFrameRealTransport_zero]
  rfl

/-- The actual full holonomy endpoint equals that of the genuine matrix solution. -/
theorem parallelFrameTransport_eq_parallelSolution
    (hA : ∀ x v, A x v ∈ su2) (γ : C(ℝ, M))
    (hγ : MDifferentiable 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ) (Q : ℝ → Matrix2)
    (hQ : ∀ t, HasDerivAt Q (-(A (γ t) (realCurveTangent 𝓘(ℝ, E) γ t) * Q t)) t)
    (hinit : Q 0 = 1) :
    (parallelFrameTransport C A U hU hPDE ⟦frameRealCurvePath γ⟧ : Matrix2) = Q 1 := by
  rw [← parallelFrameRealTransport_one]
  exact parallelFrameRealTransport_eq_solution C A U hU hPDE hA γ hγ Q hQ hinit 1

end KnotHolonomy.Dots.Development.FlatCorrespondence
