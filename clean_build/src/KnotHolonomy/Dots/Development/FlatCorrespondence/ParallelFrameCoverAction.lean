import KnotHolonomy.Dots.Development.FlatCorrespondence.ParallelFrameCover

/-!
# Full SU2 right equivariance of genuine frame-cover transport

Each fixed right multiplication is continuous in the actual discrete-cover
topology. Native covering uniqueness yields equivariance of genuine continuous
path lifts and hence actual path-class monodromy. No joint continuity with the
ordinary nondiscrete SU2 parameter is asserted.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Filter Manifold Bundle unitInterval
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.ManifoldConnections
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

/-- The fixed full-group right action in the actual native cover carrier. -/
def parallelFrameCoverRight (e : (parallelFrameCoverCore C A U hU hPDE).TotalSpace) (h : SU2) :
    (parallelFrameCoverCore C A U hU hPDE).TotalSpace :=
  ⟨e.proj, ⟨discreteBundleValue (parallelFrameCoverCore C A U hU hPDE) e * h⟩⟩

@[simp] theorem parallelFrameCoverRight_proj
    (e : (parallelFrameCoverCore C A U hU hPDE).TotalSpace) (h : SU2) :
    (parallelFrameCoverRight C A U hU hPDE e h).proj = e.proj := rfl

/-- Actual native chart coordinates intertwine the fixed right action. -/
theorem parallelFrameCoverRight_localTriv (i : ι)
    (e : (parallelFrameCoverCore C A U hU hPDE).TotalSpace) (h : SU2) :
    ((parallelFrameCoverCore C A U hU hPDE).localTriv i
      (parallelFrameCoverRight C A U hU hPDE e h)).2 =
      ⟨((parallelFrameCoverCore C A U hU hPDE).localTriv i e).2.value * h⟩ := by
  apply DiscretePrimitiveFiber.ext
  change parallelFrameChange (U (C.indexAt e.proj)) (U i) e.proj *
    (discreteBundleValue (parallelFrameCoverCore C A U hU hPDE) e * h) =
    (parallelFrameChange (U (C.indexAt e.proj)) (U i) e.proj *
      discreteBundleValue (parallelFrameCoverCore C A U hU hPDE) e) * h
  exact (mul_assoc _ _ _).symm

/-- Continuity of each fixed right action follows through actual discrete charts. -/
theorem parallelFrameCoverRight_continuous (h : SU2) :
    Continuous (fun e => parallelFrameCoverRight C A U hU hPDE e h) := by
  apply continuous_discreteCurve_of_local_germs (parallelFrameCoverCore C A U hU hPDE)
  · exact (parallelFrameCoverCore C A U hU hPDE).continuous_proj
  · intro e i he
    have hc := discreteCurve_local_germ (parallelFrameCoverCore C A U hU hPDE)
      (fun z => z) continuous_id e i he
    filter_upwards [hc] with z hz
    rw [parallelFrameCoverRight_localTriv, parallelFrameCoverRight_localTriv, hz]

/-- Actual covering lifts commute with the full fixed right action, by native uniqueness. -/
theorem parallelFramePathLift_right {a z : M} (γ : Path a z) (g h : SU2) :
    (fun t => parallelFrameCoverRight C A U hU hPDE
      (discretePathLift (parallelFrameCoverCore C A U hU hPDE) γ g t) h) =
      discretePathLift (parallelFrameCoverCore C A U hU hPDE) γ (g * h) := by
  apply discretePathLift_unique (parallelFrameCoverCore C A U hU hPDE) γ (g * h)
  · exact (parallelFrameCoverRight_continuous C A U hU hPDE h).comp
      (discretePathLift (parallelFrameCoverCore C A U hU hPDE) γ g).continuous
  · intro t
    exact discretePathLift_projection _ γ g t
  · rw [discretePathLift_zero]
    rfl

/-- Actual path-class monodromy retains the full group's right equivariance. -/
theorem parallelFrameMonodromy_right {a z : M} (γ : Path.Homotopic.Quotient a z) (g h : SU2) :
    discreteMonodromyValue (parallelFrameCoverCore C A U hU hPDE) γ (g * h) =
      discreteMonodromyValue (parallelFrameCoverCore C A U hU hPDE) γ g * h := by
  induction γ using Path.Homotopic.Quotient.ind with | mk γ =>
  rw [discreteMonodromyValue_path, discreteMonodromyValue_path]
  have he := congrFun (parallelFramePathLift_right C A U hU hPDE γ g h) 1
  exact (congrArg (discreteBundleValue (parallelFrameCoverCore C A U hU hPDE)) he).symm

end KnotHolonomy.Dots.Development.FlatCorrespondence
