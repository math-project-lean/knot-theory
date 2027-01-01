import KnotHolonomy.ContractRevision20261020.NativeReferenceCurvatureFromSolution
import KnotHolonomy.ContractRevision20261020.NativeCurvatureUniqueness
import KnotHolonomy.ContractRevision20261020.PositiveWeightPhysicalRepresentatives
import KnotHolonomy.ContractRevision20261020.NativeSharpCommutatorBound

/-! Fix the actual representative, actual reference curvature and actual
polynomial curvature for one original solution.  The remaining weak derivative
input is the literal original weak derivative, ready for the completion-limit
theorem.  All later energy and axis estimates use this one resulting F. -/
noncomputable section
open Set Function Bundle Manifold MeasureTheory
open scoped Topology Manifold ContDiff BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000

namespace KnotHolonomy.ContractRevision20261020.NativeOriginalSolutionCurvature
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDDomains
open NativeWeakCurvatureConstruction NativeCurvatureUniqueness
open NativeReferenceCurvatureFromSolution NativeMetricCoordinates
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
  (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
  (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val) (m : ℕ)

local instance : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)

/-- The literal inverse of the actual metric coefficient map, applied to
the zero jet of this original unweighted completed configuration. -/
def originalPhysicalRepresentative
    (u : ASDClosedGraph.OriginalConfiguration E J atlas g μ Aref Dref m) :
    ASDAdjoint.CovariantTensor E 1 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  exact fun q => actualTensorFromMetricCoefficients AdjointModel
    (V := Fiber E) g coefficientBasis q 1
    ((zeroJet E J atlas g μ Aref.val.val Dref 1 (m - 1) u) q)

theorem originalPhysicalRepresentative_realizes
    (u : ASDClosedGraph.OriginalConfiguration E J atlas g μ Aref Dref m) :
    PhysicalRealization E J atlas g μ Aref.val.val Dref 1 (m - 1) (fun _ => 1) u
      (originalPhysicalRepresentative E J atlas g μ Aref Dref m u) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  apply Filter.Eventually.of_forall
  intro q
  ext ⟨index, i⟩
  change 1 * CovariantSobolev.metricFiberCoefficient AdjointModel coefficientBasis q
    (actualTensorFromMetricCoefficients AdjointModel (V := Fiber E) g coefficientBasis q 1
      ((zeroJet E J atlas g μ Aref.val.val Dref 1 (m - 1) u) q)
      (fun j => CovariantSobolev.metricFrame g q (index j))) i = _
  rw [one_mul, actualTensorFromMetricCoefficients_coefficients]
  simp only [Pi.smul_apply, one_smul]

theorem originalPhysicalRepresentative_ae_eq
    (u : ASDClosedGraph.OriginalConfiguration E J atlas g μ Aref Dref m)
    (a : ASDAdjoint.CovariantTensor E 1)
    (ha : PhysicalRealization E J atlas g μ Aref.val.val Dref 1 (m - 1)
      (fun _ => 1) u a) :
    ∀ᵐ q ∂μ, originalPhysicalRepresentative E J atlas g μ Aref Dref m u q = a q :=
  NativePhysicalRepresentatives.physicalRealization_ae_unique
    E J atlas g μ Aref.val.val Dref 1 (m - 1) (fun _ => 1) u _ a
    (originalPhysicalRepresentative_realizes E J atlas g μ Aref Dref m u) ha

/-- Recovery from an actual original solution, with no separate nonempty
core assumption. Pointwise uniqueness below removes dependence on that choice. -/
def referenceCurvature
    (u : ASDClosedGraph.OriginalSolution E J atlas g μ Aref Dref m) :
    ASDClosedGraph.TwoForm E :=
  Classical.choose (referenceCurvature_from_originalSolution E J Aref Dref atlas g μ m u)

theorem referenceCurvature_represents
    (u : ASDClosedGraph.OriginalSolution E J atlas g μ Aref Dref m) :
    ASDClosedGraph.CurvatureRepresents E Aref.val.val
      (referenceCurvature E J atlas g μ Aref Dref m u) :=
  Classical.choose_spec (referenceCurvature_from_originalSolution E J Aref Dref atlas g μ m u)

theorem referenceCurvature_eq_of_represents
    (u : ASDClosedGraph.OriginalSolution E J atlas g μ Aref Dref m)
    (Fref : ASDClosedGraph.TwoForm E)
    (hFref : ASDClosedGraph.CurvatureRepresents E Aref.val.val Fref) :
    referenceCurvature E J atlas g μ Aref Dref m u = Fref :=
  curvatureRepresents_unique E Aref.val.val _ Fref
    (referenceCurvature_represents E J atlas g μ Aref Dref m u) hFref

theorem referenceCurvature_independent_solution
    (u v : ASDClosedGraph.OriginalSolution E J atlas g μ Aref Dref m) :
    referenceCurvature E J atlas g μ Aref Dref m u =
      referenceCurvature E J atlas g μ Aref Dref m v :=
  referenceCurvature_eq_of_represents E J atlas g μ Aref Dref m u _
    (referenceCurvature_represents E J atlas g μ Aref Dref m v)

/-- One actual F, using this same zero-jet representative and the same da. -/
def originalSolutionCurvature
    (u : ASDClosedGraph.OriginalSolution E J atlas g μ Aref Dref m)
    (da : ASDAdjoint.CovariantTensor E 2) : ASDClosedGraph.TwoForm E :=
  actualWeakCurvature E
    (originalPhysicalRepresentative E J atlas g μ Aref Dref m u.val) da
    (referenceCurvature E J atlas g μ Aref Dref m u)

/-- This is the exact constructor for the physical curvature relation;
its weak derivative premise is supplied by completion closedness, not by
replacing the original native weak relation with a new one. -/
theorem originalSolutionCurvature_represents
    (u : ASDClosedGraph.OriginalSolution E J atlas g μ Aref Dref m)
    (da : ASDAdjoint.CovariantTensor E 2)
    (hda : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      CovariantWeakSobolev.WeakCovariantDerivative AdjointModel g Dref.val coefficientBasis
        (originalPhysicalRepresentative E J atlas g μ Aref Dref m u.val) da) :
    ASDClosedGraph.OriginalCurvatureRepresents E J atlas g μ Aref Dref m u.val
      (originalSolutionCurvature E J atlas g μ Aref Dref m u da) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  exact ⟨originalPhysicalRepresentative E J atlas g μ Aref Dref m u.val,
    da, referenceCurvature E J atlas g μ Aref Dref m u,
    originalPhysicalRepresentative_realizes E J atlas g μ Aref Dref m u.val,
    hda, referenceCurvature_represents E J atlas g μ Aref Dref m u,
    actualWeakCurvature_identity E μ _ da _⟩

theorem originalSolutionCurvature_norm_bound_two
    (u : ASDClosedGraph.OriginalSolution E J atlas g μ Aref Dref m)
    (da : ASDAdjoint.CovariantTensor E 2) (q : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ X Y : TangentSpace (𝓡 4) q,
    ‖originalSolutionCurvature E J atlas g μ Aref Dref m u da q ![X, Y]‖ ≤
      ‖referenceCurvature E J atlas g μ Aref Dref m u q ![X, Y]‖ +
        ‖da q ![X, Y]‖ + ‖da q ![Y, X]‖ +
        2 * ‖originalPhysicalRepresentative E J atlas g μ Aref Dref m u.val q ![X]‖ *
          ‖originalPhysicalRepresentative E J atlas g μ Aref Dref m u.val q ![Y]‖ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro X Y
  exact NativeSharpCommutatorBound.actualWeakCurvature_norm_bound_two E J _ da _ q X Y

#print axioms originalPhysicalRepresentative_realizes
#print axioms referenceCurvature_represents
#print axioms originalSolutionCurvature_represents

end KnotHolonomy.ContractRevision20261020.NativeOriginalSolutionCurvature
