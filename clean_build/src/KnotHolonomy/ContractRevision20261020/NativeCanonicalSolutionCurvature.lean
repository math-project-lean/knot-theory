import KnotHolonomy.ContractRevision20261020.NativeOriginalCanonicalWeakFamily
import KnotHolonomy.ContractRevision20261020.NativeOriginalSolutionCurvature

/-! Actual curvature representation for each ORIGINAL solution. The first
tensor is fixed by the SAME original first Lp jet, and its weak derivative
property is proved from original core closure and original metric volume.
There is no additional derivative-admission hypothesis in the result. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeCanonicalSolutionCurvature
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open NativeOriginalCanonicalWeakFamily NativeOriginalSolutionCurvature

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
  (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
  (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)
  (hμ : ASDGeometry.MetricVolumeCondition G g μ) (m : ℕ) (hm : 2 ≤ m)

local instance nativeCanonicalCurvatureMeasurable : MeasurableSpace (ASDGeometry.Complement G) :=
  borel (ASDGeometry.Complement G)

def canonicalOriginalFirstTensor
    (u : ASDClosedGraph.OriginalConfiguration E J atlas g μ Aref Dref m) :
    ASDAdjoint.CovariantTensor E 2 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  exact (originalSobolev_canonicalWeakWitness E J atlas g μ Aref.val.val Dref hμ 1 (m-1) u).val
    ⟨1, by omega⟩

theorem canonicalOriginalFirstTensor_weakDerivative
    (u : ASDClosedGraph.OriginalConfiguration E J atlas g μ Aref Dref m) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    WeakCovariantDerivative ASDAdjoint.AdjointModel g Dref.val ASDDomains.coefficientBasis
      (originalPhysicalRepresentative E J atlas g μ Aref Dref m u)
      (canonicalOriginalFirstTensor E J atlas g μ Aref Dref hμ m hm u) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  exact originalPhysical_weakDerivative_canonicalFirst E J atlas g μ Aref.val.val Dref
    hμ 1 (m-1) (by omega) u (originalPhysicalRepresentative E J atlas g μ Aref Dref m u)
    (originalPhysicalRepresentative_realizes E J atlas g μ Aref Dref m u)

/-- Its coefficient function is the literal original first jet representative,
pointwise. The same tensor will be used in curvature convergence and energy. -/
theorem canonicalOriginalFirstTensor_weighted
    (u : ASDClosedGraph.OriginalConfiguration E J atlas g μ Aref Dref m) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    weightedTensor ASDAdjoint.AdjointModel g ASDDomains.coefficientBasis (fun _ => 1)
      (canonicalOriginalFirstTensor E J atlas g μ Aref Dref hμ m hm u) =
      (u.val ⟨1, by omega⟩ : ASDGeometry.Complement G → _) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  exact originalSobolev_canonicalWeakWitness_weighted E J atlas g μ Aref.val.val Dref
    hμ 1 (m-1) u ⟨1, by omega⟩

def canonicalOriginalSolutionCurvature
    (u : ASDClosedGraph.OriginalSolution E J atlas g μ Aref Dref m) :
    ASDClosedGraph.TwoForm E :=
  originalSolutionCurvature E J atlas g μ Aref Dref m u
    (canonicalOriginalFirstTensor E J atlas g μ Aref Dref hμ m hm u.val)

/-- Original metric volume and the actual order condition suffice for
the original physical curvature representation of this same original solution. -/
theorem canonicalOriginalSolutionCurvature_represents
    (u : ASDClosedGraph.OriginalSolution E J atlas g μ Aref Dref m) :
    ASDClosedGraph.OriginalCurvatureRepresents E J atlas g μ Aref Dref m u.val
      (canonicalOriginalSolutionCurvature E J atlas g μ Aref Dref hμ m hm u) :=
  originalSolutionCurvature_represents E J atlas g μ Aref Dref m u
    (canonicalOriginalFirstTensor E J atlas g μ Aref Dref hμ m hm u.val)
    (canonicalOriginalFirstTensor_weakDerivative E J atlas g μ Aref Dref hμ m hm u.val)

include hμ hm in
theorem originalSolution_has_genuine_curvature
    (u : ASDClosedGraph.OriginalSolution E J atlas g μ Aref Dref m) :
    ∃ F : ASDClosedGraph.TwoForm E,
      ASDClosedGraph.OriginalCurvatureRepresents E J atlas g μ Aref Dref m u.val F :=
  ⟨canonicalOriginalSolutionCurvature E J atlas g μ Aref Dref hμ m hm u,
    canonicalOriginalSolutionCurvature_represents E J atlas g μ Aref Dref hμ m hm u⟩

end KnotHolonomy.ContractRevision20261020.NativeCanonicalSolutionCurvature
