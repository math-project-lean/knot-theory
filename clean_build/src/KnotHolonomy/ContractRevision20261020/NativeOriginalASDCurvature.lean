import KnotHolonomy.ContractRevision20261020.NativeOriginalLocalCurvature
import KnotHolonomy.ContractRevision20261020.NativeCompactChartGlobalization

/-! The SAME actual canonical original curvature both physically represents
the original completed solution and is globally ASD in the original measure.
Only original metric volume and the original order condition are required. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261020.NativeOriginalASDCurvature
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open NativeCanonicalSolutionCurvature NativeOriginalLocalCurvature NativeMetricVolume

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
  (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
  (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)
  (m : ℕ) (hμ : ASDGeometry.MetricVolumeCondition G g μ) (hm : 2 ≤ m)

local instance nativeOriginalGlobalASDMeasurable : MeasurableSpace (ASDGeometry.Complement G) :=
  borel (ASDGeometry.Complement G)

theorem canonicalOriginalSolutionCurvature_asd
    (u : ASDClosedGraph.OriginalSolution E J atlas g μ Aref Dref m) :
    ∀ᵐ x ∂μ, ASDClosedGraph.selfDualPart E g
      (canonicalOriginalSolutionCurvature E J atlas g μ Aref Dref hμ m hm u) x = 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  exact actualAdjoint_ae_of_compact_nativeChart_restrict G μ E J
    (fun x => ASDClosedGraph.selfDualPart E g
      (canonicalOriginalSolutionCurvature E J atlas g μ Aref Dref hμ m hm u) x = 0)
    (canonicalOriginalSolutionCurvature_asd_restricted E J atlas g μ Aref Dref m hμ hm u)

include hμ hm in
theorem originalSolution_has_same_genuine_asd_curvature
    (u : ASDClosedGraph.OriginalSolution E J atlas g μ Aref Dref m) :
    ∃ F : ASDClosedGraph.TwoForm E,
      ASDClosedGraph.OriginalCurvatureRepresents E J atlas g μ Aref Dref m u.val F ∧
      ∀ᵐ x ∂μ, ASDClosedGraph.selfDualPart E g F x = 0 :=
  ⟨canonicalOriginalSolutionCurvature E J atlas g μ Aref Dref hμ m hm u,
    canonicalOriginalSolutionCurvature_represents E J atlas g μ Aref Dref hμ m hm u,
    canonicalOriginalSolutionCurvature_asd E J atlas g μ Aref Dref m hμ hm u⟩

end KnotHolonomy.ContractRevision20261020.NativeOriginalASDCurvature
