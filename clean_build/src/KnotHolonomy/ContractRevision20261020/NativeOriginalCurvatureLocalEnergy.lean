import KnotHolonomy.ContractRevision20261020.NativeAdjointLocalEnergy
import KnotHolonomy.ContractRevision20261020.NativeOriginalCurvatureBianchi
import KnotHolonomy.ContractRevision20261020.NativeScalarKappaEnergy

/-! The SAME original canonical physical curvature has locally integrable
intrinsic energy and locally integrable actual kappa density in the ORIGINAL
measure. This does not assert global tail or removed-surface integrability. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators
namespace KnotHolonomy.ContractRevision20261020.NativeOriginalCurvatureLocalEnergy
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open NativeCanonicalSolutionCurvature NativeOriginalCurvatureBianchi NativeOriginalASDCurvature
open NativeAdjointScalarEnergy NativeKappaEnergyIdentity
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
  (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
  (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)
  (m : ℕ) (hμ : ASDGeometry.MetricVolumeCondition G g μ) (hm : 2 ≤ m)
local instance nativeOriginalCurvatureEnergyMeasurable :
    MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
local instance nativeOriginalCurvatureEnergyBorel :
    BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩

theorem canonicalOriginalSolutionCurvature_energy_locallyIntegrable
    (u : ASDClosedGraph.OriginalSolution E J atlas g μ Aref Dref m) :
    LocallyIntegrable (fun q =>
      ‖ASDDomains.nativeTensorCoefficient E J g
        (fun p => (canonicalOriginalSolutionCurvature E J atlas g μ Aref Dref hμ m hm u p).toContinuousMultilinearMap)
        q‖^2) μ := by
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  exact actualAdjointEnergy_locallyIntegrable E J ASDDomains.coefficientBasis g μ hμ _
    (canonicalOriginalSolutionCurvature_weakBianchi E J atlas g μ Aref Dref m hμ hm u).2.1

theorem canonicalOriginalSolutionCurvature_energy_aestronglyMeasurable
    (u : ASDClosedGraph.OriginalSolution E J atlas g μ Aref Dref m) :
    AEStronglyMeasurable (fun q =>
      ‖ASDDomains.nativeTensorCoefficient E J g
        (fun p => (canonicalOriginalSolutionCurvature E J atlas g μ Aref Dref hμ m hm u p).toContinuousMultilinearMap)
        q‖^2) μ :=
  (canonicalOriginalSolutionCurvature_energy_locallyIntegrable E J atlas g μ Aref Dref m hμ hm u).aestronglyMeasurable

theorem canonicalOriginalSolutionCurvature_kappa_locallyIntegrable
    (u : ASDClosedGraph.OriginalSolution E J atlas g μ Aref Dref m) :
    LocallyIntegrable (ASDClosedGraph.curvatureKappaDensity E g
      (canonicalOriginalSolutionCurvature E J atlas g μ Aref Dref hμ m hm u)) μ := by
  have hE := canonicalOriginalSolutionCurvature_energy_locallyIntegrable E J atlas g μ Aref Dref m hμ hm u
  have hscaled := hE.smul ((8 * Real.pi^2 : ℝ)⁻¹)
  apply hscaled.congr
  filter_upwards [canonicalOriginalSolutionCurvature_asd E J atlas g μ Aref Dref m hμ hm u]
    with q hq
  rw [curvatureKappaDensity_eq_energy_of_ASD E J g _ q hq]
  change (8 * Real.pi^2 : ℝ)⁻¹ *
    ‖ASDDomains.nativeTensorCoefficient E J g
      (fun p => (canonicalOriginalSolutionCurvature E J atlas g μ Aref Dref hμ m hm u p).toContinuousMultilinearMap)
      q‖^2 = _
  simp only [div_eq_mul_inv]
  exact mul_comm _ _

theorem canonicalOriginalSolutionCurvature_kappa_integrable_compact
    (u : ASDClosedGraph.OriginalSolution E J atlas g μ Aref Dref m)
    (Q : Set (ASDGeometry.Complement G)) (hQ : IsCompact Q) :
    Integrable (ASDClosedGraph.curvatureKappaDensity E g
      (canonicalOriginalSolutionCurvature E J atlas g μ Aref Dref hμ m hm u)) (μ.restrict Q) :=
  (canonicalOriginalSolutionCurvature_kappa_locallyIntegrable E J atlas g μ Aref Dref m hμ hm u).integrableOn_isCompact hQ

end KnotHolonomy.ContractRevision20261020.NativeOriginalCurvatureLocalEnergy
