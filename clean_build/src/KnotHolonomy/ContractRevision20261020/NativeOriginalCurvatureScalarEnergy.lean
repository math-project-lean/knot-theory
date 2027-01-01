import KnotHolonomy.ContractRevision20261020.NativeOriginalCurvatureLocalEnergy
import KnotHolonomy.ContractRevision20261020.NativeCurvatureMetricBounds

/-! Global scalar-energy consumers for the SAME original solution and
the SAME canonical curvature. The original first jet is already L2; the
remaining inputs here are the global L4 estimate and the SAME reference
curvature's scalar energy, to be supplied by the geometric estimates.
No preferred-frame vector measurability of Fref is required. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261020.NativeOriginalCurvatureScalarEnergy
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open NativeCanonicalSolutionCurvature NativeOriginalSolutionCurvature
open NativeOriginalCanonicalJetConvergence NativeOriginalASDCurvature
open NativeOriginalCurvatureLocalEnergy NativeKappaEnergyIdentity NativeCurvatureMetricBounds
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
  (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
  (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)
  (m : ℕ) (hμ : ASDGeometry.MetricVolumeCondition G g μ) (hm : 2 ≤ m)
local instance nativeOriginalScalarEnergyMeasurable :
    MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)

theorem canonicalOriginalSolutionCurvature_energy_integrable_of_global_estimates
    (u : ASDClosedGraph.OriginalSolution E J atlas g μ Aref Dref m)
    (ha : MemLp (ASDDomains.nativeTensorCoefficient E J g
      (originalPhysicalRepresentative E J atlas g μ Aref Dref m u.val)) 4 μ)
    (hFref : Integrable (fun q => ‖ASDDomains.nativeTensorCoefficient E J g
      (fun p => (referenceCurvature E J atlas g μ Aref Dref m u p).toContinuousMultilinearMap)
      q‖^2) μ) :
    Integrable (fun q => ‖ASDDomains.nativeTensorCoefficient E J g
      (fun p => (canonicalOriginalSolutionCurvature E J atlas g μ Aref Dref hμ m hm u p).toContinuousMultilinearMap)
      q‖^2) μ := by
  have hda := canonicalOriginalFirst_coefficient_memLp E J atlas g μ Aref Dref m hμ hm u.val
  have hda2 := (memLp_two_iff_integrable_sq_norm hda.aestronglyMeasurable).mp hda
  have ha4 : Integrable (fun q => ‖ASDDomains.nativeTensorCoefficient E J g
      (originalPhysicalRepresentative E J atlas g μ Aref Dref m u.val) q‖^4) μ :=
    ha.integrable_norm_pow (by norm_num)
  have hbound := ((hFref.const_mul 4).add (hda2.const_mul 8)).add (ha4.const_mul 16)
  apply hbound.mono'
    (canonicalOriginalSolutionCurvature_energy_aestronglyMeasurable E J atlas g μ Aref Dref m hμ hm u)
  apply Filter.Eventually.of_forall
  intro q
  have hnonneg : (0 : ℝ) ≤ ‖ASDDomains.nativeTensorCoefficient E J g
      (fun p => (canonicalOriginalSolutionCurvature E J atlas g μ Aref Dref hμ m hm u p).toContinuousMultilinearMap)
      q‖^2 := sq_nonneg _
  rw [Real.norm_of_nonneg hnonneg]
  simp only [Pi.add_apply]
  exact actualWeakCurvature_nativeCoefficient_sq_bound E J g
    (originalPhysicalRepresentative E J atlas g μ Aref Dref m u.val)
    (canonicalOriginalFirstTensor E J atlas g μ Aref Dref hμ m hm u.val)
    (referenceCurvature E J atlas g μ Aref Dref m u) q

theorem canonicalOriginalSolutionCurvature_kappa_integrable_of_global_estimates
    (u : ASDClosedGraph.OriginalSolution E J atlas g μ Aref Dref m)
    (ha : MemLp (ASDDomains.nativeTensorCoefficient E J g
      (originalPhysicalRepresentative E J atlas g μ Aref Dref m u.val)) 4 μ)
    (hFref : Integrable (fun q => ‖ASDDomains.nativeTensorCoefficient E J g
      (fun p => (referenceCurvature E J atlas g μ Aref Dref m u p).toContinuousMultilinearMap)
      q‖^2) μ) :
    Integrable (ASDClosedGraph.curvatureKappaDensity E g
      (canonicalOriginalSolutionCurvature E J atlas g μ Aref Dref hμ m hm u)) μ :=
  curvatureKappaDensity_integrable_of_ASD_scalarEnergy E J g μ _
    (canonicalOriginalSolutionCurvature_asd E J atlas g μ Aref Dref m hμ hm u)
    (canonicalOriginalSolutionCurvature_energy_integrable_of_global_estimates E J atlas g μ Aref Dref m hμ hm u ha hFref)

theorem canonicalOriginalSolutionCurvature_kappaRelation_of_global_estimates
    (u : ASDClosedGraph.OriginalSolution E J atlas g μ Aref Dref m)
    (ha : MemLp (ASDDomains.nativeTensorCoefficient E J g
      (originalPhysicalRepresentative E J atlas g μ Aref Dref m u.val)) 4 μ)
    (hFref : Integrable (fun q => ‖ASDDomains.nativeTensorCoefficient E J g
      (fun p => (referenceCurvature E J atlas g μ Aref Dref m u p).toContinuousMultilinearMap)
      q‖^2) μ) :
    ASDClosedGraph.OriginalKappaRelation E J atlas g μ Aref Dref m u.val
      (∫ q, ASDClosedGraph.curvatureKappaDensity E g
        (canonicalOriginalSolutionCurvature E J atlas g μ Aref Dref hμ m hm u) q ∂μ) :=
  ⟨canonicalOriginalSolutionCurvature E J atlas g μ Aref Dref hμ m hm u,
    canonicalOriginalSolutionCurvature_represents E J atlas g μ Aref Dref hμ m hm u,
    canonicalOriginalSolutionCurvature_kappa_integrable_of_global_estimates E J atlas g μ Aref Dref m hμ hm u ha hFref,
    rfl⟩

end KnotHolonomy.ContractRevision20261020.NativeOriginalCurvatureScalarEnergy
