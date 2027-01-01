import KnotHolonomy.ContractRevision20261029.OriginalWeightAxisCoverEnergy
import KnotHolonomy.ContractRevision20261020.NativeNormalChartVolume
import KnotHolonomy.ContractRevision20261021.LocalMetricCoordinates

/-!
Exact original physical measure, not merely equivalence of null sets.
The SAME normal-coordinate density is positive across the original axis;
the original measure pushes to that density, and actual scalar integrability
transfers with the full density factor. No regularity output is assumed.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261029.OriginalWeightAxisPhysicalMeasure
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261020.NativeAxisCurvatureUniqueness
open KnotHolonomy.ContractRevision20261020.NativeNormalChartVolume
open KnotHolonomy.ContractRevision20261020.NativeNormalComplementChart
open KnotHolonomy.ContractRevision20261020.NativeConeVolumeDeterminant
open KnotHolonomy.ContractRevision20261020.NativeRiemannianPartialChartMeasure
open KnotHolonomy.ContractRevision20261020.NativeRiemannianParameterGram
open KnotHolonomy.ContractRevision20261021.LocalMetricCoordinates
open KnotHolonomy.ContractRevision20261029.OriginalWeightAxisCoverEnergy

/-- Positive definiteness of the SAME original surface metric, in its
actual ordered tangent basis, supplies strict density positivity on-axis. -/
theorem actualSurfaceGram_posDef
    (b : SmoothMetric (n := 2) (Model 2)) (z : Model 4) :
    (actualSurfaceGram b z).PosDef := by
  let x := ASDGeometry.baseCoordinates z
  let e : Module.Basis (Fin 2) ℝ (TangentSpace (𝓡 2) x) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toLinearEquiv
  have he : actualSurfaceGram b z = basisTangentGram b x e := by
    ext i j
    simp only [basisTangentGram,LinearMap.BilinForm.toMatrix_apply,e,Module.Basis.map_apply]
    rfl
  rw [he]
  exact basisTangentGram_posDef b x e

theorem actualNormalSurfaceDensity_pos (nu : ℕ) (hnu : 0 < nu)
    (b : SmoothMetric (n := 2) (Model 2)) (z : Model 4) :
    0 < actualNormalSurfaceDensity nu b z :=
  div_pos (Real.sqrt_pos.mpr (actualSurfaceGram_posDef b z).det_pos) (by exact_mod_cast hnu)

theorem normalLogEnergy_measurable : Measurable normalLogEnergy := by
  unfold normalLogEnergy
  fun_prop

theorem normalLogEnergy_nonneg (z : Model 4) : 0 ≤ normalLogEnergy z := by
  unfold normalLogEnergy
  positivity

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
local instance : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
local instance : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩

/-- Literal original normal-chart pushforward with its actual surface
density divided by nu. Valid on the entire original punctured chart. -/
theorem actualNormalChartMeasure_eq
    (nu : ℕ) (hnu : 0 < nu) (D : ASDGeometry.MetricData G)
    (hD : ASDGeometry.ConeNormalForm G nu D)
    (mu : ASDGeometry.VolumeMeasure G) (hmu : ASDGeometry.MetricVolumeCondition G D.metric mu)
    (q0 : ASDGeometry.Complement G) (s : Completion.Surface d) :
    let e := actualNormalComplementChart G (D.normalCharts s) q0
    (actualPartialChartMeasure G mu e).restrict e.source =
      (volume.withDensity (fun z => ENNReal.ofReal
        (actualNormalSurfaceDensity nu (D.surfaceMetrics s) z))).restrict e.source := by
  letI := G.ambientCharts; letI := G.ambientManifold
  dsimp only
  let e := actualNormalComplementChart G (D.normalCharts s) q0
  rw [actualPartialChartMeasure_eq G D.metric mu hmu e
    (actualNormalComplementChart_contMDiffOn G (D.normalCharts s) q0)]
  rw [restrict_withDensity e.open_source.measurableSet,
    restrict_withDensity e.open_source.measurableSet]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem e.open_source.measurableSet] with z hz
  rw [actualNormalComplementChart_gram G nu D hD q0 s z hz,
    actualConeGram_sqrt_det nu hnu (D.surfaceMetrics s) (D.normalConnections s) z
      ((mem_actualNormalComplementChart_source G (D.normalCharts s) q0 z).mp hz).2]
  rfl

/-- Forward integrability transfer retains the density factor, so it is
stronger than the already known equivalence of null sets. -/
theorem actualNormalChart_integrable_transfer
    (nu : ℕ) (hnu : 0 < nu) (D : ASDGeometry.MetricData G)
    (hD : ASDGeometry.ConeNormalForm G nu D)
    (mu : ASDGeometry.VolumeMeasure G) (hmu : ASDGeometry.MetricVolumeCondition G D.metric mu)
    (q0 : ASDGeometry.Complement G) (s : Completion.Surface d)
    (f : Model 4 → ℝ) (hf : Measurable f) :
    let e := actualNormalComplementChart G (D.normalCharts s) q0
    IntegrableOn (fun q => f (e.symm q)) e.target mu →
      IntegrableOn (fun z => actualNormalSurfaceDensity nu (D.surfaceMetrics s) z * f z)
        e.source := by
  dsimp only
  let e := actualNormalComplementChart G (D.normalCharts s) q0
  intro h
  have he : AEMeasurable e.symm (mu.restrict e.target) :=
    e.continuousOn_invFun.aemeasurable e.open_target.measurableSet
  have hm : Integrable f (actualPartialChartMeasure G mu e) :=
    (integrable_map_measure hf.aestronglyMeasurable he).mpr h
  have hr := hm.restrict (s := e.source)
  rw [actualNormalChartMeasure_eq G nu hnu D hD mu hmu q0 s,
    restrict_withDensity e.open_source.measurableSet] at hr
  have hDens : Measurable (fun z => ENNReal.ofReal
      (actualNormalSurfaceDensity nu (D.surfaceMetrics s) z)) :=
    (actualNormalSurfaceDensity_continuous nu (D.surfaceMetrics s)).measurable.ennreal_ofReal
  have ht := (integrable_withDensity_iff_integrable_smul' hDens
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))).mp hr
  simpa only [IntegrableOn,e,
    ENNReal.toReal_ofReal (actualNormalSurfaceDensity_nonneg nu (D.surfaceMetrics s) _),
    smul_eq_mul] using ht

#print axioms actualSurfaceGram_posDef
#print axioms actualNormalSurfaceDensity_pos
#print axioms actualNormalChartMeasure_eq
#print axioms actualNormalChart_integrable_transfer
end KnotHolonomy.ContractRevision20261029.OriginalWeightAxisPhysicalMeasure
