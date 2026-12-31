import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAffineMeasure
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryNativeNormIntegration

noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAffineMeasure
open scoped Topology ENNReal ContDiff Manifold
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 150000
set_option linter.style.haveILetI false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryOriginalAffineVolume

/-- The original MetricVolumeCondition supplies the exact measured affine
ordinary chart required by the completed rank-one physical rows. The measure,
normalization L, determinant, density and physical inverse chart are unchanged. -/
theorem same_original_metric_volume_supplies_its_actual_affine_physical_measure
    {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (g : ASDGeometry.Metric G)
    (μ : ASDGeometry.VolumeMeasure G) (hvol : ASDGeometry.MetricVolumeCondition G g μ) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel P
    ∀ (a : P) (L : Model 4 ≃L[ℝ] Model 4) (O : Set (Model 4)), IsOpen O →
    let c := extChartAt (𝓡 4) a
    let coord := fun x : Model 4 => c a + L x
    let qMap := fun x : Model 4 => c.symm (coord x)
    let jac := |LinearMap.det L.toLinearEquiv.toLinearMap|
    let ρ := fun x => jac * AdjointCoordinateDensity.density G g a (coord x)
    let Ω := c.source ∩ c ⁻¹' (coord '' O)
    (∀ x ∈ O, coord x ∈ c.target) →
    0 < jac ∧ ContDiffOn ℝ ∞ ρ O ∧ (∀ x ∈ O, 0 < ρ x) ∧
      Measure.map qMap ((volume.restrict O).withDensity (fun x => ENNReal.ofReal (ρ x))) =
        μ.restrict Ω := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro P
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro a L O hO c coord qMap jac ρ Ω hsub
  have hjac : 0 < jac := abs_pos.mpr L.toLinearEquiv.isUnit_det'.ne_zero
  have hcoord : ContDiff ℝ ∞ coord := contDiff_const.add L.contDiff
  have hρ : ContDiffOn ℝ ∞ ρ O :=
    contDiffOn_const.mul
      ((AdjointCoordinateDensity.density_contDiffOn g a).comp hcoord.contDiffOn hsub)
  refine ⟨hjac,hρ,(fun x hx => mul_pos hjac (AdjointCoordinateDensity.density_pos g a _ (hsub x hx))),?_⟩
  let e := actualAffineCoordinateEquiv (c a) L
  let W := coord '' O
  let ν := ((volume : Measure (Model 4)).restrict W).withDensity
    (fun z => ENNReal.ofReal (AdjointCoordinateDensity.density G g a z))
  let phys := ((volume : Measure (Model 4)).restrict O).withDensity
    (fun x => ENNReal.ofReal (ρ x))
  have hW : IsOpen W := e.isOpenMap O hO
  have hWt : W ⊆ c.target := by
    rintro _ ⟨x,hx,rfl⟩
    exact hsub x hx
  have hΩ : MeasurableSet Ω :=
    ((continuousOn_extChartAt a).isOpen_inter_preimage (isOpen_extChartAt_source a) hW).measurableSet
  have hChart : Measure.map c (μ.restrict Ω) = ν :=
    MetricVolumeChartRestriction.metricVolume_map_restrict_open g a μ hvol W hW hWt
  have hc : AEMeasurable c (μ.restrict Ω) :=
    (MetricVolumeChartRestriction.chart_aemeasurable_restrict_source a μ).mono_measure
      (Measure.restrict_mono Set.inter_subset_left le_rfl)
  have hsym : AEMeasurable c.symm ν :=
    (((continuousOn_extChartAt_symm a).mono hWt).aemeasurable hW.measurableSet).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have hSymChart : AEMeasurable c.symm (Measure.map c (μ.restrict Ω)) := by
    rw [hChart]
    exact hsym
  have hBack : Measure.map c.symm ν = μ.restrict Ω := by
    rw [← hChart,AEMeasurable.map_map_of_aemeasurable hSymChart hc]
    have hIdentity : (c.symm ∘ c) =ᵐ[μ.restrict Ω] id := by
      filter_upwards [ae_restrict_mem hΩ] with q hq
      exact c.left_inv hq.1
    rw [Measure.map_congr hIdentity,Measure.map_id]
  have hAffine : Measure.map coord phys = ν := by
    have hDensity : (fun x => ENNReal.ofReal (ρ x)) =
        (fun x => ENNReal.ofReal jac *
          ENNReal.ofReal (AdjointCoordinateDensity.density G g a (e x))) := by
      funext x
      exact ENNReal.ofReal_mul hjac.le
    change Measure.map e (((volume : Measure (Model 4)).restrict O).withDensity
        (fun x => ENNReal.ofReal (ρ x))) = _
    rw [hDensity]
    exact same_affine_coordinate_pushes_its_actual_restricted_density (c a) L O
      (fun z => ENNReal.ofReal (AdjointCoordinateDensity.density G g a z))
  have hSymAffine : AEMeasurable c.symm (Measure.map coord phys) := by
    rw [hAffine]
    exact hsym
  have hMap := AEMeasurable.map_map_of_aemeasurable hSymAffine hcoord.continuous.measurable.aemeasurable
  change Measure.map (c.symm ∘ coord) phys = μ.restrict Ω
  exact hMap.symm.trans ((congrArg (Measure.map c.symm) hAffine).trans hBack)

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryOriginalAffineVolume
