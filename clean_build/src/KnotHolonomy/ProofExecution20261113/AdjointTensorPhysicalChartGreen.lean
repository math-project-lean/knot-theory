import KnotHolonomy.ProofExecution20261113.AdjointTensorChartGreen
import KnotHolonomy.ProofExecution20261113.MetricVolumeChartRestriction
import KnotHolonomy.ProofExecution20261113.AdjointFirstTensorSmooth
import KnotHolonomy.ProofExecution20261113.AdjointConnectionLocalRegularity

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function Bundle Manifold MeasureTheory
open scoped BigOperators Topology ContDiff Manifold InnerProductSpace ENNReal
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open ASDSectors ASDAdjoint
run_cmd do let e ← IO.getStderr; e.putStrLn "B46:BEGIN:NOT_PASS"; e.flush
namespace KnotHolonomy.ProofExecution20261113.AdjointTensorPhysicalChartGreen
universe u

theorem chart_domain_preimage :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ (a : ASDGeometry.Complement G), ((extChartAt (𝓡 4) a).source ∩ (extChartAt (𝓡 4) a) ⁻¹' (AdjointTensorChartReadout.chartDomain E J a)) = ((extChartAt (𝓡 4) a).source ∩ (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).baseSet) := by
  intro K d G E J
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro a
  ext q
  constructor
  · rintro ⟨hq, hchart⟩
    refine ⟨hq, ?_⟩
    have hinv := (extChartAt (𝓡 4) a).left_inv hq
    have hb := hchart.2
    change (extChartAt (𝓡 4) a).symm ((extChartAt (𝓡 4) a) q) ∈
      (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).baseSet at hb
    simpa only [hinv] using hb
  · rintro ⟨hq, hb⟩
    refine ⟨hq, ?_, ?_⟩
    · exact (extChartAt (𝓡 4) a).map_source hq
    · change (extChartAt (𝓡 4) a).symm ((extChartAt (𝓡 4) a) q) ∈
        (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).baseSet
      simpa only [(extChartAt (𝓡 4) a).left_inv hq] using hb

run_cmd do let e ← IO.getStderr; e.putStrLn "B46:STEP1:NOT_PASS"; e.flush

theorem chartPairings_aestronglyMeasurable :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ {r : ℕ} (g : ASDGeometry.Metric G) (A : E.NativeConnection) (D : ASDAdjoint.NativeAdjointConnection E J A) (a : ASDGeometry.Complement G) (bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel) (p : ℕ), ∀ (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p) (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T) (ψ : Model 4 → EuclideanSpace ℝ (TensorHSReadout.Index 4 r (p + 1))) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ (AdjointTensorChartReadout.chartDomain E J a)), AEStronglyMeasurable (fun z => inner ℝ ((AdjointTensorChartReadout.localReadout E J g a bF (AdjointFirstCovariantTensor.firstTensor E J g D.val T hT)) z) (ψ z)) (LocalWeightedMatrixIBP.localWeightedVolume (AdjointTensorChartReadout.chartDomain E J a) (AdjointCoordinateDensity.density G g a)) ∧ AEStronglyMeasurable (fun z => inner ℝ ((AdjointTensorChartReadout.localReadout E J g a bF T) z) ((AdjointTensorChartGreen.chartAdjoint E J g A D a bF p ψ) z)) (LocalWeightedMatrixIBP.localWeightedVolume (AdjointTensorChartReadout.chartDomain E J a) (AdjointCoordinateDensity.density G g a)) := by
  intro K d G E J
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro r g A D a bF p T hT ψ hψ hc hs
  have hfirst := AdjointFirstTensorSmooth.firstTensor_smooth E J g D.val T hT
    (AdjointConnectionLocalRegularity.nativeAdjointConnection_contMDiffOn E J A D)
  have hU := AdjointTensorLocalOperator.chartDomain_isOpen E J a
  have hleft := (AdjointTensorChartReadout.localReadout_smooth E J g a bF _ hfirst).continuousOn.inner (𝕜 := ℝ)
    hψ.continuous.continuousOn
  have hadj := (AdjointTensorChartGreen.chartAdjoint_smooth_compact_support E J g A D a bF p ψ hψ hc hs).1
  have hright := (AdjointTensorChartReadout.localReadout_smooth E J g a bF T hT).continuousOn.inner (𝕜 := ℝ)
    hadj.continuous.continuousOn
  constructor
  · exact AEStronglyMeasurable.mono_ac (MeasureTheory.withDensity_absolutelyContinuous _ _)
      (hleft.aestronglyMeasurable hU.measurableSet)
  · exact AEStronglyMeasurable.mono_ac (MeasureTheory.withDensity_absolutelyContinuous _ _)
      (hright.aestronglyMeasurable hU.measurableSet)

run_cmd do let e ← IO.getStderr; e.putStrLn "B46:STEP2:NOT_PASS"; e.flush

theorem firstTensor_physical_chart_green :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ {r : ℕ} (g : ASDGeometry.Metric G) (A : E.NativeConnection) (D : ASDAdjoint.NativeAdjointConnection E J A) (a : ASDGeometry.Complement G) (bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel) (p : ℕ), ∀ (μ : ASDGeometry.VolumeMeasure G), ASDGeometry.MetricVolumeCondition G g μ → ∀ (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p) (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T) (ψ : Model 4 → EuclideanSpace ℝ (TensorHSReadout.Index 4 r (p + 1))) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ (AdjointTensorChartReadout.chartDomain E J a)), (∫ q, inner ℝ ((AdjointTensorChartReadout.localReadout E J g a bF (AdjointFirstCovariantTensor.firstTensor E J g D.val T hT)) ((extChartAt (𝓡 4) a) q)) (ψ ((extChartAt (𝓡 4) a) q)) ∂(μ.restrict ((extChartAt (𝓡 4) a).source ∩ (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).baseSet))) = ∫ q, inner ℝ ((AdjointTensorChartReadout.localReadout E J g a bF T) ((extChartAt (𝓡 4) a) q)) ((AdjointTensorChartGreen.chartAdjoint E J g A D a bF p ψ) ((extChartAt (𝓡 4) a) q)) ∂(μ.restrict ((extChartAt (𝓡 4) a).source ∩ (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).baseSet)) := by
  intro K d G E J
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro r g A D a bF p μ hμ T hT ψ hψ hc hs
  have hU := AdjointTensorLocalOperator.chartDomain_isOpen E J a
  have hsub : AdjointTensorChartReadout.chartDomain E J a ⊆ (extChartAt (𝓡 4) a).target :=
    fun _ hz => hz.1
  have hmeas := chartPairings_aestronglyMeasurable E J g A D a bF p T hT ψ hψ hc hs
  have hl := MetricVolumeChartRestriction.integral_metricVolume_chart_restrict_open
    g a μ hμ (AdjointTensorChartReadout.chartDomain E J a) hU hsub
    (fun z => inner ℝ ((AdjointTensorChartReadout.localReadout E J g a bF
      (AdjointFirstCovariantTensor.firstTensor E J g D.val T hT)) z) (ψ z)) hmeas.1
  have hr := MetricVolumeChartRestriction.integral_metricVolume_chart_restrict_open
    g a μ hμ (AdjointTensorChartReadout.chartDomain E J a) hU hsub
    (fun z => inner ℝ ((AdjointTensorChartReadout.localReadout E J g a bF T) z)
      ((AdjointTensorChartGreen.chartAdjoint E J g A D a bF p ψ) z)) hmeas.2
  rw [chart_domain_preimage E J a] at hl hr
  exact hl.trans ((AdjointTensorChartGreen.firstTensor_chart_weighted_green E J g A D a bF p T hT ψ hψ hc hs).trans hr.symm)

run_cmd do let e ← IO.getStderr; e.putStrLn "B46:STEP3:NOT_PASS"; e.flush

run_cmd do let e ← IO.getStderr; e.putStrLn "B46:SOURCE_EOF:NOT_PASS"; e.flush
end KnotHolonomy.ProofExecution20261113.AdjointTensorPhysicalChartGreen
