import KnotHolonomy.ProofExecution20261113.AdjointLocalReadoutLp
import KnotHolonomy.ProofExecution20261113.AdjointNativeGraph
import Mathlib.Topology.MetricSpace.Completion

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function Bundle Manifold Module MeasureTheory
open scoped BigOperators Topology ContDiff Manifold InnerProductSpace ENNReal
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.CFCMetricReadout
namespace KnotHolonomy.ProofExecution20261113.AdjointLocalCoreCompletion
universe u
run_cmd do let e ← IO.getStderr; e.putStrLn "B51:BEGIN:NOT_PASS"; e.flush

private theorem old_eq :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega) (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G) (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref) (degree k : ℕ) (hμ : ASDGeometry.MetricVolumeCondition G g μ) (r : ℕ) (bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel) (a : ASDGeometry.Complement G) (j : Fin (k + 1)), ∀ (c : ASDDomains.OrbifoldCore E J atlas g μ Aref Dref degree k), CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g Dref.val ASDDomains.coefficientBasis (fun _ => 1) c.val.val j.val = (fun q => CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis ((AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref c.val.val c.val.property.1 j.val) q)) := by
  intro K d G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ Aref Dref degree k hμ r bF a j
  intro c
  funext q
  have h := LiteralJetReadout.weightedJet_eq_smul_originalTensorReadout
    ASDAdjoint.AdjointModel g Dref.val ASDDomains.coefficientBasis (fun _ => 1)
    c.val.val j.val q
    (AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref c.val.val c.val.property.1 j.val q)
    (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g Aref Dref c.val.val c.val.property.1 j.val q).symm
  simpa only [one_smul] using h

run_cmd do let e ← IO.getStderr; e.putStrLn "B51:coreLocal_memLp:NOT_PASS"; e.flush
theorem coreLocal_memLp :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega) (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G) (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref) (degree k : ℕ) (hμ : ASDGeometry.MetricVolumeCondition G g μ) (r : ℕ) (bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel) (a : ASDGeometry.Complement G) (j : Fin (k + 1)), ∀ (c : ASDDomains.OrbifoldCore E J atlas g μ Aref Dref degree k), MemLp (AdjointTensorChartReadout.localReadout E J g a bF (AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref c.val.val c.val.property.1 j.val)) (2 : ℝ≥0∞) (LocalWeightedMatrixIBP.localWeightedVolume (AdjointTensorChartReadout.chartDomain E J a) (AdjointCoordinateDensity.density G g a)) := by
  intro K d G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ Aref Dref degree k hμ r bF a j
  intro c
  apply AdjointLocalReadoutLp.localReadout_memLp_of_old E J g a μ hμ bF ASDDomains.coefficientBasis
    _ (AdjointHigherCovariantJets.smoothJetTensor_smooth E J g Aref Dref c.val.val c.val.property.1 j.val)
  rw [← old_eq E J atlas g μ Aref Dref degree k hμ r bF a j c]
  exact c.val.property.2 j

def coreLocalLp :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega) (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G) (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref) (degree k : ℕ) (hμ : ASDGeometry.MetricVolumeCondition G g μ) (r : ℕ) (bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel) (a : ASDGeometry.Complement G) (j : Fin (k + 1)), ASDDomains.OrbifoldCore E J atlas g μ Aref Dref degree k → MeasureTheory.Lp (EuclideanSpace ℝ (TensorHSReadout.Index 4 r (CovariantSobolev.tensorRank degree j.val))) (2 : ℝ≥0∞) (LocalWeightedMatrixIBP.localWeightedVolume (AdjointTensorChartReadout.chartDomain E J a) (AdjointCoordinateDensity.density G g a)) := by
  intro K d G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ Aref Dref degree k hμ r bF a j
  exact fun c => (coreLocal_memLp E J atlas g μ Aref Dref degree k hμ r bF a j c).toLp (AdjointTensorChartReadout.localReadout E J g a bF (AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref c.val.val c.val.property.1 j.val))

run_cmd do let e ← IO.getStderr; e.putStrLn "B51:coreLocalLp_full_value:NOT_PASS"; e.flush
theorem coreLocalLp_full_value :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega) (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G) (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref) (degree k : ℕ) (hμ : ASDGeometry.MetricVolumeCondition G g μ) (r : ℕ) (bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel) (a : ASDGeometry.Complement G) (j : Fin (k + 1)), coreLocalLp E J atlas g μ Aref Dref degree k hμ r bF a j = fun c : ASDDomains.OrbifoldCore E J atlas g μ Aref Dref degree k => (coreLocal_memLp E J atlas g μ Aref Dref degree k hμ r bF a j c).toLp (AdjointTensorChartReadout.localReadout E J g a bF (AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref c.val.val c.val.property.1 j.val)) := by
  intro K d G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ Aref Dref degree k hμ r bF a j
  rfl

run_cmd do let e ← IO.getStderr; e.putStrLn "B51:coreLocalLp_lipschitz:NOT_PASS"; e.flush
theorem coreLocalLp_lipschitz :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega) (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G) (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref) (degree k : ℕ) (hμ : ASDGeometry.MetricVolumeCondition G g μ) (r : ℕ) (bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel) (a : ASDGeometry.Complement G) (j : Fin (k + 1)), LipschitzWith 1 (coreLocalLp E J atlas g μ Aref Dref degree k hμ r bF a j) := by
  intro K d G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ Aref Dref degree k hμ r bF a j
  apply LipschitzWith.of_dist_le_mul
  intro c d
  have hc : MemLp (fun q => CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis ((AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref c.val.val c.val.property.1 j.val) q)) (2 : ℝ≥0∞) μ := by
    rw [← old_eq E J atlas g μ Aref Dref degree k hμ r bF a j c]
    exact c.val.property.2 j
  have hd : MemLp (fun q => CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis ((AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref d.val.val d.val.property.1 j.val) q)) (2 : ℝ≥0∞) μ := by
    rw [← old_eq E J atlas g μ Aref Dref degree k hμ r bF a j d]
    exact d.val.property.2 j
  have hbound := AdjointLocalReadoutLp.eLpNorm_sub_localReadout_le_old E J g a μ hμ bF
    ASDDomains.coefficientBasis (AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref c.val.val c.val.property.1 j.val)
    (AdjointHigherCovariantJets.smoothJetTensor_smooth E J g Aref Dref c.val.val c.val.property.1 j.val) hc
    (AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref d.val.val d.val.property.1 j.val)
    (AdjointHigherCovariantJets.smoothJetTensor_smooth E J g Aref Dref d.val.val d.val.property.1 j.val) hd
  have hfinite : eLpNorm (fun q => ((fun q => CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis ((AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref c.val.val c.val.property.1 j.val) q))) q - ((fun q => CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis ((AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref d.val.val d.val.property.1 j.val) q))) q) (2 : ℝ≥0∞) μ ≠ ⊤ :=
    (hc.sub hd).eLpNorm_ne_top
  have hreal := ENNReal.toReal_mono hfinite hbound
  have hdist : dist (coreLocalLp E J atlas g μ Aref Dref degree k hμ r bF a j c) (coreLocalLp E J atlas g μ Aref Dref degree k hμ r bF a j d) ≤
      dist ((ASDDomains.jetMap E J atlas g μ Aref Dref degree k c) j)
        ((ASDDomains.jetMap E J atlas g μ Aref Dref degree k d) j) := by
    rw [dist_eq_norm, dist_eq_norm]
    change ‖(coreLocal_memLp E J atlas g μ Aref Dref degree k hμ r bF a j c).toLp (AdjointTensorChartReadout.localReadout E J g a bF (AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref c.val.val c.val.property.1 j.val)) -
      (coreLocal_memLp E J atlas g μ Aref Dref degree k hμ r bF a j d).toLp (AdjointTensorChartReadout.localReadout E J g a bF (AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref d.val.val d.val.property.1 j.val))‖ ≤
      ‖(c.val.property.2 j).toLp (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g Dref.val ASDDomains.coefficientBasis (fun _ => 1) c.val.val j.val) - (d.val.property.2 j).toLp (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g Dref.val ASDDomains.coefficientBasis (fun _ => 1) d.val.val j.val)‖
    rw [← MemLp.toLp_sub, ← MemLp.toLp_sub, MeasureTheory.Lp.norm_toLp, MeasureTheory.Lp.norm_toLp]
    simpa only [Pi.sub_def, old_eq E J atlas g μ Aref Dref degree k hμ r bF a j c, old_eq E J atlas g μ Aref Dref degree k hμ r bF a j d] using hreal
  change dist (coreLocalLp E J atlas g μ Aref Dref degree k hμ r bF a j c) (coreLocalLp E J atlas g μ Aref Dref degree k hμ r bF a j d) ≤ (1 : ℝ) * dist (ASDDomains.jetMap E J atlas g μ Aref Dref degree k c) (ASDDomains.jetMap E J atlas g μ Aref Dref degree k d)
  simpa only [one_mul] using hdist.trans
    (PiLp.dist_apply_le (ASDDomains.jetMap E J atlas g μ Aref Dref degree k c)
      (ASDDomains.jetMap E J atlas g μ Aref Dref degree k d) j)

def completionLocalLp :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega) (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G) (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref) (degree k : ℕ) (hμ : ASDGeometry.MetricVolumeCondition G g μ) (r : ℕ) (bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel) (a : ASDGeometry.Complement G) (j : Fin (k + 1)), ASDDomains.SobolevCompletion E J atlas g μ Aref Dref degree k → MeasureTheory.Lp (EuclideanSpace ℝ (TensorHSReadout.Index 4 r (CovariantSobolev.tensorRank degree j.val))) (2 : ℝ≥0∞) (LocalWeightedMatrixIBP.localWeightedVolume (AdjointTensorChartReadout.chartDomain E J a) (AdjointCoordinateDensity.density G g a)) := by
  intro K d G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ Aref Dref degree k hμ r bF a j
  exact UniformSpace.Completion.extension (coreLocalLp E J atlas g μ Aref Dref degree k hμ r bF a j)

run_cmd do let e ← IO.getStderr; e.putStrLn "B51:completionLocalLp_full_value:NOT_PASS"; e.flush
theorem completionLocalLp_full_value :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega) (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G) (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref) (degree k : ℕ) (hμ : ASDGeometry.MetricVolumeCondition G g μ) (r : ℕ) (bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel) (a : ASDGeometry.Complement G) (j : Fin (k + 1)), completionLocalLp E J atlas g μ Aref Dref degree k hμ r bF a j = UniformSpace.Completion.extension (coreLocalLp E J atlas g μ Aref Dref degree k hμ r bF a j) := by
  intro K d G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ Aref Dref degree k hμ r bF a j
  rfl

run_cmd do let e ← IO.getStderr; e.putStrLn "B51:completionLocalLp_coe:NOT_PASS"; e.flush
theorem completionLocalLp_coe :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega) (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G) (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref) (degree k : ℕ) (hμ : ASDGeometry.MetricVolumeCondition G g μ) (r : ℕ) (bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel) (a : ASDGeometry.Complement G) (j : Fin (k + 1)), ∀ (c : ASDDomains.OrbifoldCore E J atlas g μ Aref Dref degree k), completionLocalLp E J atlas g μ Aref Dref degree k hμ r bF a j (c : ASDDomains.SobolevCompletion E J atlas g μ Aref Dref degree k) = coreLocalLp E J atlas g μ Aref Dref degree k hμ r bF a j c := by
  intro K d G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ Aref Dref degree k hμ r bF a j
  intro c
  exact UniformSpace.Completion.extension_coe (coreLocalLp_lipschitz E J atlas g μ Aref Dref degree k hμ r bF a j).uniformContinuous c

run_cmd do let e ← IO.getStderr; e.putStrLn "B51:completionLocalLp_lipschitz:NOT_PASS"; e.flush
theorem completionLocalLp_lipschitz :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega) (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G) (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref) (degree k : ℕ) (hμ : ASDGeometry.MetricVolumeCondition G g μ) (r : ℕ) (bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel) (a : ASDGeometry.Complement G) (j : Fin (k + 1)), LipschitzWith 1 (completionLocalLp E J atlas g μ Aref Dref degree k hμ r bF a j) := by
  intro K d G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ Aref Dref degree k hμ r bF a j
  exact (coreLocalLp_lipschitz E J atlas g μ Aref Dref degree k hμ r bF a j).completion_extension

def sobolevLocalLp :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega) (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G) (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref) (degree k : ℕ) (hμ : ASDGeometry.MetricVolumeCondition G g μ) (r : ℕ) (bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel) (a : ASDGeometry.Complement G) (j : Fin (k + 1)), ASDDomains.Sobolev E J atlas g μ Aref Dref degree k → MeasureTheory.Lp (EuclideanSpace ℝ (TensorHSReadout.Index 4 r (CovariantSobolev.tensorRank degree j.val))) (2 : ℝ≥0∞) (LocalWeightedMatrixIBP.localWeightedVolume (AdjointTensorChartReadout.chartDomain E J a) (AdjointCoordinateDensity.density G g a)) := by
  intro K d G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ Aref Dref degree k hμ r bF a j
  exact fun x => completionLocalLp E J atlas g μ Aref Dref degree k hμ r bF a j ((AdjointNativeGraph.oldCompletionEquiv E J atlas g μ Aref Dref degree k).symm x)

run_cmd do let e ← IO.getStderr; e.putStrLn "B51:sobolevLocalLp_full_value:NOT_PASS"; e.flush
theorem sobolevLocalLp_full_value :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega) (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G) (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref) (degree k : ℕ) (hμ : ASDGeometry.MetricVolumeCondition G g μ) (r : ℕ) (bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel) (a : ASDGeometry.Complement G) (j : Fin (k + 1)), sobolevLocalLp E J atlas g μ Aref Dref degree k hμ r bF a j = fun x : ASDDomains.Sobolev E J atlas g μ Aref Dref degree k => completionLocalLp E J atlas g μ Aref Dref degree k hμ r bF a j ((AdjointNativeGraph.oldCompletionEquiv E J atlas g μ Aref Dref degree k).symm x) := by
  intro K d G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ Aref Dref degree k hμ r bF a j
  rfl

run_cmd do let e ← IO.getStderr; e.putStrLn "B51:sobolevLocalLp_ofCore:NOT_PASS"; e.flush
theorem sobolevLocalLp_ofCore :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega) (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G) (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref) (degree k : ℕ) (hμ : ASDGeometry.MetricVolumeCondition G g μ) (r : ℕ) (bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel) (a : ASDGeometry.Complement G) (j : Fin (k + 1)), ∀ (c : ASDDomains.OrbifoldCore E J atlas g μ Aref Dref degree k), sobolevLocalLp E J atlas g μ Aref Dref degree k hμ r bF a j (ASDDomains.ofCore E J atlas g μ Aref Dref degree k c) = coreLocalLp E J atlas g μ Aref Dref degree k hμ r bF a j c := by
  intro K d G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ Aref Dref degree k hμ r bF a j
  intro c
  have h : AdjointNativeGraph.oldCompletionEquiv E J atlas g μ Aref Dref degree k
      (c : ASDDomains.SobolevCompletion E J atlas g μ Aref Dref degree k) = ASDDomains.ofCore E J atlas g μ Aref Dref degree k c := by
    apply Subtype.ext
    exact UniformSpace.Completion.extension_coe
      (show Isometry (ASDDomains.jetMap E J atlas g μ Aref Dref degree k) from
        Isometry.of_dist_eq (fun _ _ => rfl)).uniformContinuous c
  change completionLocalLp E J atlas g μ Aref Dref degree k hμ r bF a j
    ((AdjointNativeGraph.oldCompletionEquiv E J atlas g μ Aref Dref degree k).symm
      (ASDDomains.ofCore E J atlas g μ Aref Dref degree k c)) = _
  rw [← h, IsometryEquiv.symm_apply_apply]
  exact completionLocalLp_coe E J atlas g μ Aref Dref degree k hμ r bF a j c

run_cmd do let e ← IO.getStderr; e.putStrLn "B51:sobolevLocalLp_lipschitz:NOT_PASS"; e.flush
theorem sobolevLocalLp_lipschitz :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega) (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G) (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref) (degree k : ℕ) (hμ : ASDGeometry.MetricVolumeCondition G g μ) (r : ℕ) (bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel) (a : ASDGeometry.Complement G) (j : Fin (k + 1)), LipschitzWith 1 (sobolevLocalLp E J atlas g μ Aref Dref degree k hμ r bF a j) := by
  intro K d G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ Aref Dref degree k hμ r bF a j
  change LipschitzWith 1 ((completionLocalLp E J atlas g μ Aref Dref degree k hμ r bF a j) ∘
    (AdjointNativeGraph.oldCompletionEquiv E J atlas g μ Aref Dref degree k).symm)
  simpa using (completionLocalLp_lipschitz E J atlas g μ Aref Dref degree k hμ r bF a j).comp
    (AdjointNativeGraph.oldCompletionEquiv E J atlas g μ Aref Dref degree k).symm.isometry.lipschitz

run_cmd do let e ← IO.getStderr; e.putStrLn "B51:SOURCE_EOF:NOT_PASS"; e.flush
end KnotHolonomy.ProofExecution20261113.AdjointLocalCoreCompletion
