import KnotHolonomy.ProofExecution20261113.AdjointLocalReadoutDistance
import KnotHolonomy.ProofExecution20261113.AdjointLocalCoreCompletion
import Mathlib.MeasureTheory.Function.LpSpace.Basic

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
namespace KnotHolonomy.ProofExecution20261113.AdjointLocalCompletionDistance
universe u
run_cmd do let e ← IO.getStderr; e.putStrLn "B52:BEGIN:NOT_PASS"; e.flush

def restrictedComponent :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega) (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G) (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref) (degree k : ℕ) (hμ : ASDGeometry.MetricVolumeCondition G g μ) (r : ℕ) (bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel) (a : ASDGeometry.Complement G) (j : Fin (k + 1)), ASDDomains.Sobolev E J atlas g μ Aref Dref degree k → MeasureTheory.Lp (CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) degree j.val) (2 : ℝ≥0∞) (μ.restrict ((extChartAt (𝓡 4) a).source ∩ (extChartAt (𝓡 4) a) ⁻¹' (AdjointTensorChartReadout.chartDomain E J a))) := by
  intro K d G E J
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ Aref Dref degree k hμ r bF a j
  exact fun x => (MeasureTheory.Lp.LpToLpOfMeasureLeSMul (p := (2 : ℝ≥0∞)) (μ := μ.restrict ((extChartAt (𝓡 4) a).source ∩ (extChartAt (𝓡 4) a) ⁻¹' (AdjointTensorChartReadout.chartDomain E J a))) (ν := μ) (c := (1 : ℝ≥0∞)) (by simp) (by simpa only [one_smul] using (Measure.restrict_le_self : μ.restrict ((extChartAt (𝓡 4) a).source ∩ (extChartAt (𝓡 4) a) ⁻¹' (AdjointTensorChartReadout.chartDomain E J a)) ≤ μ))) (x.val j)

run_cmd do let e ← IO.getStderr; e.putStrLn "B52:restrictedComponent_full_value:NOT_PASS"; e.flush
theorem restrictedComponent_full_value :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega) (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G) (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref) (degree k : ℕ) (hμ : ASDGeometry.MetricVolumeCondition G g μ) (r : ℕ) (bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel) (a : ASDGeometry.Complement G) (j : Fin (k + 1)), restrictedComponent E J atlas g μ Aref Dref degree k hμ r bF a j = fun x : ASDDomains.Sobolev E J atlas g μ Aref Dref degree k => (MeasureTheory.Lp.LpToLpOfMeasureLeSMul (p := (2 : ℝ≥0∞)) (μ := μ.restrict ((extChartAt (𝓡 4) a).source ∩ (extChartAt (𝓡 4) a) ⁻¹' (AdjointTensorChartReadout.chartDomain E J a))) (ν := μ) (c := (1 : ℝ≥0∞)) (by simp) (by simpa only [one_smul] using (Measure.restrict_le_self : μ.restrict ((extChartAt (𝓡 4) a).source ∩ (extChartAt (𝓡 4) a) ⁻¹' (AdjointTensorChartReadout.chartDomain E J a)) ≤ μ))) (x.val j) := by
  intro K d G E J
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ Aref Dref degree k hμ r bF a j
  rfl

run_cmd do let e ← IO.getStderr; e.putStrLn "B52:restrictedComponent_continuous:NOT_PASS"; e.flush
theorem restrictedComponent_continuous :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega) (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G) (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref) (degree k : ℕ) (hμ : ASDGeometry.MetricVolumeCondition G g μ) (r : ℕ) (bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel) (a : ASDGeometry.Complement G) (j : Fin (k + 1)), Continuous (restrictedComponent E J atlas g μ Aref Dref degree k hμ r bF a j) := by
  intro K d G E J
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ Aref Dref degree k hμ r bF a j
  rw [restrictedComponent_full_value]
  apply Continuous.comp (ContinuousLinearMap.continuous _)
  exact (PiLp.continuous_apply (2 : ℝ≥0∞)
    (fun i : Fin (k + 1) => MeasureTheory.Lp
      (CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) degree i.val)
      (2 : ℝ≥0∞) μ) j).comp continuous_subtype_val


-- The restriction of a global quotient represented by f is the restricted quotient.
private theorem restrict_toLp {α V : Type*} [MeasurableSpace α]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {μ : Measure α} (D : Set α)
    (f : α → V) (hf : MemLp f (2 : ℝ≥0∞) μ) :
    (MeasureTheory.Lp.LpToLpOfMeasureLeSMul (p := (2 : ℝ≥0∞))
      (μ := μ.restrict D) (ν := μ) (c := (1 : ℝ≥0∞)) (by simp)
      (by simpa only [one_smul] using (Measure.restrict_le_self : μ.restrict D ≤ μ)))
      (hf.toLp f) = (hf.restrict D).toLp f := by
  apply MeasureTheory.Lp.ext
  filter_upwards [MeasureTheory.Lp.coeFn_LpToLpOfMeasureLeSMul
      (p := (2 : ℝ≥0∞)) (μ := μ.restrict D) (ν := μ) (c := (1 : ℝ≥0∞))
      (by simp) (by simpa only [one_smul] using
        (Measure.restrict_le_self : μ.restrict D ≤ μ)) (hf.toLp f),
    ae_restrict_of_ae (MemLp.coeFn_toLp hf), MemLp.coeFn_toLp (hf.restrict D)] with x hx hy hz
  exact hx.trans (hy.trans hz.symm)

private theorem old_weighted_eq :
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


run_cmd do let e ← IO.getStderr; e.putStrLn "B52:core_pair:NOT_PASS"; e.flush
private theorem core_pair :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega) (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G) (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref) (degree k : ℕ) (hμ : ASDGeometry.MetricVolumeCondition G g μ) (r : ℕ) (bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel) (a : ASDGeometry.Complement G) (j : Fin (k + 1)), ∀ (c d : ASDDomains.OrbifoldCore E J atlas g μ Aref Dref degree k),
    dist (AdjointLocalCoreCompletion.coreLocalLp E J atlas g μ Aref Dref degree k hμ r bF a j c)
      (AdjointLocalCoreCompletion.coreLocalLp E J atlas g μ Aref Dref degree k hμ r bF a j d) =
    dist (restrictedComponent E J atlas g μ Aref Dref degree k hμ r bF a j
      (ASDDomains.ofCore E J atlas g μ Aref Dref degree k c))
      (restrictedComponent E J atlas g μ Aref Dref degree k hμ r bF a j
      (ASDDomains.ofCore E J atlas g μ Aref Dref degree k d)) := by
  intro K d G E J
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ Aref Dref degree k hμ r bF a j
  intro c d
  classical
  have hc : MemLp (fun q => CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis ((AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref c.val.val c.val.property.1 j.val) q)) (2 : ℝ≥0∞) μ := by
    rw [← old_weighted_eq E J atlas g μ Aref Dref degree k hμ r bF a j c]
    exact c.val.property.2 j
  have hd : MemLp (fun q => CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis ((AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref d.val.val d.val.property.1 j.val) q)) (2 : ℝ≥0∞) μ := by
    rw [← old_weighted_eq E J atlas g μ Aref Dref degree k hμ r bF a j d]
    exact d.val.property.2 j
  have heq := AdjointLocalReadoutDistance.eLpNorm_sub_localReadout_eq_old_restrict E J g a μ hμ bF
    ASDDomains.coefficientBasis (AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref c.val.val c.val.property.1 j.val)
    (AdjointHigherCovariantJets.smoothJetTensor_smooth E J g Aref Dref c.val.val c.val.property.1 j.val) hc
    (AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref d.val.val d.val.property.1 j.val)
    (AdjointHigherCovariantJets.smoothJetTensor_smooth E J g Aref Dref d.val.val d.val.property.1 j.val) hd
  rw [dist_eq_norm, dist_eq_norm]
  change ‖(AdjointLocalCoreCompletion.coreLocal_memLp E J atlas g μ Aref Dref degree k hμ r bF a j c).toLp
      (AdjointTensorChartReadout.localReadout E J g a bF (AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref c.val.val c.val.property.1 j.val)) -
    (AdjointLocalCoreCompletion.coreLocal_memLp E J atlas g μ Aref Dref degree k hμ r bF a j d).toLp
      (AdjointTensorChartReadout.localReadout E J g a bF (AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref d.val.val d.val.property.1 j.val))‖ =
    ‖(MeasureTheory.Lp.LpToLpOfMeasureLeSMul (p := (2 : ℝ≥0∞))
      (μ := μ.restrict ((extChartAt (𝓡 4) a).source ∩ (extChartAt (𝓡 4) a) ⁻¹' (AdjointTensorChartReadout.chartDomain E J a)))
      (ν := μ) (c := (1 : ℝ≥0∞)) (by simp) (by simpa only [one_smul] using
        (Measure.restrict_le_self : μ.restrict ((extChartAt (𝓡 4) a).source ∩ (extChartAt (𝓡 4) a) ⁻¹' (AdjointTensorChartReadout.chartDomain E J a)) ≤ μ)))
      ((c.val.property.2 j).toLp (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g Dref.val ASDDomains.coefficientBasis (fun _ => 1) c.val.val j.val)) -
    (MeasureTheory.Lp.LpToLpOfMeasureLeSMul (p := (2 : ℝ≥0∞))
      (μ := μ.restrict ((extChartAt (𝓡 4) a).source ∩ (extChartAt (𝓡 4) a) ⁻¹' (AdjointTensorChartReadout.chartDomain E J a)))
      (ν := μ) (c := (1 : ℝ≥0∞)) (by simp) (by simpa only [one_smul] using
        (Measure.restrict_le_self : μ.restrict ((extChartAt (𝓡 4) a).source ∩ (extChartAt (𝓡 4) a) ⁻¹' (AdjointTensorChartReadout.chartDomain E J a)) ≤ μ)))
      ((d.val.property.2 j).toLp (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g Dref.val ASDDomains.coefficientBasis (fun _ => 1) d.val.val j.val))‖
  rw [restrict_toLp, restrict_toLp, ← MemLp.toLp_sub, ← MemLp.toLp_sub,
    MeasureTheory.Lp.norm_toLp, MeasureTheory.Lp.norm_toLp]
  congr 1
  simpa only [Pi.sub_def, old_weighted_eq E J atlas g μ Aref Dref degree k hμ r bF a j c,
    old_weighted_eq E J atlas g μ Aref Dref degree k hμ r bF a j d] using heq

run_cmd do let e ← IO.getStderr; e.putStrLn "B52:sobolevLocalLp_dist_restrictedComponent:NOT_PASS"; e.flush
theorem sobolevLocalLp_dist_restrictedComponent :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega) (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G) (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref) (degree k : ℕ) (hμ : ASDGeometry.MetricVolumeCondition G g μ) (r : ℕ) (bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel) (a : ASDGeometry.Complement G) (j : Fin (k + 1)), ∀ (x y : ASDDomains.Sobolev E J atlas g μ Aref Dref degree k), dist (AdjointLocalCoreCompletion.sobolevLocalLp E J atlas g μ Aref Dref degree k hμ r bF a j x) (AdjointLocalCoreCompletion.sobolevLocalLp E J atlas g μ Aref Dref degree k hμ r bF a j y) = dist (restrictedComponent E J atlas g μ Aref Dref degree k hμ r bF a j x) (restrictedComponent E J atlas g μ Aref Dref degree k hμ r bF a j y) := by
  intro K d G E J
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ Aref Dref degree k hμ r bF a j
  intro x y
  let e := AdjointNativeGraph.oldCompletionEquiv E J atlas g μ Aref Dref degree k
  let F := AdjointLocalCoreCompletion.completionLocalLp E J atlas g μ Aref Dref degree k hμ r bF a j
  let R := restrictedComponent E J atlas g μ Aref Dref degree k hμ r bF a j
  have hF : Continuous F := (AdjointLocalCoreCompletion.completionLocalLp_lipschitz E J atlas g μ Aref Dref degree k hμ r bF a j).continuous
  have hR : Continuous R := restrictedComponent_continuous E J atlas g μ Aref Dref degree k hμ r bF a j
  have h : ∀ ξ η : ASDDomains.SobolevCompletion E J atlas g μ Aref Dref degree k,
      dist (F ξ) (F η) = dist (R (e ξ)) (R (e η)) := by
    intro ξ η
    induction ξ, η using UniformSpace.Completion.induction_on₂ with
    | hp =>
      apply isClosed_eq <;> fun_prop
    | ih c d =>
      have hec : e (c : ASDDomains.SobolevCompletion E J atlas g μ Aref Dref degree k) =
          ASDDomains.ofCore E J atlas g μ Aref Dref degree k c := by
        apply Subtype.ext
        exact UniformSpace.Completion.extension_coe
          (show Isometry (ASDDomains.jetMap E J atlas g μ Aref Dref degree k) from
            Isometry.of_dist_eq (fun _ _ => rfl)).uniformContinuous c
      have hed : e (d : ASDDomains.SobolevCompletion E J atlas g μ Aref Dref degree k) =
          ASDDomains.ofCore E J atlas g μ Aref Dref degree k d := by
        apply Subtype.ext
        exact UniformSpace.Completion.extension_coe
          (show Isometry (ASDDomains.jetMap E J atlas g μ Aref Dref degree k) from
            Isometry.of_dist_eq (fun _ _ => rfl)).uniformContinuous d
      rw [hec, hed]
      change dist (AdjointLocalCoreCompletion.completionLocalLp E J atlas g μ Aref Dref degree k hμ r bF a j (c : ASDDomains.SobolevCompletion E J atlas g μ Aref Dref degree k))
        (AdjointLocalCoreCompletion.completionLocalLp E J atlas g μ Aref Dref degree k hμ r bF a j (d : ASDDomains.SobolevCompletion E J atlas g μ Aref Dref degree k)) = _
      rw [AdjointLocalCoreCompletion.completionLocalLp_coe, AdjointLocalCoreCompletion.completionLocalLp_coe]
      exact core_pair E J atlas g μ Aref Dref degree k hμ r bF a j c d
  simpa [AdjointLocalCoreCompletion.sobolevLocalLp_full_value, e, F, R] using h (e.symm x) (e.symm y)

run_cmd do let e ← IO.getStderr; e.putStrLn "B52:SOURCE_EOF:NOT_PASS"; e.flush
end KnotHolonomy.ProofExecution20261113.AdjointLocalCompletionDistance
