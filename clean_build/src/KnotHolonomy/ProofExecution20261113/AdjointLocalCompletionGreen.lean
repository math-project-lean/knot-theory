import KnotHolonomy.ProofExecution20261113.AdjointLocalCoreCompletion
import KnotHolonomy.ProofExecution20261113.AdjointTensorChartGreen
import KnotHolonomy.ProofExecution20261113.LocalWeightedLpTests
import Mathlib.MeasureTheory.Function.L2Space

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
namespace KnotHolonomy.ProofExecution20261113.AdjointLocalCompletionGreen
universe u
run_cmd do let e ← IO.getStderr; e.putStrLn "B53:BEGIN:NOT_PASS"; e.flush

run_cmd do let e ← IO.getStderr; e.putStrLn "B53:COMPLETION:NOT_PASS"; e.flush
theorem completionLocalLp_green :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega) (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G) (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref) (degree k : ℕ) (hμ : ASDGeometry.MetricVolumeCondition G g μ) (r : ℕ) (bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel) (a : ASDGeometry.Complement G), ∀ (j : ℕ) (hj : j + 1 < k + 1), ∀ (x : ASDDomains.SobolevCompletion E J atlas g μ Aref Dref degree k) (ψ : Model 4 → EuclideanSpace ℝ (TensorHSReadout.Index 4 r (CovariantSobolev.tensorRank degree j + 1))) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ (AdjointTensorChartReadout.chartDomain E J a)), (∫ z, inner ℝ ((AdjointLocalCoreCompletion.completionLocalLp E J atlas g μ Aref Dref degree k hμ r bF a (⟨j + 1, hj⟩ : Fin (k + 1)) x) z) (ψ z) ∂(LocalWeightedMatrixIBP.localWeightedVolume (AdjointTensorChartReadout.chartDomain E J a) (AdjointCoordinateDensity.density G g a))) = ∫ z, inner ℝ ((AdjointLocalCoreCompletion.completionLocalLp E J atlas g μ Aref Dref degree k hμ r bF a (⟨j, Nat.lt_trans (Nat.lt_succ_self j) hj⟩ : Fin (k + 1)) x) z) (AdjointTensorChartGreen.chartAdjoint E J g Aref Dref a bF (CovariantSobolev.tensorRank degree j) ψ z) ∂(LocalWeightedMatrixIBP.localWeightedVolume (AdjointTensorChartReadout.chartDomain E J a) (AdjointCoordinateDensity.density G g a)) := by
  intro K d G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ Aref Dref degree k hμ r bF a j hj x ψ hψ hc hs
  let U := AdjointTensorChartReadout.chartDomain E J a
  let ρ := AdjointCoordinateDensity.density G g a
  have hU : IsOpen U := AdjointTensorLocalOperator.chartDomain_isOpen E J a
  have hρ : ContDiffOn ℝ ∞ ρ U :=
    (AdjointCoordinateDensity.density_contDiffOn g a).mono (fun z hz => hz.1)
  have hAdj := AdjointTensorChartGreen.chartAdjoint_smooth_compact_support
    E J g Aref Dref a bF (CovariantSobolev.tensorRank degree j) ψ hψ hc hs
  have hp := LocalWeightedLpTests.compact_test_memLp U ρ hU hρ.continuousOn ψ hψ hc hs
  have ha := LocalWeightedLpTests.compact_test_memLp U ρ hU hρ.continuousOn
    (AdjointTensorChartGreen.chartAdjoint E J g Aref Dref a bF
      (CovariantSobolev.tensorRank degree j) ψ) hAdj.1 hAdj.2.1 (hAdj.2.2.trans hs)
  have hpair : ∀ {ι : Type} [Fintype ι] (f : MeasureTheory.Lp (EuclideanSpace ℝ ι) (2 : ℝ≥0∞)
      (LocalWeightedMatrixIBP.localWeightedVolume U ρ))
      (t : Model 4 → EuclideanSpace ℝ ι) (ht : MemLp t (2 : ℝ≥0∞)
      (LocalWeightedMatrixIBP.localWeightedVolume U ρ)),
      (∫ z, inner ℝ (f z) (t z) ∂(LocalWeightedMatrixIBP.localWeightedVolume U ρ)) =
        inner ℝ f (ht.toLp t) := by
    intro ι _ f t ht
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ht.coeFn_toLp] with z hz
    rw [hz]
  rw [hpair _ ψ hp, hpair _ _ ha]
  induction x using UniformSpace.Completion.induction_on with
  | hp =>
    apply isClosed_eq
    · exact (AdjointLocalCoreCompletion.completionLocalLp_lipschitz E J atlas g μ Aref Dref
        degree k hμ r bF a ⟨j + 1, hj⟩).continuous.inner continuous_const
    · exact (AdjointLocalCoreCompletion.completionLocalLp_lipschitz E J atlas g μ Aref Dref
        degree k hμ r bF a ⟨j, Nat.lt_trans (Nat.lt_succ_self j) hj⟩).continuous.inner continuous_const
  | ih c =>
    rw [AdjointLocalCoreCompletion.completionLocalLp_coe,
      AdjointLocalCoreCompletion.completionLocalLp_coe]
    rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
    have hn := AdjointLocalCoreCompletion.coreLocal_memLp E J atlas g μ Aref Dref degree k hμ r bF a
      ⟨j + 1, hj⟩ c
    have hz := AdjointLocalCoreCompletion.coreLocal_memLp E J atlas g μ Aref Dref degree k hμ r bF a
      ⟨j, Nat.lt_trans (Nat.lt_succ_self j) hj⟩ c
    have hgreen := AdjointTensorChartGreen.firstTensor_chart_weighted_green E J g Aref Dref a bF
      (CovariantSobolev.tensorRank degree j)
      (AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref c.val.val c.val.property.1 j)
      (AdjointHigherCovariantJets.smoothJetTensor_smooth E J g Aref Dref c.val.val c.val.property.1 j)
      ψ hψ hc hs
    have hnAE := hn.coeFn_toLp
    have hzAE := hz.coeFn_toLp
    have hpAE := hp.coeFn_toLp
    have haAE := ha.coeFn_toLp
    change (∫ z, inner ℝ ((hn.toLp _) z) ((hp.toLp ψ) z) ∂_) =
      ∫ z, inner ℝ ((hz.toLp _) z) ((ha.toLp _) z) ∂_
    calc
      _ = ∫ z, inner ℝ ((AdjointTensorChartReadout.localReadout E J g a bF
          (AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref c.val.val c.val.property.1 (j + 1))) z)
          (ψ z) ∂(LocalWeightedMatrixIBP.localWeightedVolume U ρ) := by
        apply integral_congr_ae
        filter_upwards [hnAE, hpAE] with z hnz hpz
        rw [hnz, hpz]
      _ = ∫ z, inner ℝ ((AdjointTensorChartReadout.localReadout E J g a bF
          (AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref c.val.val c.val.property.1 j)) z)
          (AdjointTensorChartGreen.chartAdjoint E J g Aref Dref a bF
            (CovariantSobolev.tensorRank degree j) ψ z)
          ∂(LocalWeightedMatrixIBP.localWeightedVolume U ρ) := by
        have hsucc : AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref
            c.val.val c.val.property.1 (j + 1) =
            AdjointFirstCovariantTensor.firstTensor E J g Dref.val
              (AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref c.val.val c.val.property.1 j)
              (AdjointHigherCovariantJets.smoothJetTensor_smooth E J g Aref Dref c.val.val c.val.property.1 j) := by
          funext q
          exact congrFun (AdjointHigherCovariantJets.smoothJetTensor_succ E J g Aref Dref
            c.val.val c.val.property.1 j) q
        rw [hsucc]
        dsimp only [U, ρ]
        convert hgreen using 1 <;> rfl
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hzAE, haAE] with z hzz haz
        rw [hzz, haz]

run_cmd do let e ← IO.getStderr; e.putStrLn "B53:SOBOLEV:NOT_PASS"; e.flush
theorem sobolevLocalLp_green :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega) (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G) (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref) (degree k : ℕ) (hμ : ASDGeometry.MetricVolumeCondition G g μ) (r : ℕ) (bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel) (a : ASDGeometry.Complement G), ∀ (j : ℕ) (hj : j + 1 < k + 1), ∀ (x : ASDDomains.Sobolev E J atlas g μ Aref Dref degree k) (ψ : Model 4 → EuclideanSpace ℝ (TensorHSReadout.Index 4 r (CovariantSobolev.tensorRank degree j + 1))) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ (AdjointTensorChartReadout.chartDomain E J a)), (∫ z, inner ℝ ((AdjointLocalCoreCompletion.sobolevLocalLp E J atlas g μ Aref Dref degree k hμ r bF a (⟨j + 1, hj⟩ : Fin (k + 1)) x) z) (ψ z) ∂(LocalWeightedMatrixIBP.localWeightedVolume (AdjointTensorChartReadout.chartDomain E J a) (AdjointCoordinateDensity.density G g a))) = ∫ z, inner ℝ ((AdjointLocalCoreCompletion.sobolevLocalLp E J atlas g μ Aref Dref degree k hμ r bF a (⟨j, Nat.lt_trans (Nat.lt_succ_self j) hj⟩ : Fin (k + 1)) x) z) (AdjointTensorChartGreen.chartAdjoint E J g Aref Dref a bF (CovariantSobolev.tensorRank degree j) ψ z) ∂(LocalWeightedMatrixIBP.localWeightedVolume (AdjointTensorChartReadout.chartDomain E J a) (AdjointCoordinateDensity.density G g a)) := by
  intro K d G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ Aref Dref degree k hμ r bF a j hj x ψ hψ hc hs
  simpa only [AdjointLocalCoreCompletion.sobolevLocalLp_full_value] using
    completionLocalLp_green E J atlas g μ Aref Dref degree k hμ r bF a j hj
      ((AdjointNativeGraph.oldCompletionEquiv E J atlas g μ Aref Dref degree k).symm x)
      ψ hψ hc hs

run_cmd do let e ← IO.getStderr; e.putStrLn "B53:SOURCE_EOF:NOT_PASS"; e.flush
end KnotHolonomy.ProofExecution20261113.AdjointLocalCompletionGreen
