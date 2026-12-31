import KnotHolonomy.ProofExecution20261113.AdjointLocalCompletionDistance
import KnotHolonomy.ProofExecution20261113.AdjointLocalCompletionGreen
import KnotHolonomy.ProofExecution20261113.LocalWeightedTestSeparation
import KnotHolonomy.ProofExecution20261113.AdjointTensorPhysicalChartGreen
import KnotHolonomy.ProofExecution20261113.CountableChartCover
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Restrict

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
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
namespace KnotHolonomy.ProofExecution20261113.AdjointZeroJetFaithfulness
universe u
run_cmd do let e ← IO.getStderr; e.putStrLn "B54:BEGIN:NOT_PASS"; e.flush
theorem zeroJet_injective :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega) (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G) (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref) (degree k : ℕ) (hμ : ASDGeometry.MetricVolumeCondition G g μ), Function.Injective (ASDDomains.zeroJet E J atlas g μ Aref Dref degree k) := by
  intro K d G E J
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ Aref Dref degree k hμ x y hxy
  classical
  let r := ASDDomains.coefficientDimension
  let bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel :=
    stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel
  have hzero : x.val 0 = y.val 0 := hxy
  have hlocal : ∀ (a : ASDGeometry.Complement G) (j : Fin (k + 1)),
      AdjointLocalCoreCompletion.sobolevLocalLp E J atlas g μ Aref Dref degree k hμ r bF a j x =
      AdjointLocalCoreCompletion.sobolevLocalLp E J atlas g μ Aref Dref degree k hμ r bF a j y := by
    intro a j
    have hind : ∀ (n : ℕ) (hn : n < k + 1),
        AdjointLocalCoreCompletion.sobolevLocalLp E J atlas g μ Aref Dref degree k hμ r bF a ⟨n, hn⟩ x =
        AdjointLocalCoreCompletion.sobolevLocalLp E J atlas g μ Aref Dref degree k hμ r bF a ⟨n, hn⟩ y := by
      intro n
      induction n with
      | zero =>
        intro hn
        apply dist_eq_zero.mp
        rw [AdjointLocalCompletionDistance.sobolevLocalLp_dist_restrictedComponent]
        rw [AdjointLocalCompletionDistance.restrictedComponent_full_value]
        dsimp only
        have hzero' : x.val ⟨0, hn⟩ = y.val ⟨0, hn⟩ := hzero
        rw [hzero', dist_self]
      | succ n ih =>
        intro hn
        let U := AdjointTensorChartReadout.chartDomain E J a
        let ρ := AdjointCoordinateDensity.density G g a
        have hU : IsOpen U := AdjointTensorLocalOperator.chartDomain_isOpen E J a
        have hρ : ContinuousOn ρ U :=
          ((AdjointCoordinateDensity.density_contDiffOn g a).mono (fun z hz => hz.1)).continuousOn
        let f := AdjointLocalCoreCompletion.sobolevLocalLp E J atlas g μ Aref Dref degree k hμ r bF a ⟨n + 1, hn⟩ x
        let q := AdjointLocalCoreCompletion.sobolevLocalLp E J atlas g μ Aref Dref degree k hμ r bF a ⟨n + 1, hn⟩ y
        have hpair : ∀ {ι : Type} [Fintype ι] (v : Lp (EuclideanSpace ℝ ι) (2 : ℝ≥0∞)
            (LocalWeightedMatrixIBP.localWeightedVolume U ρ))
            (t : Model 4 → EuclideanSpace ℝ ι) (ht : MemLp t (2 : ℝ≥0∞)
              (LocalWeightedMatrixIBP.localWeightedVolume U ρ)),
            (∫ z, inner ℝ (v z) (t z) ∂(LocalWeightedMatrixIBP.localWeightedVolume U ρ)) =
              inner ℝ v (ht.toLp t) := by
          intro ι _ v t ht
          rw [MeasureTheory.L2.inner_def]
          apply integral_congr_ae
          filter_upwards [ht.coeFn_toLp] with z hz
          rw [hz]
        have hz : f - q = 0 := by
          apply LocalWeightedTestSeparation.lp_eq_zero_of_smooth_tests U ρ hU hρ
          intro ψ hψ hc hs
          have hp := LocalWeightedLpTests.compact_test_memLp U ρ hU hρ ψ hψ hc hs
          have ha := AdjointTensorChartGreen.chartAdjoint_smooth_compact_support E J g Aref Dref a bF
            (CovariantSobolev.tensorRank degree n) ψ hψ hc hs
          have ht := LocalWeightedLpTests.compact_test_memLp U ρ hU hρ _ ha.1 ha.2.1 (ha.2.2.trans hs)
          have gx := AdjointLocalCompletionGreen.sobolevLocalLp_green E J atlas g μ Aref Dref degree k hμ r bF a n hn x ψ hψ hc hs
          have gy := AdjointLocalCompletionGreen.sobolevLocalLp_green E J atlas g μ Aref Dref degree k hμ r bF a n hn y ψ hψ hc hs
          rw [hpair _ ψ hp, inner_sub_left]
          rw [hpair _ ψ hp, hpair _ _ ht] at gx gy
          rw [gx, gy, ih (Nat.lt_trans (Nat.lt_succ_self n) hn), sub_self]
        exact sub_eq_zero.mp hz
    exact hind j.val j.isLt
  have hrestrict : ∀ (a : ASDGeometry.Complement G) (j : Fin (k + 1)),
      AdjointLocalCompletionDistance.restrictedComponent E J atlas g μ Aref Dref degree k hμ r bF a j x =
      AdjointLocalCompletionDistance.restrictedComponent E J atlas g μ Aref Dref degree k hμ r bF a j y := by
    intro a j
    apply dist_eq_zero.mp
    rw [← AdjointLocalCompletionDistance.sobolevLocalLp_dist_restrictedComponent]
    rw [hlocal a j, dist_self]
  apply Subtype.ext
  apply PiLp.ext
  intro j
  apply Lp.ext
  let P := CountableChartCover.patches (H := Model 4) (F := ASDAdjoint.AdjointModel) (V := ASDAdjoint.Fiber E)
  have hcover : (⋃ i, P i) = Set.univ := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact CountableChartCover.patches_cover z
  have hpatch : ∀ i, ∀ᵐ z ∂(μ.restrict (P i)), (x.val j) z = (y.val j) z := by
    intro i
    cases hc : CountableChartCover.centers (H := Model 4) (F := ASDAdjoint.AdjointModel) (V := ASDAdjoint.Fiber E) i with
    | none =>
      have hp : P i = ∅ := by simp [P, CountableChartCover.patches, hc]
      simp [hp]
    | some a =>
      have hp : P i = (extChartAt (𝓡 4) a).source ∩
          (extChartAt (𝓡 4) a) ⁻¹' (AdjointTensorChartReadout.chartDomain E J a) := by
        simp only [P, CountableChartCover.patches, hc]
        rw [AdjointTensorPhysicalChartGreen.chart_domain_preimage, extChartAt_source]
        rfl
      rw [hp]
      let D := (extChartAt (𝓡 4) a).source ∩
        (extChartAt (𝓡 4) a) ⁻¹' (AdjointTensorChartReadout.chartDomain E J a)
      let R := MeasureTheory.Lp.LpToLpOfMeasureLeSMul
        (E := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) degree j.val) (p := (2 : ℝ≥0∞))
        (μ := μ.restrict D) (ν := μ) (c := (1 : ℝ≥0∞)) (by simp)
        (by simpa only [one_smul] using (Measure.restrict_le_self : μ.restrict D ≤ μ))
      have hr : R (x.val j) = R (y.val j) := by
        simpa [AdjointLocalCompletionDistance.restrictedComponent_full_value, R, D] using hrestrict a j
      have hx := MeasureTheory.Lp.coeFn_LpToLpOfMeasureLeSMul (p := (2 : ℝ≥0∞))
        (μ := μ.restrict D) (ν := μ) (c := (1 : ℝ≥0∞)) (by simp)
        (by simpa only [one_smul] using (Measure.restrict_le_self : μ.restrict D ≤ μ)) (x.val j)
      have hy := MeasureTheory.Lp.coeFn_LpToLpOfMeasureLeSMul (p := (2 : ℝ≥0∞))
        (μ := μ.restrict D) (ν := μ) (c := (1 : ℝ≥0∞)) (by simp)
        (by simpa only [one_smul] using (Measure.restrict_le_self : μ.restrict D ≤ μ)) (y.val j)
      rw [hr] at hx
      filter_upwards [hx, hy] with z hxz hyz
      exact hxz.symm.trans hyz
  have hall := (ae_restrict_iUnion_iff P (fun z => (x.val j) z = (y.val j) z)).2 hpatch
  change ∀ᵐ z ∂μ, (x.val j) z = (y.val j) z
  simpa only [hcover, Measure.restrict_univ] using hall

run_cmd do let e ← IO.getStderr; e.putStrLn "B54:GOAL:NOT_PASS"; e.flush
theorem zeroJetFaithfulGoal :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega) (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G) (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref) (degree k : ℕ) (hμ : ASDGeometry.MetricVolumeCondition G g μ), ASDDomains.ZeroJetFaithfulGoal E J atlas g μ Aref Dref degree k := by
  intro K d G E J
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ Aref Dref degree k hμ
  exact zeroJet_injective E J atlas g μ Aref Dref degree k hμ
run_cmd do let e ← IO.getStderr; e.putStrLn "B54:SOURCE_EOF:NOT_PASS"; e.flush
end KnotHolonomy.ProofExecution20261113.AdjointZeroJetFaithfulness
