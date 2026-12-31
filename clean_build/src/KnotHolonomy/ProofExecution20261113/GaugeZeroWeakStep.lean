import KnotHolonomy.ProofExecution20261113.GaugeZeroJetCompactLimit
import KnotHolonomy.ProofExecution20261113.PositiveWeakJetLimits

/-! Draft only: same actual gauge closure sequence at the zero/first boundary. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold MeasureTheory
open scoped BigOperators Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofExecution20261113.TensorHSReadout
namespace KnotHolonomy.ProofExecution20261113.GaugeZeroWeakStep
universe u
run_cmd do let e ← IO.getStderr; e.putStrLn "GAUGE_ZERO_WEAK:BEGIN:NOT_PASS"; e.flush
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
variable (E : FramedSU2Bundle.{u} d G) (H : ASDWeightedGauge.EndGeometry E)

/-- The actual rank-zero coefficients converge against every compact continuous test. -/
theorem gauge_zero_global_pairing_limit :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
      (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
      (A : E.NativeConnection) (D : ASDWeightedGauge.NativeEndConnection E H A) (m : ℕ)
      (x : ASDWeightedGauge.Gauge E H atlas g μ A D m)
      (v : ℕ → ASDWeightedGauge.SmoothCore E H atlas g μ A D m),
      Tendsto (fun n => ASDWeightedGauge.coreGraphMap E H atlas g μ A D m (v n)) atTop (𝓝 x.val) →
      ∀ (a : ASDGeometry.Complement G) (β : Fin 0 → Fin 4)
      (l : Fin ASDWeightedGauge.endCoefficientDimension) (C : Set (Model 4)),
      IsCompact C → C ⊆ CovariantWeakSobolev.chartDomain (n := 4)
        ASDWeightedGauge.EndModel (V := ASDWeightedGauge.EndFiber E) a →
      ∀ w : Model 4 → ℝ, ContinuousOn w C → Function.support w ⊆ C →
      Tendsto (fun n => ∫ z, CovariantWeakSobolev.tensorCoefficient ASDWeightedGauge.EndModel
        ASDWeightedGauge.endCoefficientBasis
        (ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E (v n).val)) a β l z * w z)
        atTop (𝓝 (∫ z, CovariantWeakSobolev.tensorCoefficient ASDWeightedGauge.EndModel
          ASDWeightedGauge.endCoefficientBasis (ASDWeightedGauge.gaugeTensor E x.val.1) a β l z * w z)) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ A D m x v hv a β l C hC hs w hw hws
  obtain ⟨hF, hf, hconv⟩ := GaugeZeroJetCompactLimit.gauge_zero_chart_compact_l2
    E H atlas g μ A D m x v hv a C hC hs β l
  have hp := PositiveWeakJetLimits.l2_scalar_pairing_limit ((volume : Measure (Model 4)).restrict C)
    (fun n z => CovariantWeakSobolev.tensorCoefficient ASDWeightedGauge.EndModel
      ASDWeightedGauge.endCoefficientBasis
      (ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E (v n).val)) a β l z)
    (fun z => CovariantWeakSobolev.tensorCoefficient ASDWeightedGauge.EndModel
      ASDWeightedGauge.endCoefficientBasis (ASDWeightedGauge.gaugeTensor E x.val.1) a β l z)
    w hf hF (PositiveWeakJetLimits.continuousOn_compact_memLp C hC w hw) hconv
  simp_rw [← PositiveWeakJetLimits.integral_mul_eq_restrict_of_support C hC _ w hws] at hp
  exact hp

run_cmd do let e ← IO.getStderr; e.putStrLn "GAUGE_ZERO_WEAK:PAIRING:NOT_PASS"; e.flush

/-- The literal original gauge tensor has the recovered first weak derivative. -/
theorem gauge_zero_weakStep :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
      (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
      (A : E.NativeConnection) (D : ASDWeightedGauge.NativeEndConnection E H A) (m : ℕ),
      ASDGeometry.MetricVolumeCondition G g μ →
      ∀ (x : ASDWeightedGauge.Gauge E H atlas g μ A D m)
      (v : ℕ → ASDWeightedGauge.SmoothCore E H atlas g μ A D m)
      (F : ∀ j : Fin m, Lp (CovariantSobolev.JetValue (n := 4)
        (r := ASDWeightedGauge.endCoefficientDimension) 0 (j.val+1)) 2 μ),
      Tendsto (fun n => ASDWeightedGauge.coreGraphMap E H atlas g μ A D m (v n)) atTop (𝓝 x.val) →
      (∀ j : Fin m, Tendsto (fun n => EndPositiveJetLimitRecovery.coreNativeLp E H atlas g μ A D m
        ASDWeightedGauge.endCoefficientDimension EndPositiveJetLimitRecovery.standardEndBasis (v n) j)
          atTop (𝓝 (F j))) →
      ∀ hm : 0 < m, CovariantWeakSobolev.WeakCovariantDerivative ASDWeightedGauge.EndModel g D.val
        ASDWeightedGauge.endCoefficientBasis (ASDWeightedGauge.gaugeTensor E x.val.1)
        (EndPositiveJetLimitRecovery.recoveredPositiveTensor E H g μ
          EndPositiveJetLimitRecovery.standardEndBasis F ⟨0, hm⟩) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ A D m hμ x v F hv hF hm
  let j : Fin m := ⟨0, hm⟩
  let U := ASDWeightedGauge.gaugeTensor E x.val.1
  let V := EndPositiveJetLimitRecovery.recoveredPositiveTensor E H g μ
    EndPositiveJetLimitRecovery.standardEndBasis F j
  let Un : ℕ → _ := fun n => ASDWeightedGauge.gaugeTensor E
    (ASDWeightedGauge.ContinuousGauge.ofSmooth E (v n).val)
  let Vn : ℕ → _ := fun n => EndHigherCovariantJets.smoothEndJetTensor E H g A D
    (Un n) (v n).property.2.1 1
  have hU : ∀ a β l, CovariantWeakSobolev.LocallyL2
      (CovariantWeakSobolev.chartDomain (n := 4) ASDWeightedGauge.EndModel
        (V := ASDWeightedGauge.EndFiber E) a)
      (CovariantWeakSobolev.tensorCoefficient ASDWeightedGauge.EndModel ASDWeightedGauge.endCoefficientBasis U a β l) := by
    intro a β l C hC hs
    exact (GaugeZeroJetCompactLimit.gauge_zero_chart_compact_l2 E H atlas g μ A D m x v hv a C hC hs β l).1
  have hUn (n : ℕ) : ∀ a β l, CovariantWeakSobolev.LocallyL2
      (CovariantWeakSobolev.chartDomain (n := 4) ASDWeightedGauge.EndModel
        (V := ASDWeightedGauge.EndFiber E) a)
      (CovariantWeakSobolev.tensorCoefficient ASDWeightedGauge.EndModel ASDWeightedGauge.endCoefficientBasis (Un n) a β l) := by
    intro a β l C hC hs
    exact (GaugeZeroJetCompactLimit.gauge_zero_chart_compact_l2 E H atlas g μ A D m x v hv a C hC hs β l).2.1 n
  have hV : ∀ a β l, CovariantWeakSobolev.LocallyL2
      (CovariantWeakSobolev.chartDomain (n := 4) ASDWeightedGauge.EndModel
        (V := ASDWeightedGauge.EndFiber E) a)
      (CovariantWeakSobolev.tensorCoefficient ASDWeightedGauge.EndModel ASDWeightedGauge.endCoefficientBasis V a β l) :=
    fun a β l => PositiveWeakJetLimits.recoveredPositiveTensor_locallyL2 E H g μ hμ F j a β l
  have hVn (n : ℕ) : ∀ a β l, CovariantWeakSobolev.LocallyL2
      (CovariantWeakSobolev.chartDomain (n := 4) ASDWeightedGauge.EndModel
        (V := ASDWeightedGauge.EndFiber E) a)
      (CovariantWeakSobolev.tensorCoefficient ASDWeightedGauge.EndModel ASDWeightedGauge.endCoefficientBasis (Vn n) a β l) :=
    fun a β l => PositiveWeakJetLimits.coreSmoothJet_locallyL2 E H atlas g μ A D m hμ (v n) j a β l
  refine ⟨hU, hV, ?_⟩
  intro a i β l test ht hc hs
  let C := tsupport test
  have hC : IsCompact C := hc
  have htC : ContinuousOn test C := ht.continuous.continuousOn
  have hts : Function.support test ⊆ C := subset_closure
  let dtest : Model 4 → ℝ := fun z => fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ i)
  have hdt : ContinuousOn dtest C :=
    ((ht.fderiv_right (m := 0) (by simp)).continuous.clm_apply continuous_const).continuousOn
  have hdts : Function.support dtest ⊆ C :=
    (subset_tsupport _).trans (tsupport_fderiv_apply_subset ℝ _)
  let W : Fin ASDWeightedGauge.endCoefficientDimension → Model 4 → ℝ := fun c z =>
    CovariantWeakSobolev.connectionCoefficient ASDWeightedGauge.EndModel D.val
      ASDWeightedGauge.endCoefficientBasis a i l c z * test z
  have hW (c : Fin ASDWeightedGauge.endCoefficientDimension) : ContinuousOn (W c) C :=
    ((EndTensorChartWeakGreen.nativeConnection_chartCoefficient_contDiffOn E H A D a
      ASDWeightedGauge.endCoefficientBasis i l c).continuousOn.mono hs).mul htC
  have hWs (c : Fin ASDWeightedGauge.endCoefficientDimension) : Function.support (W c) ⊆ C := by
    intro z hz; apply hts; intro hz0; exact hz (by simp [W, hz0])
  have hpairU (c : Fin ASDWeightedGauge.endCoefficientDimension)
      (w : Model 4 → ℝ) (hw : ContinuousOn w C) (hws : Function.support w ⊆ C) :=
    gauge_zero_global_pairing_limit E H atlas g μ A D m x v hv a β c C hC hs w hw hws
  have hpairV := PositiveWeakJetLimits.positive_core_global_pairing_limit E H atlas g μ A D m hμ
    v j (F j) (hF j) a (Fin.cases i β) l C hC hs test htC hts
  have hpairA := tendsto_finsetSum Finset.univ (fun c hc' => hpairU c (W c) (hW c) (hWs c))
  have hpairD := hpairU l dtest hdt hdts
  have hweaklim := hpairV.sub hpairA
  have hneg := hpairD.neg
  have hdec := PositiveWeakJetLimits.weakPartial_integral_decompose E H g A D U V hU hV a i β l test ht hc hs
  have hdecn (n : ℕ) := PositiveWeakJetLimits.weakPartial_integral_decompose E H g A D (Un n) (Vn n)
    (hUn n) (hVn n) a i β l test ht hc hs
  change (∫ z, CovariantWeakSobolev.weakPartialCoefficient ASDWeightedGauge.EndModel g D.val
      ASDWeightedGauge.endCoefficientBasis U V a i β l z * test z) =
    (∫ z, CovariantWeakSobolev.tensorCoefficient ASDWeightedGauge.EndModel
      ASDWeightedGauge.endCoefficientBasis V a (Fin.cases i β) l z * test z) -
    (∑ c, ∫ z, CovariantWeakSobolev.tensorCoefficient ASDWeightedGauge.EndModel
      ASDWeightedGauge.endCoefficientBasis U a β c z * W c z) + 0 at hdec
  have hdecn' (n : ℕ) := hdecn n
  change ∀ n, (∫ z, CovariantWeakSobolev.weakPartialCoefficient ASDWeightedGauge.EndModel g D.val
      ASDWeightedGauge.endCoefficientBasis (Un n) (Vn n) a i β l z * test z) =
    (∫ z, CovariantWeakSobolev.tensorCoefficient ASDWeightedGauge.EndModel
      ASDWeightedGauge.endCoefficientBasis (Vn n) a (Fin.cases i β) l z * test z) -
    (∑ c, ∫ z, CovariantWeakSobolev.tensorCoefficient ASDWeightedGauge.EndModel
      ASDWeightedGauge.endCoefficientBasis (Un n) a β c z * W c z) + 0 at hdecn'
  have hibp (n : ℕ) := EndTensorChartWeakGreen.smoothEndTensor_native_weakPartial_ibp E H g A D
    ASDWeightedGauge.endCoefficientBasis (Un n) (v n).property.2.1 a i β l test ht hc hs
  have hfirst (n : ℕ) : Vn n = EndHigherCovariantJets.endFirstTensor E H g D.val (Un n) (v n).property.2.1 := by
    simpa only [Vn, EndHigherCovariantJets.smoothEndJetTensor_zero] using
      (EndHigherCovariantJets.smoothEndJetTensor_succ E H g A D (Un n) (v n).property.2.1 0)
  have hident : (fun n =>
      (∫ z, CovariantWeakSobolev.tensorCoefficient ASDWeightedGauge.EndModel
        ASDWeightedGauge.endCoefficientBasis (Vn n) a (Fin.cases i β) l z * test z) -
      (∑ c, ∫ z, CovariantWeakSobolev.tensorCoefficient ASDWeightedGauge.EndModel
        ASDWeightedGauge.endCoefficientBasis (Un n) a β c z * W c z)) =
      (fun n => -(∫ z, CovariantWeakSobolev.tensorCoefficient ASDWeightedGauge.EndModel
        ASDWeightedGauge.endCoefficientBasis (Un n) a β l z * dtest z)) := by
    funext n
    have hd := hdecn' n
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hd
    rw [← hd, hfirst n]
    simpa only [dtest] using hibp n
  rw [hident] at hweaklim
  have heq := tendsto_nhds_unique hweaklim hneg
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hdec
  rw [hdec]
  simpa only [U, V, Un, Vn, W, dtest,
    EndPositiveJetLimitRecovery.recoveredPositiveTensor_full_value] using heq

run_cmd do let e ← IO.getStderr; e.putStrLn "GAUGE_ZERO_WEAK:STEP:NOT_PASS"; e.flush
/-- One actual closure sequence supplies the zero step and all positive steps. -/
theorem actualGauge_all_weakDerivatives :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
      (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
      (A : E.NativeConnection) (D : ASDWeightedGauge.NativeEndConnection E H A)
      (m : ℕ), ASDGeometry.MetricVolumeCondition G g μ →
      ∀ x : ASDWeightedGauge.Gauge E H atlas g μ A D m,
      ∃ (v : ℕ → ASDWeightedGauge.SmoothCore E H atlas g μ A D m)
        (F : ∀ j : Fin m, Lp (CovariantSobolev.JetValue (n := 4)
          (r := ASDWeightedGauge.endCoefficientDimension) 0 (j.val+1)) 2 μ)
        (s : ℕ → ℕ), StrictMono s ∧
        Tendsto (fun n => ASDWeightedGauge.coreGraphMap E H atlas g μ A D m (v n))
          atTop (𝓝 x.val) ∧
        (∀ j : Fin m,
          Tendsto (fun n => EndPositiveJetLimitRecovery.coreNativeLp E H atlas g μ A D m
            ASDWeightedGauge.endCoefficientDimension EndPositiveJetLimitRecovery.standardEndBasis (v n) j)
              atTop (𝓝 (F j)) ∧
          CovariantWeakSobolev.weightedTensor ASDWeightedGauge.EndModel g
            ASDWeightedGauge.endCoefficientBasis (fun _ => 1)
            (fun q => EndTensorBorelInverse.pointInverse E H g
              EndPositiveJetLimitRecovery.standardEndBasis q (F j q)) =ᵐ[μ] x.val.2 j ∧
          MemLp (CovariantWeakSobolev.weightedTensor ASDWeightedGauge.EndModel g
            ASDWeightedGauge.endCoefficientBasis (fun _ => 1)
            (fun q => EndTensorBorelInverse.pointInverse E H g
              EndPositiveJetLimitRecovery.standardEndBasis q (F j q))) 2 μ) ∧
        (∀ hm : 0 < m,
          CovariantWeakSobolev.WeakCovariantDerivative ASDWeightedGauge.EndModel g D.val
            ASDWeightedGauge.endCoefficientBasis (ASDWeightedGauge.gaugeTensor E x.val.1)
            (EndPositiveJetLimitRecovery.recoveredPositiveTensor E H g μ
              EndPositiveJetLimitRecovery.standardEndBasis F ⟨0, hm⟩)) ∧
        (∀ (j : Fin m) (hj : j.val+1 < m),
          CovariantWeakSobolev.WeakCovariantDerivative ASDWeightedGauge.EndModel g D.val
            ASDWeightedGauge.endCoefficientBasis
            (EndPositiveJetLimitRecovery.recoveredPositiveTensor E H g μ
              EndPositiveJetLimitRecovery.standardEndBasis F j)
            (EndPositiveJetLimitRecovery.recoveredPositiveTensor E H g μ
              EndPositiveJetLimitRecovery.standardEndBasis F ⟨j.val+1, hj⟩)) ∧
        ∀ᵐ q ∂μ, ∀ j : Fin m,
          Tendsto (fun n => EndPositiveJetLimitRecovery.coreNativeLp E H atlas g μ A D m
            ASDWeightedGauge.endCoefficientDimension EndPositiveJetLimitRecovery.standardEndBasis
              (v (s n)) j q) atTop (𝓝 (F j q)) ∧
          Tendsto (fun n => ASDWeightedGauge.positiveJetMap E H atlas g μ A D m
            (v (s n)) j q) atTop (𝓝 (x.val.2 j q)) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ A D m hμ x
  obtain ⟨v, F, hv, ⟨s, hs, hsae⟩, hF⟩ :=
    PositiveWeakJetLimits.actualGauge_positive_chart_L2_convergence E H atlas g μ A D m hμ x
  have hconv := fun j => (hF j).1
  refine ⟨v, F, s, hs, hv, ?_, ?_, ?_, hsae⟩
  · intro j
    exact ⟨(hF j).1, (hF j).2.1, (hF j).2.2.1⟩
  · exact gauge_zero_weakStep E H atlas g μ A D m hμ x v F hv hconv
  · exact PositiveWeakJetLimits.recoveredPositiveTensor_weakStep E H atlas g μ A D m hμ v F hconv

run_cmd do let e ← IO.getStderr; e.putStrLn "GAUGE_ZERO_WEAK:SOURCE_EOF:NOT_PASS"; e.flush
end KnotHolonomy.ProofExecution20261113.GaugeZeroWeakStep
