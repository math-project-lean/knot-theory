import KnotHolonomy.ProofExecution20261113.OriginalStrongLocalRowsWithSmallPositiveAndNegativeTailsGiveTheLiteralFullJetMetric
import KnotHolonomy.ProofExecution20261113.OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredRawHasItsActualDomainGaugeAdmission

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle TopologicalSpace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
open OriginalASDMeasuredRawHasItsActualDomainGaugeAdmission
open OriginalStrongLocalRowsWithSmallPositiveAndNegativeTailsGiveTheLiteralFullJetMetric
set_option maxHeartbeats 1080000000
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 6500000
set_option synthInstance.maxSize 7900
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryAdmittedWeakGaugeActsOnTheTrueZeroTraceAndLeavesOnlyLocalOrTailJetLoss

universe u

theorem the_actual_weak_jet_gauge_gives_one_equivalent_representative_and_only_two_possible_obstructions_to_compactness :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    S.GeometryConditions → Measured S →
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.ambientT2
    let P := ASDGeometry.Complement G
    let M := Completion.Ambient disk
    letI : MeasurableSpace P := borel _
    let E := S.bundle
    let H := S.endGeometry
    letI := H.fiberBundle
    letI := H.vectorBundle
    letI := H.smoothBundle
    ∀ (a : ℕ → S.Configuration)
      (g : ℕ → ASDWeightedGauge.ContinuousGauge E)
      (T : ℕ → ASDWeightedGauge.WeakJets E S.order),
      (∀ n, T n 0 = ASDWeightedGauge.gaugeTensor E (g n) ∧
        (∀ j : Fin S.order,
          CovariantWeakSobolev.WeakCovariantDerivative ASDWeightedGauge.EndModel S.metricData.metric S.nativeEnd.val
            ASDWeightedGauge.endCoefficientBasis (T n j.castSucc) (T n j.succ)) ∧
        ∀ j : Fin S.order, MemLp
          (CovariantWeakSobolev.weightedTensor ASDWeightedGauge.EndModel S.metricData.metric
            ASDWeightedGauge.endCoefficientBasis (fun _ => 1) (T n j.succ)) 2 S.measure) →
      ∃ (u : ℕ → S.Gauge) (z : ℕ → S.Configuration),
        (∀ n, (u n).val.1 = g n ∧
          ASDWeightedGauge.WeakJetRealization E H S.metricData.metric S.measure S.reference.val.val
            S.nativeEnd S.order (g n) (u n).val.2 (T n) ∧
          weakArrow S (u n) (a n) (z n) ∧ S.Equivalent (a n) (z n)) ∧
        let q := fun p : P => p.val
        let J := Fin (S.order - 1 + 1)
        (CauchySeq z ∨
          (∃ (j : J) (x : M), ∀ O : Set M, IsOpen O → x ∈ O →
            ∃ ε : ℝ, 0 < ε ∧ ∀ N : ℕ, ∃ m ≥ N, ∃ n ≥ N,
              ENNReal.ofReal ε ≤ eLpNorm (fun p => (z m).val j p - (z n).val j p)
                2 (S.measure.restrict (q ⁻¹' O))) ∨
          (∃ (j : J) (ε : ℝ), 0 < ε ∧ ∀ L : Set M, IsCompact L →
            ∃ᶠ n in atTop, ENNReal.ofReal ε ≤
              eLpNorm ((z n).val j) 2 (S.measure.restrict (q ⁻¹' Lᶜ)))) := by
  classical
  intro K disk ν omega S hG hM G P M E H
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientT2
  let _ : MeasurableSpace P := borel _
  let _ := H.fiberBundle
  let _ := H.vectorBundle
  let _ := H.smoothBundle
  intro a g T hT
  have hDom := the_same_measured_raw_has_its_actual_domain_gauge_admission S hG hM.1 hM.2
  let jets : ℕ → ASDWeightedGauge.PositiveJetSpace S.measure S.order := fun n =>
    WithLp.toLp 2 fun j : Fin S.order =>
      ((hT n).2.2 j).toLp
        (CovariantWeakSobolev.weightedTensor ASDWeightedGauge.EndModel S.metricData.metric
          ASDWeightedGauge.endCoefficientBasis (fun _ => 1) (T n j.succ))
  have hr : ∀ n, ASDWeightedGauge.WeakJetRealization E H S.metricData.metric S.measure
      S.reference.val.val S.nativeEnd S.order (g n) (jets n) (T n) := by
    intro n
    refine ⟨(hT n).1, (hT n).2.1, ?_⟩
    intro j
    exact ((hT n).2.2 j).coeFn_toLp.symm
  let u : ℕ → S.Gauge := fun n =>
    ⟨(g n, jets n), (hDom.gauge_maximal (g n) (jets n)).mpr ⟨T n, hr n⟩⟩
  have ha : ∀ n, ∃ b : S.Configuration, weakArrow S (u n) (a n) b :=
    fun n => (hDom.gauge_action hG.order_admissible (u n) (a n)).exists
  obtain ⟨z, hz⟩ := Classical.axiomOfChoice ha
  refine ⟨u, z, fun n => ⟨rfl, hr n, hz n, ⟨u n, hz n⟩⟩, ?_⟩
  intro q J
  apply or_iff_not_imp_right.mpr
  intro hnone
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  have hcont : Continuous q := continuous_subtype_val
  have hq : @Measurable P M (borel P) (borel M) q := hcont.borel_measurable
  let F : J → Type := fun i =>
    CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 1 i.val
  let w : ℕ → PiLp 2 (fun i => Lp (F i) 2 S.measure) := fun n => (z n).val
  have hw : CauchySeq w := by
    apply local_square_integrable_rows_on_a_cover_and_the_same_tight_tails_are_cauchy_in_the_full_unweighted_product
      S.measure q hq F w
    · intro i x
      by_contra h
      apply hnone
      refine Or.inl ⟨i, x, ?_⟩
      intro O hopen hx
      by_contra he
      apply h
      refine ⟨O, hopen, hx, ?_⟩
      intro ε hε
      by_contra hN
      apply he
      refine ⟨ε, hε, ?_⟩
      intro N
      by_contra hm
      apply hN
      refine ⟨N, ?_⟩
      intro m hm' n hn'
      exact lt_of_not_ge (fun hge => hm ⟨m, hm', n, hn', hge⟩)
    · intro i ε hε
      by_contra h
      apply hnone
      refine Or.inr ⟨i, ε, hε, ?_⟩
      intro L hL hEv
      apply h
      refine ⟨L, hL, ?_⟩
      exact hEv.mono fun _ hn => lt_of_not_ge hn
  have hd := Metric.cauchySeq_iff.mp hw
  exact Metric.cauchySeq_iff.mpr hd

end KnotHolonomy.ProofExecution20261113.OriginalEveryAdmittedWeakGaugeActsOnTheTrueZeroTraceAndLeavesOnlyLocalOrTailJetLoss
