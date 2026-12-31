import KnotHolonomy.ProofExecution20261113.PositiveWeakJetLimits
import KnotHolonomy.ProofExecution20261113.EndTensorChartWeakGreen
import KnotHolonomy.ProofExecution20261113.EndHigherCovariantJets
import KnotHolonomy.ProofExecution20261113.EndPositiveJetLimitRecovery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113 KnotHolonomy.Dots.Development.ImmersedCobordism
open PositiveWeakJetLimits
open scoped _root_.Topology ContDiff Manifold Bundle ENNReal NNReal BigOperators InnerProductSpace Classical
set_option maxHeartbeats 890000000
set_option maxRecDepth 85000
set_option synthInstance.maxHeartbeats 3500000
set_option synthInstance.maxSize 6800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open EndPositiveJetLimitRecovery EndTensorBorelReadout EndTensorBorelInverse

namespace KnotHolonomy.ProofExecution20261113.OriginalOneLocalNativeEndReadoutLimitControlsAllChartComponentsWithoutAUnifiedExhaustion

universe u

theorem the_actual_regular_metric_limit_on_one_patch_supplies_simultaneously_every_native_end_coefficient :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (H : ASDWeightedGauge.EndGeometry E),
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := H.fiberBundle
    letI := H.vectorBundle
    letI := H.smoothBundle
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let F := ASDWeightedGauge.EndModel
    let V := ASDWeightedGauge.EndFiber E
    let U := fun q : P => CovariantWeakSobolev.chartDomain (n := 4) F (V := V) q
    let T := fun p : ℕ => CovariantSobolev.Tensor (n := 4) (V := V) p
    let X := Model 4
    let m := fun K : Set X => (volume : Measure X).restrict K
    let Local := fun (K : Set X) (u : ℕ → X → ℝ) (f : X → ℝ) =>
      (∀ n, MemLp (u n) 2 (m K)) ∧ MemLp f 2 (m K) ∧
        Tendsto (fun n => eLpNorm (fun z => u n z - f z) 2 (m K)) atTop (𝓝 0)
    ∀ (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G),
      ASDGeometry.MetricVolumeCondition G g μ →
      let b := ASDWeightedGauge.endCoefficientBasis
      let R := fun (p : ℕ) (A : T p) => globalReadout E H g standardEndBasis A
      let read := fun (p : ℕ) (A : T p) (q : P)
        (β : Fin p → Fin 4) (j : Fin ASDWeightedGauge.endCoefficientDimension) =>
        CovariantWeakSobolev.tensorCoefficient F b A q β j
      let Approx := fun (p : ℕ) (W : Set P) (A : ℕ → T p) (a : T p) =>
        (∀ n, Measurable (R p (A n))) ∧ Measurable (R p a) ∧
        (∀ n, MemLp (R p (A n)) 2 (μ.restrict W)) ∧ MemLp (R p a) 2 (μ.restrict W) ∧
        Tendsto (fun n => eLpNorm (fun y => R p (A n) y - R p a y) 2 (μ.restrict W))
          atTop (𝓝 0)
      ∀ (p : ℕ) (W : Set P) (A : ℕ → T p) (a : T p) (q : P) (K : Set X),
        MeasurableSet W → IsCompact K → K ⊆ U q →
        (extChartAt (𝓡 4) q).symm '' K ⊆ W →
        Approx p W A a →
        ∀ β j, Local K (fun n => read p (A n) q β j) (read p a q β j) := by
  intro Knot disk G E H P F V U T X m Local g μ hμ b R read Approx
  let := G.ambientCharts
  let := G.ambientManifold
  let := H.fiberBundle
  let := H.vectorBundle
  let := H.smoothBundle
  let : MeasurableSpace P := borel _
  intro p W A a q K hW hK hU hKW happ β j
  obtain ⟨hAm, ham, hA, ha, hlim⟩ := happ
  have cut (B : T p) (h : MemLp (R p B) 2 (μ.restrict W)) :
      MemLp (W.indicator (R p B)) 2 μ :=
    (memLp_indicator_iff_restrict hW).mpr h
  let liftW := fun (B : T p) (h : MemLp (R p B) 2 (μ.restrict W)) =>
    (cut B h).toLp (W.indicator (R p B))
  have recover (B : T p) (hm : Measurable (R p B))
      (h : MemLp (R p B) 2 (μ.restrict W)) :
      chartCoefficientExtension E H g standardEndBasis b (liftW B h) q β j
        =ᵐ[m K] read p B q β j := by
    have he := chartExtension_ae_of_physical_ae E H g μ hμ standardEndBasis b
      (liftW B h) (W.indicator (R p B)) (Lp.stronglyMeasurable _).measurable
      (hm.indicator hW) (cut B h).coeFn_toLp q β j K hK hU
    filter_upwards [he, ae_restrict_mem hK.measurableSet] with z hz hzK
    have hzW : (extChartAt (𝓡 4) q).symm z ∈ W := hKW ⟨z, hzK, rfl⟩
    rw [hz, chartCoefficientExtension_on_domain E H g standardEndBasis b
      (W.indicator (R p B)) q β j z (hU hzK)]
    dsimp only [read]
    unfold CovariantWeakSobolev.tensorCoefficient
    congr 2
    dsimp only [R]
    rw [Set.indicator_of_mem hzW]
    rw [global_pointReadout, pointInverse_readout]
  have loc (B : T p) (hm : Measurable (R p B))
      (h : MemLp (R p B) 2 (μ.restrict W)) : MemLp (read p B q β j) 2 (m K) :=
    (chartExtension_memLp E H g μ hμ standardEndBasis b q β j K hK hU
      (liftW B h)).ae_eq (recover B hm h)
  refine ⟨fun n => loc (A n) (hAm n) (hA n), loc a ham ha, ?_⟩
  have hed : Tendsto (fun n => edist (liftW (A n) (hA n)) (liftW a ha)) atTop (𝓝 0) := by
    apply hlim.congr'
    filter_upwards with n
    dsimp only [liftW]
    rw [Lp.edist_toLp_toLp, ← Set.indicator_sub', eLpNorm_indicator_eq_eLpNorm_restrict hW]
    rfl
  obtain ⟨c, hc, bound⟩ := chartExtension_lebesgue_eLpNorm_bound E H g μ hμ
    standardEndBasis b q β j K hK hU
  have hc0 : Tendsto (fun n => c * edist (liftW (A n) (hA n)) (liftW a ha))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((ENNReal.continuous_const_mul hc).tendsto 0).comp hed
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc0 (fun _ => bot_le)
  intro n
  refine le_trans (le_of_eq ?_) (bound (liftW (A n) (hA n)) (liftW a ha))
  apply eLpNorm_congr_ae
  filter_upwards [recover (A n) (hAm n) (hA n), recover a ham ha] with z hn hz
  exact congrArg₂ (fun x y : ℝ => x - y) hn.symm hz.symm

end KnotHolonomy.ProofExecution20261113.OriginalOneLocalNativeEndReadoutLimitControlsAllChartComponentsWithoutAUnifiedExhaustion
