import KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoulombHasItsSameLocalW16
import KnotHolonomy.ProofExecution20261113.OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues

noncomputable section
open Set Filter MeasureTheory
open scoped _root_.Topology ContDiff ENNReal BigOperators InnerProductSpace
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalCoulombGraphKeepsItsActualPhysicalColorJets

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball ClosedBall Sphere μ MetricField)
open OriginalBallMetricChoicesShareTheirActualFirstRows (physicalCoefficientRows)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet actualTraceGraph)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues (BoundaryTrace)
open OriginalPhysicalCoulombHasItsSameLocalW16 (physicalVolume physicalWeakJet lebesgueWeakJet)

def colorRead {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V) (c : Fin m) : V →L[ℝ] ℝ :=
  (PiLp.proj 2 (fun _ : Fin m => ℝ) c).comp b.repr.toContinuousLinearMap

def fieldColor {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V) {X : Submodule ℝ (Jet 2)}
    (a : Fin 4 → X) (c : Fin m) (i : Fin 4) (x : E4) : ℝ :=
  colorRead b c ((a i).val.1 x)

def derivativeColor {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V) {X : Submodule ℝ (Jet 2)}
    (a : Fin 4 → X) (c : Fin m) (j i : Fin 4) (x : E4) : ℝ :=
  colorRead b c ((a i).val.2 j x)

def ExpectedActualColorReadsKeepTheOriginalAdjointValue : Prop :=
  ∀ (m : ℕ) (b : OrthonormalBasis (Fin m) ℝ V),
    (∀ c, ‖colorRead b c‖ ≤ 1) ∧
    (∀ v : V, (∑ c : Fin m, colorRead b c v • b c) = v) ∧
    (∀ v w : V, (∀ c : Fin m, colorRead b c v = colorRead b c w) → v = w)

def ExpectedActualColorGraphKeepsTheLebesgueJets : Prop :=
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (m : ℕ) (b : OrthonormalBasis (Fin m) ℝ V)
    (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X)
    (a : Fin 4 → X) (a₄ : Fin 4 → Lp V 4 μ),
    actualTraceGraph X tr →
    (∀ i, (fun x : E4 => a₄ i x) =ᵐ[μ] fun x => (a i).val.1 x) →
    (∀ c i, MemLp (fieldColor b a c i) 4 μ ∧
      eLpNorm (fieldColor b a c i) 4 μ ≤ ENNReal.ofReal ‖a₄‖) ∧
    (∀ c j i, MemLp (derivativeColor b a c j i) 2 μ ∧
      lebesgueWeakJet Ball (fieldColor b a c i) (derivativeColor b a c j i) j)

def ExpectedActualColorGraphKeepsThePhysicalDensity : Prop :=
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (m : ℕ) (b : OrthonormalBasis (Fin m) ℝ V)
    (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X)
    (a : Fin 4 → X) (a₄ : Fin 4 → Lp V 4 μ)
    (g G : MetricField) (ρ : E4 → ℝ) (n : Sphere → Fin 4 → ℝ),
    actualTraceGraph X tr → physicalCoefficientRows g ρ G n →
    (∀ i, (fun x : E4 => a₄ i x) =ᵐ[μ] fun x => (a i).val.1 x) →
    ∃ (dmin dmax : ℝ), 0 < dmin ∧ 0 < dmax ∧
      (∀ x ∈ ClosedBall, dmin ≤ ρ x ∧ ρ x ≤ dmax) ∧
      let μρ := physicalVolume Ball ρ
      μρ ≪ μ ∧ μ ≪ μρ ∧
      (∀ c i, MemLp (fieldColor b a c i) 4 μρ ∧
        eLpNorm (fieldColor b a c i) 4 μρ ≤
          ENNReal.ofReal dmax ^ (1 / 4 : ℝ) * ENNReal.ofReal ‖a₄‖) ∧
      (∀ c j i, MemLp (derivativeColor b a c j i) 2 μρ ∧
        physicalWeakJet Ball ρ (fieldColor b a c i) (derivativeColor b a c j i) j)

open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (weakJet)
open OriginalPhysicalCoulombHasItsSameLocalW16
  (coordinateDerivative the_same_physical_density_preserves_the_actual_weak_jet)

set_option Elab.async false

private theorem norm_colorRead_apply {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V)
    (c : Fin m) (v : V) : ‖colorRead b c v‖ ≤ ‖v‖ := by
  change ‖b.repr v c‖ ≤ ‖v‖
  exact (PiLp.norm_apply_le (b.repr v) c).trans (b.repr.norm_map v).le

theorem the_same_actual_color_reads_preserve_the_original_adjoint_values :
    ExpectedActualColorReadsKeepTheOriginalAdjointValue := by
  intro m b
  have hReassemble (v : V) : (∑ c : Fin m, colorRead b c v • b c) = v := b.sum_repr v
  refine ⟨fun c => (colorRead b c).opNorm_le_bound zero_le_one ?_, hReassemble, ?_⟩
  · intro v
    simpa only [one_mul] using norm_colorRead_apply b c v
  · intro v w hRead
    calc
      v = ∑ c : Fin m, colorRead b c v • b c := (hReassemble v).symm
      _ = ∑ c : Fin m, colorRead b c w • b c :=
        Finset.sum_congr rfl fun c _ => congrArg (· • b c) (hRead c)
      _ = w := hReassemble w

private theorem colorRead_memLp_le {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V)
    (c : Fin m) {p : ℝ≥0∞} {f : E4 → V} (hf : MemLp f p μ) :
    MemLp (fun x => colorRead b c (f x)) p μ ∧
      eLpNorm (fun x => colorRead b c (f x)) p μ ≤ eLpNorm f p μ := by
  have hMeas : AEStronglyMeasurable (fun x => colorRead b c (f x)) μ :=
    (colorRead b c).continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable
  have hNorm : eLpNorm (fun x => colorRead b c (f x)) p μ ≤ eLpNorm f p μ :=
    eLpNorm_mono_ae hMeas (Eventually.of_forall fun x => norm_colorRead_apply b c (f x))
  exact ⟨hNorm.trans_lt hf.eLpNorm_lt_top, hNorm⟩

private theorem continuous_smul_integrable (ψ : E4 → ℝ) (hψ : Continuous ψ)
    (f : Lp V 2 μ) : Integrable (fun x => ψ x • f x) μ := by
  let _ : IsFiniteMeasure μ := by
    constructor
    rw [OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ,
      Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact measure_ball_lt_top
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E4) 1).exists_bound_of_continuousOn hψ.continuousOn
  have hBound : ∀ᵐ x ∂μ, ‖ψ x‖ ≤ C := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure E4)) (s := Ball)
      Metric.isOpen_ball.measurableSet] with x hx
    exact hC x (Metric.ball_subset_closedBall hx)
  exact ((Lp.memLp f).integrable (by norm_num)).bdd_smul C hψ.aestronglyMeasurable hBound

private theorem colorRead_weakJet {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V)
    (c : Fin m) (u : Jet 2) (hu : weakJet u) (j : Fin 4) :
    lebesgueWeakJet Ball (fun x => colorRead b c (u.1 x))
      (fun x => colorRead b c (u.2 j x)) j := by
  intro ψ hψ hCompact hSupport
  let T : V →L[ℝ] ℝ := colorRead b c
  let D : E4 → ℝ := coordinateDerivative ψ j
  have hD : Continuous D :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hLeft := continuous_smul_integrable ψ hψ.continuous (u.2 j)
  have hRight := continuous_smul_integrable D hD u.1
  change Integrable (fun x => T (u.2 j x) * ψ x) μ ∧
    Integrable (fun x => T (u.1 x) * D x) μ ∧
    (∫ x, T (u.2 j x) * ψ x ∂μ) = -(∫ x, T (u.1 x) * D x ∂μ)
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Function.comp_apply, map_smul, smul_eq_mul, mul_comm] using
      T.integrable_comp hLeft
  · simpa only [Function.comp_apply, map_smul, smul_eq_mul, mul_comm] using
      T.integrable_comp hRight
  · have hVector : (∫ x, ψ x • u.2 j x ∂μ) = -(∫ x, D x • u.1 x ∂μ) :=
      hu ψ hψ hCompact hSupport j
    calc
      (∫ x, T (u.2 j x) * ψ x ∂μ) = T (∫ x, ψ x • u.2 j x ∂μ) := by
        simpa only [map_smul, smul_eq_mul, mul_comm] using T.integral_comp_comm hLeft
      _ = -T (∫ x, D x • u.1 x ∂μ) := by rw [hVector, map_neg]
      _ = -(∫ x, T (u.1 x) * D x ∂μ) := by
        congr 1
        simpa only [map_smul, smul_eq_mul, mul_comm] using (T.integral_comp_comm hRight).symm

theorem the_same_coulomb_color_graph_keeps_its_actual_lebesgue_jets :
    ExpectedActualColorGraphKeepsTheLebesgueJets := by
  let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let _ : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  intro m b X tr a a₄ hGraph hRead
  refine ⟨?_, ?_⟩
  · intro c i
    have hAE : fieldColor b a c i =ᵐ[μ] fun x => colorRead b c (a₄ i x) :=
      (hRead i).mono fun x hx => congrArg (colorRead b c) hx.symm
    obtain ⟨hMem, hNorm⟩ := colorRead_memLp_le b c (Lp.memLp (a₄ i))
    refine ⟨hMem.ae_eq hAE.symm, ?_⟩
    rw [eLpNorm_congr_ae hAE]
    calc
      eLpNorm (fun x => colorRead b c (a₄ i x)) 4 μ ≤ eLpNorm (a₄ i) 4 μ := hNorm
      _ = ENNReal.ofReal ‖a₄ i‖ := by rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
      _ ≤ ENNReal.ofReal ‖a₄‖ := ENNReal.ofReal_le_ofReal (norm_le_pi_norm a₄ i)
  · intro c j i
    have hWeak : weakJet (a i).val := by
      have hMem : (a i).val ∈ (X : Set (Jet 2)) := (a i).property
      rw [hGraph.1] at hMem
      exact hMem
    exact ⟨(colorRead_memLp_le b c (Lp.memLp ((a i).val.2 j))).1,
      colorRead_weakJet b c (a i).val hWeak j⟩

theorem the_same_coulomb_color_graph_keeps_its_actual_physical_density_jets :
    ExpectedActualColorGraphKeepsThePhysicalDensity := by
  let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let _ : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  intro m b X tr a a₄ g G ρ n hGraph hRows hRead
  have hCompact : IsCompact ClosedBall := isCompact_closedBall (0 : E4) 1
  have hNonempty : ClosedBall.Nonempty :=
    ⟨0, Metric.mem_closedBall_self (by norm_num)⟩
  obtain ⟨xmin, hxmin, hmin⟩ :=
    hCompact.exists_isMinOn hNonempty hRows.1.continuous.continuousOn
  obtain ⟨xmax, hxmax, hmax⟩ :=
    hCompact.exists_isMaxOn hNonempty hRows.1.continuous.continuousOn
  have hPositive := fun x hx => (hRows.2.2.1 x hx).1
  have hBounds : ∀ x ∈ ClosedBall, ρ xmin ≤ ρ x ∧ ρ x ≤ ρ xmax :=
    fun x hx => ⟨isMinOn_iff.mp hmin x hx, isMaxOn_iff.mp hmax x hx⟩
  obtain ⟨hPhysicalAC, hLebesgueAC, hMemLp, _, hLpBound, hWeakJet⟩ :=
    the_same_physical_density_preserves_the_actual_weak_jet
      Ball ρ (ρ xmin) (ρ xmax) Metric.isOpen_ball hRows.1.contDiffOn (hPositive xmin hxmin)
      (fun x hx => hBounds x (Metric.ball_subset_closedBall hx))
  obtain ⟨hValues, hJets⟩ := the_same_coulomb_color_graph_keeps_its_actual_lebesgue_jets
    m b X tr a a₄ hGraph hRead
  refine ⟨ρ xmin, ρ xmax, hPositive xmin hxmin, hPositive xmax hxmax, hBounds,
    hPhysicalAC, hLebesgueAC, ?_, ?_⟩
  · intro c i
    refine ⟨(hMemLp _ _).2 (hValues c i).1, ?_⟩
    have hBound := (hLpBound (fieldColor b a c i) 4 (by simp)).2
    have hExponent : (4 : ℝ≥0∞).toReal⁻¹ = (1 / 4 : ℝ) := by norm_num
    rw [hExponent] at hBound
    exact hBound.trans (mul_le_mul' le_rfl (hValues c i).2)
  · intro c j i
    exact ⟨(hMemLp _ _).2 (hJets c j i).1, (hWeakJet _ _ _).2 (hJets c j i).2⟩

end KnotHolonomy.ProofExecution20261113.OriginalCoulombGraphKeepsItsActualPhysicalColorJets
