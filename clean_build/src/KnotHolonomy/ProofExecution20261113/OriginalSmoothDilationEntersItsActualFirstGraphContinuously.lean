import KnotHolonomy.ProofExecution20261113.OriginalFirstWeakGraphHasItsActualMixedGaugeMultiplications
import KnotHolonomy.ProofExecution20261113.OriginalSmoothDilationGaugesHaveTheirActualStrongFirstJets

noncomputable section
open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal ContDiff
set_option Elab.async false
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 180000

namespace KnotHolonomy.ProofExecution20261113.OriginalSmoothDilationEntersItsActualFirstGraphContinuously

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Sphere μ σ)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet actualTraceGraph)
open OriginalUnitBallConnectionDilationKeepsItsActualCurvatureAndEnergy (dilatedConnection)
open OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets (direction)

local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

scoped instance (priority := 1100) firstGraphNormedSpace (X : Submodule ℝ (Jet 3)) :
    NormedSpace ℝ X where
  norm_smul_le c x := by
    change ‖c • x.val‖ ≤ ‖c‖ * ‖x.val‖
    exact norm_smul_le c x.val

def ExpectedActualFirstGraphHasItsContinuousCriticalReads : Prop :=
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (12 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (X : Submodule ℝ (Jet 3)) (tr : X →L[ℝ] Lp V 3 σ), actualTraceGraph X tr →
    ∃ (E₄ : X →L[ℝ] Lp V 4 μ) (E₁₂ : X →L[ℝ] Lp V 12 μ) (C : ℝ),
      0 < C ∧
      ∀ a : X, ‖E₄ a‖ ≤ C * ‖a‖ ∧ ‖E₁₂ a‖ ≤ C * ‖a‖ ∧
        ((fun x : E4 => E₄ a x) =ᵐ[μ] fun x => a.val.1 x) ∧
        ((fun x : E4 => E₁₂ a x) =ᵐ[μ] fun x => a.val.1 x)

def ExpectedActualSmoothDilationEntersItsFirstGraphContinuously : Prop :=
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (X : Submodule ℝ (Jet 3)) (tr : X →L[ℝ] Lp V 3 σ), actualTraceGraph X tr →
    ∀ A : Fin 4 → E4 → V, (∀ i, ContDiff ℝ ∞ (A i)) →
      ∃ raw : ℝ → Fin 4 → X,
        Continuous raw ∧ raw 0 = 0 ∧
        ∀ (r : ℝ) (i : Fin 4),
          ((fun x : E4 => (raw r i).val.1 x) =ᵐ[μ] dilatedConnection r A i) ∧
          ∀ k, (fun x : E4 => (raw r i).val.2 k x) =ᵐ[μ] direction (dilatedConnection r A i) k

set_option backward.isDefEq.respectTransparency false

open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (weakJet)
open OriginalFirstWeakGraphHasItsActualMixedGaugeMultiplications
  (firstRows the_same_first_graph_has_its_actual_critical_continuous_read)
open OriginalUnitBallSecondWeakJetsHaveTheirActualContinuousRepresentative (Closed readClosed)

open private smooth_weak from
  KnotHolonomy.ProofExecution20261113.OriginalFirstWeakGraphHasItsActualMixedGaugeMultiplications
open private derivative_of_dilated_connection from
  KnotHolonomy.ProofExecution20261113.OriginalUnitBallConnectionDilationKeepsItsActualCurvatureAndEnergy

private instance : IsFiniteMeasure μ := by
  constructor
  rw [μ, Measure.restrict_apply MeasurableSet.univ, univ_inter]
  exact measure_ball_lt_top

private def finiteLpInclusion {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hle : q ≤ p) (hexp : 0 ≤ 1 / q.toReal - 1 / p.toReal) : Lp V p μ →L[ℝ] Lp V q μ :=
  let L : Lp V p μ →ₗ[ℝ] Lp V q μ :=
    { toFun := fun f => ⟨f.val, Lp.antitone hle f.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  L.mkContinuous (μ univ ^ (1 / q.toReal - 1 / p.toReal)).toReal <| by
    intro f
    let g : E4 → V := f
    have hMeas : AEStronglyMeasurable g μ := Lp.aestronglyMeasurable f
    have hLp : eLpNorm g q μ ≤
        eLpNorm g p μ * μ univ ^ (1 / q.toReal - 1 / p.toReal) :=
      eLpNorm_le_eLpNorm_mul_rpow_measure_univ hle hMeas
    have hFactor : μ univ ^ (1 / q.toReal - 1 / p.toReal) ≠ (∞ : ℝ≥0∞) :=
      ENNReal.rpow_ne_top_of_nonneg hexp (measure_ne_top _ _)
    change (eLpNorm f q μ).toReal ≤
      (μ univ ^ (1 / q.toReal - 1 / p.toReal)).toReal * (eLpNorm f p μ).toReal
    rw [mul_comm, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f) hFactor) hLp

private theorem finiteLpInclusion_read {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hle : q ≤ p) (hexp : 0 ≤ 1 / q.toReal - 1 / p.toReal) (f : Lp V p μ) :
    (fun x : E4 => finiteLpInclusion hle hexp f x) =ᵐ[μ] fun x => f x :=
  Eventually.of_forall (fun _ => rfl)

private theorem firstRows_iff_weakJet (a : Jet 3) : firstRows a ↔ weakJet a :=
  ⟨fun h ψ hψ hK hB i => h i ψ hψ hK hB, fun h i ψ hψ hK hB => h ψ hψ hK hB i⟩

theorem the_same_actual_first_graph_has_its_continuous_critical_reads :
    ExpectedActualFirstGraphHasItsContinuousCriticalReads := by
  let : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  let : Fact (1 ≤ (12 : ℝ≥0∞)) := ⟨by norm_num⟩
  intro X tr hGraph
  have hFirst : (X : Set (Jet 3)) = {a | firstRows a} :=
    hGraph.1.trans (Set.ext fun a => (firstRows_iff_weakJet a).symm)
  obtain ⟨E₁₂, C, hC, hNorm, hRep⟩ :=
    the_same_first_graph_has_its_actual_critical_continuous_read V X hFirst
  have hle : (4 : ℝ≥0∞) ≤ 12 := by norm_num
  have hexp : 0 ≤ 1 / (4 : ℝ≥0∞).toReal - 1 / (12 : ℝ≥0∞).toReal := by norm_num
  let I : Lp V 12 μ →L[ℝ] Lp V 4 μ := finiteLpInclusion hle hexp
  let E₄ : X →L[ℝ] Lp V 4 μ := I.comp E₁₂
  let C' := max C (‖I‖ * C)
  refine ⟨E₄, E₁₂, C', hC.trans_le (le_max_left _ _), fun a => ?_⟩
  have h₁₂ : ‖E₁₂ a‖ ≤ C * ‖a‖ :=
    (E₁₂.le_opNorm a).trans (mul_le_mul_of_nonneg_right hNorm (norm_nonneg a))
  refine ⟨?_, h₁₂.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg a)),
    (finiteLpInclusion_read hle hexp (E₁₂ a)).trans (hRep a), hRep a⟩
  change ‖I (E₁₂ a)‖ ≤ C' * ‖a‖
  calc
    _ ≤ ‖I‖ * ‖E₁₂ a‖ := I.le_opNorm _
    _ ≤ ‖I‖ * (C * ‖a‖) := mul_le_mul_of_nonneg_left h₁₂ (norm_nonneg I)
    _ = (‖I‖ * C) * ‖a‖ := (mul_assoc _ _ _).symm
    _ ≤ C' * ‖a‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg a)

private theorem read_closed_on_ball
    (T : C(Closed, V) →L[ℝ] Lp V 3 μ)
    (hT : ∀ F, (fun x : E4 => T F x) =ᵐ[μ] readClosed F)
    (F : C(Closed, V)) (f : E4 → V) (hf : ∀ x : Closed, F x = f x) :
    (fun x : E4 => T F x) =ᵐ[μ] f := by
  have hBall : ∀ᵐ x ∂μ, x ∈ Metric.ball (0 : E4) 1 :=
    ae_restrict_mem Metric.isOpen_ball.measurableSet
  filter_upwards [hT F, hBall] with x hx hxb
  have hc := Metric.ball_subset_closedBall hxb
  rw [hx]
  simpa only [readClosed, dite_eq_left hc] using hf ⟨x, hc⟩

private theorem direction_dilation (A : Fin 4 → E4 → V)
    (hA : ∀ i, ContDiff ℝ ∞ (A i)) (r : ℝ) (i k : Fin 4) (x : E4) :
    direction (dilatedConnection r A i) k x = r ^ 2 • direction (A i) k (r • x) :=
  derivative_of_dilated_connection isOpen_univ (fun j => (hA j).contDiffOn)
    r x (mem_univ _) i (S4StereographicMetric.basis k)

theorem the_same_smooth_dilation_enters_its_actual_first_graph_continuously :
    ExpectedActualSmoothDilationEntersItsFirstGraphContinuously := by
  let : CompactSpace Closed := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E4) 1)
  intro X tr hGraph A hA
  obtain ⟨Ttop, hTtop, _⟩ :=
    OriginalSmoothDilationGaugesHaveTheirActualStrongFirstJets.the_actual_continuous_closed_reads_have_their_bounded_carriers V
  have hle : (3 : ℝ≥0∞) ≤ ⊤ := le_top
  have hexp : 0 ≤ 1 / (3 : ℝ≥0∞).toReal - 1 / (∞ : ℝ≥0∞).toReal := by norm_num
  let I : Lp V ∞ μ →L[ℝ] Lp V 3 μ := finiteLpInclusion hle hexp
  let T : C(Closed, V) →L[ℝ] Lp V 3 μ := I.comp Ttop
  have hT (F : C(Closed, V)) : (fun x : E4 => T F x) =ᵐ[μ] readClosed F :=
    (finiteLpInclusion_read hle hexp (Ttop F)).trans (hTtop F)
  let dilate (z : ℝ × Closed) : E4 := z.1 • (z.2 : E4)
  have hDilate : Continuous dilate := continuous_fst.smul (continuous_subtype_val.comp continuous_snd)
  have hDirection (i k : Fin 4) : Continuous (direction (A i) k) :=
    ((hA i).continuous_fderiv (by simp)).clm_apply continuous_const
  let value (i : Fin 4) : C(ℝ × Closed, V) :=
    ⟨fun z => z.1 • A i (dilate z), continuous_fst.smul ((hA i).continuous.comp hDilate)⟩
  let row (i k : Fin 4) : C(ℝ × Closed, V) :=
    ⟨fun z => z.1 ^ 2 • direction (A i) k (dilate z),
      (continuous_fst.pow 2).smul ((hDirection i k).comp hDilate)⟩
  let jet (r : ℝ) (i : Fin 4) : Jet 3 :=
    (T ((value i).curry r), fun k => T ((row i k).curry r))
  have hJetContinuous (i : Fin 4) : Continuous (fun r => jet r i) :=
    (T.continuous.comp (value i).curry.continuous).prodMk
      (continuous_pi fun k => T.continuous.comp (row i k).curry.continuous)
  have hValue (r : ℝ) (i : Fin 4) :
      (fun x : E4 => (jet r i).1 x) =ᵐ[μ] dilatedConnection r A i :=
    read_closed_on_ball T hT ((value i).curry r) _ (fun _ => rfl)
  have hRow (r : ℝ) (i k : Fin 4) :
      (fun x : E4 => (jet r i).2 k x) =ᵐ[μ] direction (dilatedConnection r A i) k :=
    read_closed_on_ball T hT ((row i k).curry r) _ (fun x => (direction_dilation A hA r i k x).symm)
  have hJet (r : ℝ) (i : Fin 4) : jet r i ∈ X := by
    change jet r i ∈ (X : Set (Jet 3))
    rw [hGraph.1]
    apply (firstRows_iff_weakJet (jet r i)).mp
    intro k
    have hSmooth : ContDiff ℝ ∞ (dilatedConnection r A i) :=
      ((hA i).comp (contDiff_id.const_smul r)).const_smul r
    exact smooth_weak hSmooth k (hValue r i) (hRow r i k)
  let raw (r : ℝ) (i : Fin 4) : X := ⟨jet r i, hJet r i⟩
  refine ⟨raw, continuous_pi (fun i => (hJetContinuous i).subtype_mk (fun r => hJet r i)),
    ?_, fun r i => ⟨hValue r i, hRow r i⟩⟩
  have hValue0 (i : Fin 4) : (value i).curry 0 = 0 := by
    apply ContinuousMap.ext
    intro x
    change (0 : ℝ) • A i (dilate (0, x)) = 0
    exact zero_smul _ _
  have hRow0 (i k : Fin 4) : (row i k).curry 0 = 0 := by
    apply ContinuousMap.ext
    intro x
    change (0 : ℝ) ^ 2 • direction (A i) k (dilate (0, x)) = 0
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_smul]
  funext i
  apply Subtype.ext
  change jet 0 i = 0
  apply Prod.ext
  · change T ((value i).curry 0) = 0
    rw [hValue0, map_zero]
  · funext k
    change T ((row i k).curry 0) = 0
    rw [hRow0, map_zero]

end KnotHolonomy.ProofExecution20261113.OriginalSmoothDilationEntersItsActualFirstGraphContinuously

#print axioms KnotHolonomy.ProofExecution20261113.OriginalSmoothDilationEntersItsActualFirstGraphContinuously.the_same_actual_first_graph_has_its_continuous_critical_reads
#print axioms KnotHolonomy.ProofExecution20261113.OriginalSmoothDilationEntersItsActualFirstGraphContinuously.the_same_smooth_dilation_enters_its_actual_first_graph_continuously
