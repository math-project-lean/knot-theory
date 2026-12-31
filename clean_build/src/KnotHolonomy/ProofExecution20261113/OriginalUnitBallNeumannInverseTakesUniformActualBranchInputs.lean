import KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3HasItsActualPhysicalWeightedNeumannInverse
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3HasItsActualCurvedNeumannInverse
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallMetricSuppliesItsActualBracketNoFlux

noncomputable section
open Set MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators Matrix InnerProductSpace
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallNeumannInverseTakesUniformActualBranchInputs

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball ClosedBall Sphere μ σ MetricField)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet actualTraceGraph)

abbrev L3 := Lp V 3 μ
abbrev L3Boundary := Lp V 3 σ
abbrev L3Difference := Lp V 3 (σ.prod σ)
abbrev SecondJet := L3 × ((Fin 4 → L3) × (Fin 4 → Fin 4 → L3))
abbrev bracket := OriginalASDDataToCoulombQuotient.originalModelCommutatorBilinear
abbrev D (f : E4 → ℝ) (i : Fin 4) (x : E4) := fderiv ℝ f x (S4StereographicMetric.basis i)

def weak (f d : L3) (i : Fin 4) : Prop :=
  ∀ ψ : E4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ball →
    (∫ x : E4, ψ x • d x ∂μ) = -(∫ x : E4, D ψ i x • f x ∂μ)

def gap (h : Sphere → V) (q : Sphere × Sphere) : V :=
  ((Real.arccos (inner ℝ (q.1 : E4) (q.2 : E4))) ^ (5 / 3 : ℝ))⁻¹ • (h q.2 - h q.1)

def ExpectedActualUniformNeumannBranchInput : Prop :=
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (X : Submodule ℝ (Jet 3)) (tr : X →L[ℝ] L3Boundary), actualTraceGraph X tr →
  ∃ (W : Submodule ℝ SecondJet) (Trace : Submodule ℝ (L3Boundary × L3Difference)),
    (W : Set SecondJet) = {a | (∀ i, weak a.1 (a.2.1 i) i) ∧ ∀ i j, weak (a.2.1 i) (a.2.2 i j) j} ∧
    (Trace : Set (L3Boundary × L3Difference)) =
      {a | (fun q : Sphere × Sphere => a.2 q) =ᵐ[σ.prod σ] gap (fun θ => a.1 θ)} ∧
    IsClosed (W : Set SecondJet) ∧ CompleteSpace W ∧ IsClosed (Trace : Set (L3Boundary × L3Difference)) ∧
    CompleteSpace Trace ∧
    let Data := L3 × Trace
    ∃ (avg : W →L[ℝ] V) (defect : Data →L[ℝ] V),
      (∀ a : W, avg a = (μ Set.univ).toReal⁻¹ • (∫ x : E4, a.val.1 x ∂μ)) ∧
      (∀ y : Data, defect y = (∫ x : E4, y.1 x ∂μ) + (∫ θ : Sphere, y.2.val.1 θ ∂σ)) ∧
      let W₀ := LinearMap.ker avg.toLinearMap
      let Y₀ := LinearMap.ker defect.toLinearMap
      IsClosed (W₀ : Set W) ∧ CompleteSpace W₀ ∧ IsClosed (Y₀ : Set Data) ∧ CompleteSpace Y₀ ∧
      ∃ grad : W₀ →L[ℝ] (Fin 4 → X),
        (∀ u : W₀, ∀ j, (grad u j).val = (u.val.val.2.1 j, u.val.val.2.2 j)) ∧
        ∀ g : MetricField, (∀ i j, ContDiff ℝ ∞ (fun x => g x i j)) →
          (∀ x ∈ ClosedBall, (g x).PosDef) → g 0 = 1 →
          ∃ (ρ : E4 → ℝ) (G : MetricField) (r₀ ε Cinv : ℝ),
            ContDiff ℝ ∞ ρ ∧ (∀ i j, ContDiff ℝ ∞ (fun x => G x i j)) ∧
            (∀ x ∈ ClosedBall, ρ x = Real.sqrt (g x).det ∧ 0 < ρ x ∧ G x = ρ x • (g x)⁻¹) ∧
            ρ 0 = 1 ∧ G 0 = 1 ∧ 0 < r₀ ∧ r₀ ≤ 1 ∧ 0 < ε ∧ 0 ≤ Cinv ∧
            ∀ r : ℝ, 0 ≤ r → r ≤ r₀ →
              let gᵣ := fun x : E4 => g (r • x)
              let Gᵣ := fun x : E4 => G (r • x)
              let ρᵣ := fun x : E4 => ρ (r • x)
              let n := fun θ : Sphere =>
                let x : E4 := θ
                let u := fun i : Fin 4 => x i
                (Real.sqrt (dotProduct u (((gᵣ x)⁻¹).mulVec u)))⁻¹ • ((gᵣ x)⁻¹).mulVec u
              ∀ (a : Fin 4 → X) (a₄ : Fin 4 → Lp V 4 μ),
                (∀ j, (fun x : E4 => a₄ j x) =ᵐ[μ] fun x => (a j).val.1 x) →
                ‖a₄‖ < ε →
                (fun x : E4 => -(ρᵣ x)⁻¹ •
                  (∑ i : Fin 4, ∑ j : Fin 4,
                    (D (fun y : E4 => Gᵣ y i j) i x • (a j).val.1 x + Gᵣ x i j • (a j).val.2 i x)))
                    =ᵐ[μ] 0 →
                (fun θ : Sphere => ∑ j : Fin 4, n θ j • tr (a j) θ) =ᵐ[σ] 0 →
                ∃ (c : Fin 4 → Lp V 4 μ) (L : W₀ →L[ℝ] Y₀) (K : Y₀ →L[ℝ] W₀),
                  (∀ i, (fun x : E4 => c i x) =ᵐ[μ] fun x => ∑ j : Fin 4, Gᵣ x i j • (a j).val.1 x) ∧
                  L.comp K = ContinuousLinearMap.id ℝ Y₀ ∧ K.comp L = ContinuousLinearMap.id ℝ W₀ ∧
                  (∀ y : Y₀, ‖(K y).val.val‖ ≤ Cinv * ‖y.val‖) ∧
                  ∀ u : W₀,
                    ((fun x : E4 => (L u).val.1 x) =ᵐ[μ]
                      fun x => (∑ i : Fin 4, ∑ j : Fin 4,
                        (D (fun y : E4 => Gᵣ y i j) i x • u.val.val.2.1 j x +
                          Gᵣ x i j • u.val.val.2.2 j i x)) +
                        ∑ i : Fin 4, bracket (c i x) (u.val.val.2.1 i x)) ∧
                    ((fun θ : Sphere => (L u).val.2.val.1 θ) =ᵐ[σ]
                      fun θ => -(∑ i : Fin 4, ∑ j : Fin 4,
                        ((θ : E4) i * Gᵣ (θ : E4) i j) • tr (grad u j) θ))


open Filter
open private same_smooth_limits unit_dilation_closed metric_divergence_agrees from
  KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3HasItsActualPhysicalWeightedNeumannInverse
open private metric_rows_l4 from
  KnotHolonomy.ProofExecution20261113.OriginalUnitBallMetricSuppliesItsActualBracketNoFlux
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (smoothRead)

local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 14000000
set_option synthInstance.maxHeartbeats 300000
set_option maxSynthPendingDepth 4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private abbrev TraceAmbient := L3Boundary × L3Difference
private abbrev L4 := Lp V 4 μ
private abbrev weakPair (a : Jet 3) : Prop :=
  ∀ (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ball →
    ∀ i : Fin 4, (∫ x : E4, ψ x • a.2 i x ∂μ) = -(∫ x : E4, D ψ i x • a.1 x ∂μ)

private theorem weak_pair_reorder (a : Jet 3) : weakPair a ↔ ∀ i, weak a.1 (a.2 i) i :=
  ⟨fun h i ψ hs hc ht => h ψ hs hc ht i, fun h ψ hs hc ht i => h i ψ hs hc ht⟩

private theorem trace_first_slot_eq {X : Submodule ℝ (Jet 3)} {Trace : Submodule ℝ TraceAmbient}
    {tr : X →L[ℝ] L3Boundary} (hGraph : actualTraceGraph X tr) (Tr : X →L[ℝ] Trace)
    (hSmooth : ∀ (F : E4 → V) (a : X), ContDiff ℝ ∞ F → HasCompactSupport F →
      smoothRead a.val F → (fun θ : Sphere => (Tr a).val.1 θ) =ᵐ[σ] fun θ => F (θ : E4)) :
    ∀ a : X, (Tr a).val.1 = tr a := by
  let first : X →L[ℝ] L3Boundary :=
    (ContinuousLinearMap.fst ℝ L3Boundary L3Difference).comp (Trace.subtypeL.comp Tr)
  have hEq : first = tr := by
    apply same_smooth_limits
    intro x
    obtain ⟨F, aₙ, hF, hLim⟩ := hGraph.2.2 x
    refine ⟨aₙ, hLim, ?_⟩
    intro n
    obtain ⟨hs, hc, hRead⟩ := hF n
    change (Tr (aₙ n)).val.1 = tr (aₙ n)
    exact Lp.ext ((hSmooth (F n) (aₙ n) hs hc hRead).trans
      (hGraph.2.1 (aₙ n) (F n) hs hc hRead).symm)
  exact fun a => DFunLike.congr_fun hEq a

private theorem uniform_coefficient_bound (G : MetricField)
    (hG : ∀ i j, ContDiff ℝ ∞ (fun x => G x i j)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ ClosedBall, ∀ i j, |G x i j| ≤ M := by
  have hC : IsCompact ClosedBall := isCompact_closedBall _ _
  choose B hB using fun i j : Fin 4 =>
    hC.exists_bound_of_continuousOn (hG i j).continuous.continuousOn
  let M : ℝ := ∑ i : Fin 4, ∑ j : Fin 4, max 0 (B i j)
  have hSum (i j : Fin 4) : max 0 (B i j) ≤ M := by
    have hInner : max 0 (B i j) ≤ ∑ k : Fin 4, max 0 (B i k) :=
      Finset.single_le_sum (fun k _ => le_max_left 0 (B i k)) (Finset.mem_univ j)
    exact hInner.trans (Finset.single_le_sum
      (fun k _ => Finset.sum_nonneg fun l _ => le_max_left 0 (B k l)) (Finset.mem_univ i))
  refine ⟨M, Finset.sum_nonneg (fun i _ => Finset.sum_nonneg fun j _ => le_max_left 0 (B i j)), ?_⟩
  intro x hx i j
  rw [← Real.norm_eq_abs]
  exact (hB i j x hx).trans ((le_max_right _ _).trans (hSum i j))

private theorem coefficient_rows_stay_small {X : Submodule ℝ (Jet 3)}
    (G : MetricField) (M ε : ℝ) (hM : 0 ≤ M)
    (hG : ∀ i j, ContDiff ℝ ∞ (fun x => G x i j))
    (hBound : ∀ x ∈ ClosedBall, ∀ i j, |G x i j| ≤ M)
    (a : Fin 4 → X) (a₄ c : Fin 4 → L4)
    (hRead : ∀ j, (fun x : E4 => a₄ j x) =ᵐ[μ] fun x => (a j).val.1 x)
    (hc : ∀ i, (fun x : E4 => c i x) =ᵐ[μ] fun x => ∑ j : Fin 4, G x i j • (a j).val.1 x)
    (hSmall : ‖a₄‖ < ε / (1 + 16 * M)) : (∑ i : Fin 4, ‖c i‖) < ε := by
  have hBall : ∀ᵐ x ∂μ, x ∈ ClosedBall :=
    (ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun _ hx => Metric.ball_subset_closedBall hx
  obtain ⟨d, hd, _, hNorm⟩ := metric_rows_l4 G M a₄
    (fun i j => (hG i j).continuous.measurable)
    (fun i j => hBall.mono fun x hx => hBound x hx i j)
  have hEqual (i : Fin 4) : c i = d i := by
    apply Lp.ext
    have hSame : (fun x : E4 => ∑ j : Fin 4, G x i j • (a j).val.1 x) =ᵐ[μ]
        fun x => ∑ j : Fin 4, G x i j • a₄ j x := by
      filter_upwards [ae_all_iff.mpr hRead] with x hx
      exact Finset.sum_congr rfl fun j _ => congrArg (fun v : V => G x i j • v) (hx j).symm
    exact (hc i).trans (hSame.trans (hd i).symm)
  have hPi : (∑ j : Fin 4, ‖a₄ j‖) ≤ 4 * ‖a₄‖ := by
    calc
      _ ≤ ∑ _ : Fin 4, ‖a₄‖ := Finset.sum_le_sum fun j _ => norm_le_pi_norm a₄ j
      _ = _ := by norm_num [Finset.sum_const, nsmul_eq_mul]
  have hDenom : 0 < 1 + 16 * M := by linarith only [hM]
  calc
    _ = ∑ i : Fin 4, ‖d i‖ := Finset.sum_congr rfl fun i _ => congrArg (fun x : L4 => ‖x‖) (hEqual i)
    _ ≤ 4 * M * (∑ j : Fin 4, ‖a₄ j‖) := hNorm
    _ ≤ 4 * M * (4 * ‖a₄‖) := mul_le_mul_of_nonneg_left hPi (by positivity)
    _ ≤ ‖a₄‖ * (1 + 16 * M) := by nlinarith only [norm_nonneg a₄]
    _ < ε := (lt_div_iff₀ hDenom).1 hSmall

private def metricDefectRows
    {W : Submodule ℝ SecondJet} {Trace : Submodule ℝ TraceAmbient} {X : Submodule ℝ (Jet 3)}
    (avg : W →L[ℝ] V) (defect : (L3 × Trace) →L[ℝ] V)
    (Tr : X →L[ℝ] Trace) (grad : LinearMap.ker avg.toLinearMap →L[ℝ] (Fin 4 → X))
    (G : MetricField) (E : LinearMap.ker avg.toLinearMap →L[ℝ] LinearMap.ker defect.toLinearMap) : Prop :=
  let Gdiff := fun x : E4 => G x - 1
  ∀ u : LinearMap.ker avg.toLinearMap,
    ((fun x : E4 => (E u).val.1 x) =ᵐ[μ]
      fun x => ∑ i : Fin 4, ∑ j : Fin 4,
        (D (fun y : E4 => Gdiff y i j) i x • (grad u j).val.1 x + Gdiff x i j • (grad u j).val.2 i x)) ∧
    ((fun θ : Sphere => (E u).val.2.val.1 θ) =ᵐ[σ]
      fun θ => -(∑ i : Fin 4, ∑ j : Fin 4,
        ((θ : E4) i * Gdiff (θ : E4) i j) • (Tr (grad u j)).val.1 θ))

private theorem zero_metric_defect_rows
    {W : Submodule ℝ SecondJet} {Trace : Submodule ℝ TraceAmbient} {X : Submodule ℝ (Jet 3)}
    (avg : W →L[ℝ] V) (defect : (L3 × Trace) →L[ℝ] V)
    (Tr : X →L[ℝ] Trace) (grad : LinearMap.ker avg.toLinearMap →L[ℝ] (Fin 4 → X)) :
    metricDefectRows avg defect Tr grad (fun _ => 1) 0 := by
  intro u
  have hBulkLeft : (fun x : E4 => (0 : L3) x) =ᵐ[μ] fun _ => (0 : V) := Lp.coeFn_zero V 3 μ
  have hSphLeft : (fun θ : Sphere => (0 : L3Boundary) θ) =ᵐ[σ] fun _ => (0 : V) := Lp.coeFn_zero V 3 σ
  constructor
  · change (fun x : E4 => (0 : L3) x) =ᵐ[μ]
      fun x => ∑ i : Fin 4, ∑ j : Fin 4,
        (D (fun _ : E4 => ((1 : Matrix (Fin 4) (Fin 4) ℝ) - 1) i j) i x • (grad u j).val.1 x +
          ((1 : Matrix (Fin 4) (Fin 4) ℝ) - 1) i j • (grad u j).val.2 i x)
    simpa only [D, sub_self, Matrix.zero_apply, fderiv_const_apply, _root_.zero_apply, zero_smul,
      add_zero, Finset.sum_const_zero] using hBulkLeft
  · change (fun θ : Sphere => (0 : L3Boundary) θ) =ᵐ[σ]
      fun θ => -(∑ i : Fin 4, ∑ j : Fin 4,
        ((θ : E4) i * ((1 : Matrix (Fin 4) (Fin 4) ℝ) - 1) i j) • (Tr (grad u j)).val.1 θ)
    simpa only [sub_self, Matrix.zero_apply, mul_zero, zero_smul, Finset.sum_const_zero, neg_zero]
      using hSphLeft

private abbrev MeanZero {W : Submodule ℝ SecondJet} (avg : W →L[ℝ] V) :=
  LinearMap.ker avg.toLinearMap

private abbrev Compatible {Trace : Submodule ℝ TraceAmbient} (defect : (L3 × Trace) →L[ℝ] V) :=
  LinearMap.ker defect.toLinearMap

private def NoFlux (c : Fin 4 → L4) : Prop :=
  ∀ u : E4 → V, ContDiff ℝ ∞ u → HasCompactSupport u →
    (∫ x : E4, ∑ i : Fin 4, bracket (c i x) (fderiv ℝ u x (S4StereographicMetric.basis i)) ∂μ) = 0

private def BracketRows {W : Submodule ℝ SecondJet} {Trace : Submodule ℝ TraceAmbient}
    (avg : W →L[ℝ] V) (defect : (L3 × Trace) →L[ℝ] V) (c : Fin 4 → L4)
    (Pa : MeanZero avg →L[ℝ] Compatible defect) : Prop :=
  ∀ u : MeanZero avg,
    ((fun x : E4 => (Pa u).val.1 x) =ᵐ[μ] fun x => ∑ i : Fin 4, bracket (c i x) (u.val.val.2.1 i x)) ∧
    (Pa u).val.2 = 0

private def InverseRows {W : Submodule ℝ SecondJet} {Trace : Submodule ℝ TraceAmbient}
    {avg : W →L[ℝ] V} {defect : (L3 × Trace) →L[ℝ] V}
    (L : MeanZero avg →L[ℝ] Compatible defect)
    (K : Compatible defect →L[ℝ] MeanZero avg) (C : ℝ) : Prop :=
  L.comp K = ContinuousLinearMap.id ℝ (Compatible defect) ∧
  K.comp L = ContinuousLinearMap.id ℝ (MeanZero avg) ∧
  ∀ y : Compatible defect, ‖(K y).val.val‖ ≤ C * ‖y.val‖

private def PositiveDilation
    {W : Submodule ℝ SecondJet} {Trace : Submodule ℝ TraceAmbient} {X : Submodule ℝ (Jet 3)}
    {avg : W →L[ℝ] V} {defect : (L3 × Trace) →L[ℝ] V}
    (Tr : X →L[ℝ] Trace) (grad : MeanZero avg →L[ℝ] (Fin 4 → X))
    (L : MeanZero avg →L[ℝ] Compatible defect) (G : MetricField) (r₀ ε Λ : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → r ≤ r₀ →
    ∃ E : MeanZero avg →L[ℝ] Compatible defect,
      metricDefectRows avg defect Tr grad (fun x => G (r • x)) E ∧
      ∀ c : Fin 4 → L4, NoFlux c → (∑ i : Fin 4, ‖c i‖) < ε →
        ∃ (Pa : MeanZero avg →L[ℝ] Compatible defect)
          (Ja Jg : Compatible defect →L[ℝ] MeanZero avg),
          BracketRows avg defect c Pa ∧
          InverseRows (L + Pa : MeanZero avg →L[ℝ] Compatible defect) Ja Λ ∧
          InverseRows (L + Pa + E : MeanZero avg →L[ℝ] Compatible defect) Jg (2 * Λ)

private def ParentDilation
    {W : Submodule ℝ SecondJet} {Trace : Submodule ℝ TraceAmbient} {X : Submodule ℝ (Jet 3)}
    {avg : W →L[ℝ] V} {defect : (L3 × Trace) →L[ℝ] V}
    (Tr : X →L[ℝ] Trace) (grad : MeanZero avg →L[ℝ] (Fin 4 → X))
    (L : MeanZero avg →L[ℝ] Compatible defect) (ε Λ : ℝ) : Prop :=
  ∀ g : MetricField, (∀ i j, ContDiff ℝ ∞ (fun x => g x i j)) →
    (∀ x ∈ ClosedBall, (g x).PosDef) → g 0 = 1 →
    ∃ (ρ : E4 → ℝ) (G : MetricField) (r₀ : ℝ),
      ContDiff ℝ ∞ ρ ∧ (∀ i j, ContDiff ℝ ∞ (fun x => G x i j)) ∧
      (∀ x ∈ ClosedBall, ρ x = Real.sqrt (g x).det ∧ 0 < ρ x ∧ G x = ρ x • (g x)⁻¹) ∧
      G 0 = 1 ∧ 0 < r₀ ∧ r₀ ≤ 1 ∧
      PositiveDilation Tr grad L G r₀ ε Λ

private def ParentBranch (X : Submodule ℝ (Jet 3)) : Prop :=
  ∃ (W : Submodule ℝ SecondJet) (Trace : Submodule ℝ TraceAmbient),
    (W : Set SecondJet) = {a | (∀ i, weak a.1 (a.2.1 i) i) ∧ ∀ i j, weak (a.2.1 i) (a.2.2 i j) j} ∧
    (Trace : Set TraceAmbient) = {a | (fun q : Sphere × Sphere => a.2 q) =ᵐ[σ.prod σ] gap (fun θ => a.1 θ)} ∧
    IsClosed (W : Set SecondJet) ∧ CompleteSpace W ∧ IsClosed (Trace : Set TraceAmbient) ∧
    CompleteSpace Trace ∧
    ∃ (avg : W →L[ℝ] V) (defect : (L3 × Trace) →L[ℝ] V),
      (∀ a : W, avg a = (μ Set.univ).toReal⁻¹ • (∫ x : E4, a.val.1 x ∂μ)) ∧
      (∀ y : L3 × Trace, defect y = (∫ x : E4, y.1 x ∂μ) + (∫ θ : Sphere, y.2.val.1 θ ∂σ)) ∧
      IsClosed (MeanZero avg : Set W) ∧ CompleteSpace (MeanZero avg) ∧
      IsClosed (Compatible defect : Set (L3 × Trace)) ∧ CompleteSpace (Compatible defect) ∧
      ∃ (Tr : X →L[ℝ] Trace) (grad : MeanZero avg →L[ℝ] (Fin 4 → X))
        (L : MeanZero avg →L[ℝ] Compatible defect),
        (∀ (F : E4 → V) (a : X), ContDiff ℝ ∞ F → HasCompactSupport F → smoothRead a.val F →
          (fun θ : Sphere => (Tr a).val.1 θ) =ᵐ[σ] fun θ => F (θ : E4)) ∧
        (∀ u : MeanZero avg, ∀ j, (grad u j).val = (u.val.val.2.1 j, u.val.val.2.2 j)) ∧
        (∀ u : MeanZero avg, (L u).val.1 = ∑ i : Fin 4, u.val.val.2.2 i i) ∧
        (∀ u : MeanZero avg, ∀ ψ : E4 → ℝ, ContDiff ℝ ∞ ψ →
          (∑ i : Fin 4, ∫ x : E4, D ψ i x • u.val.val.2.1 i x ∂μ) =
            -(∫ x : E4, ψ x • (L u).val.1 x ∂μ) - (∫ θ : Sphere, ψ (θ : E4) • (L u).val.2.val.1 θ ∂σ)) ∧
        ∃ ε Λ : ℝ, 0 < ε ∧ 0 ≤ Λ ∧ ParentDilation Tr grad L ε Λ

private theorem actual_raw_parent_branch :
    ∃ X : Submodule ℝ (Jet 3), (X : Set (Jet 3)) = {a | weakPair a} ∧ ParentBranch X := by
  have hCurved :=
    OriginalUnitBallP3HasItsActualCurvedNeumannInverse.the_same_unit_ball_p3_has_its_actual_curved_neumann_inverse
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hScalar⟩ := hCurved
  obtain ⟨_, _, _, _, _, _, hEstimate⟩ := hScalar
  obtain ⟨Ap, hAp, _, _, hLiftPackage⟩ := hEstimate
  obtain ⟨_, _, _, hWeakPackage⟩ := hLiftPackage
  obtain ⟨Trace, W, hTraceRaw, hWRaw, hTraceClosed, hWClosed, hTraceComplete, hWComplete,
    _, hMapPackage⟩ := hWeakPackage
  obtain ⟨defect, avg, lap, hDefect, hAvg, hLap, hYClosed, hAClosed, hYComplete,
    hAComplete, hInversePackage⟩ := hMapPackage
  obtain ⟨_, _, _, _, hForwardPackage⟩ := hInversePackage
  obtain ⟨L, hLBulk, hLGreen, _, _, hBracketPackage⟩ := hForwardPackage
  obtain ⟨_, _, ε, hε, Xflat, hXflat, hTrPackage⟩ := hBracketPackage
  let X : Submodule ℝ (Jet 3) := Xflat
  obtain ⟨Tr, _, _, _, _, hTrCore, _, _, hGradient⟩ := hTrPackage
  obtain ⟨grad, _, hGrad, hDilation⟩ := hGradient
  let T : Submodule ℝ TraceAmbient := Trace
  let WW : Submodule ℝ SecondJet := W
  let graphAt (e : ℝ) : Set TraceAmbient := {a |
    (fun q : Sphere × Sphere => a.2 q) =ᵐ[σ.prod σ] fun q =>
      ((Real.arccos (inner ℝ (q.1 : E4) (q.2 : E4))) ^ e)⁻¹ • (a.1 q.2 - a.1 q.1)}
  have hRaw : (T : Set TraceAmbient) = graphAt (((3 : ℝ) + 2) / 3) := hTraceRaw
  have hTrace : (T : Set TraceAmbient) =
      {a | (fun q : Sphere × Sphere => a.2 q) =ᵐ[σ.prod σ] gap (fun θ => a.1 θ)} :=
    hRaw.trans (congrArg graphAt (by norm_num : ((3 : ℝ) + 2) / 3 = 5 / 3))
  have hW : (WW : Set SecondJet) =
      {a | (∀ i, weak a.1 (a.2.1 i) i) ∧ ∀ i j, weak (a.2.1 i) (a.2.2 i j) j} := hWRaw
  let Λ : ℝ := 2 * (3 * (Module.finrank ℝ V : ℝ) * Ap)
  have hΛ : 0 ≤ Λ := by
    unfold Λ
    exact mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hAp.le)
  refine ⟨X, hXflat, WW, T, hW, hTrace, hWClosed, hWComplete, hTraceClosed, hTraceComplete, avg, defect,
    hAvg, hDefect, hAClosed, hAComplete, hYClosed, hYComplete, Tr, grad, L,
    (fun F a hs hc hh => (hTrCore F a hs hc hh).1), hGrad,
    (fun u => (hLBulk u).trans (hLap u.val)), hLGreen, ε, Λ, hε, hΛ, ?_⟩
  intro g hg hPos hOrigin
  obtain ⟨ρ, G, hρ, hG, hRows, hGOrigin, r₀, hr₀, hr₀One, hMetric⟩ := hDilation g hg hPos hOrigin
  refine ⟨ρ, G, r₀, hρ, hG, hRows, hGOrigin, hr₀, hr₀One, ?_⟩
  intro r hr hrBound
  obtain ⟨E, _, hE, hBracket⟩ := hMetric r hr hrBound
  refine ⟨E, fun u => ⟨(hE u).1, (hE u).2.1⟩, ?_⟩
  intro c hc hSmall
  obtain ⟨Pa, hPa, _, hPerturbed⟩ := hBracket c hc
  obtain ⟨_, Ja, _, _, _, hJaNorm, _, hJaLeft, hJaRight, hCurvedInv⟩ := hPerturbed hSmall
  obtain ⟨_, Jg, _, _, _, hJgNorm, hJgLeft, hJgRight⟩ := hCurvedInv
  refine ⟨Pa, Ja, Jg, fun u => (hPa u).2.2.2, ?_, ?_⟩
  · exact ⟨hJaLeft, hJaRight, hJaNorm⟩
  · exact ⟨hJgLeft, hJgRight, hJgNorm⟩

private theorem actual_parent_branch (X : Submodule ℝ (Jet 3)) (tr : X →L[ℝ] L3Boundary)
    (hGraph : actualTraceGraph X tr) : ParentBranch X := by
  obtain ⟨Xflat, hXflat, hBranch⟩ := actual_raw_parent_branch
  have hDom : Xflat = X := SetLike.coe_injective (hXflat.trans hGraph.1.symm)
  exact hDom ▸ hBranch

private def gramNormal (g : MetricField) (θ : Sphere) : Fin 4 → ℝ :=
  let x : E4 := θ
  let u := fun i : Fin 4 => x i
  (Real.sqrt (dotProduct u (((g x)⁻¹).mulVec u)))⁻¹ • ((g x)⁻¹).mulVec u

private theorem same_metric_coulomb_columns {X : Submodule ℝ (Jet 3)}
    (tr : X →L[ℝ] L3Boundary) (hGraph : actualTraceGraph X tr)
    (Trace : Submodule ℝ TraceAmbient)
    (hTrace : (Trace : Set TraceAmbient) =
      {a | (fun q : Sphere × Sphere => a.2 q) =ᵐ[σ.prod σ] gap (fun θ => a.1 θ)})
    (hTraceComplete : CompleteSpace Trace)
    (g G : MetricField) (ρ : E4 → ℝ)
    (hg : ∀ i j, ContDiff ℝ ∞ (fun x => g x i j))
    (hPos : ∀ x ∈ ClosedBall, (g x).PosDef)
    (hRows : ∀ x ∈ ClosedBall, ρ x = Real.sqrt (g x).det ∧ 0 < ρ x ∧ G x = ρ x • (g x)⁻¹)
    (a : Fin 4 → X) (a₄ : Fin 4 → L4)
    (hMatch : ∀ j, (fun x : E4 => a₄ j x) =ᵐ[μ] fun x => (a j).val.1 x)
    (hδ : (fun x : E4 => -(ρ x)⁻¹ •
      (∑ i : Fin 4, ∑ j : Fin 4, (D (fun y : E4 => G y i j) i x • (a j).val.1 x +
        G x i j • (a j).val.2 i x))) =ᵐ[μ] 0)
    (haNormal : (fun θ : Sphere => ∑ j : Fin 4, gramNormal g θ j • tr (a j) θ) =ᵐ[σ] 0) :
    ∃ c : Fin 4 → L4,
      (∀ i, (fun x : E4 => c i x) =ᵐ[μ] fun x => ∑ j : Fin 4, G x i j • (a j).val.1 x) ∧ NoFlux c := by
  have hFluxPackage :=
    OriginalUnitBallMetricSuppliesItsActualBracketNoFlux.the_same_unit_ball_metric_supplies_its_actual_bracket_no_flux
      Trace hTrace hTraceComplete
  obtain ⟨Xflux, hXflux, TrFlux, _, _, _, _, hTrFluxCore, _, hFlux⟩ := hFluxPackage
  obtain ⟨ρflux, _, Gflux, nflux, _, _, multiply, hFluxRows, hFluxNormal,
    _, _, _, hMultiply, hCoulomb⟩ := hFlux g hg hPos
  clear hFlux
  have hFluxDomain : Xflux = X := SetLike.coe_injective (hXflux.trans hGraph.1.symm)
  subst Xflux
  have hTrFlux := trace_first_slot_eq hGraph TrFlux
    (fun F b hs hc hRead => (hTrFluxCore F b hs hc hRead).1)
  have hρflux : EqOn ρflux ρ ClosedBall := fun x hx =>
    (hFluxRows x hx).2.1.trans (hRows x hx).1.symm
  have hGflux : EqOn Gflux G ClosedBall := by
    intro x hx
    calc
      Gflux x = ρflux x • (g x)⁻¹ := (hFluxRows x hx).2.2
      _ = ρ x • (g x)⁻¹ := congrArg (fun v : ℝ => v • (g x)⁻¹) (hρflux hx)
      _ = G x := (hRows x hx).2.2.symm
  have hNormalEq (θ : Sphere) : nflux θ = gramNormal g θ := (hFluxNormal θ).2.2.1
  have hBall : ∀ᵐ x ∂μ, x ∈ Ball := ae_restrict_mem Metric.isOpen_ball.measurableSet
  have hδflux :
      (fun x : E4 => -(ρflux x)⁻¹ •
        (∑ i : Fin 4, ∑ j : Fin 4,
          (D (fun y : E4 => Gflux y i j) i x • (a j).val.1 x + Gflux x i j • (a j).val.2 i x)))
        =ᵐ[μ] 0 := by
    filter_upwards [hBall, hδ] with x hx hδx
    have hxC := Metric.ball_subset_closedBall hx
    have hSameDiv := metric_divergence_agrees hGflux hx
      (fun j => (a j).val.1 x) (fun j i => (a j).val.2 i x)
    change -(ρ x)⁻¹ • (∑ i : Fin 4, ∑ j : Fin 4,
      (D (fun y : E4 => G y i j) i x • (a j).val.1 x + G x i j • (a j).val.2 i x)) = 0 at hδx
    change -(ρflux x)⁻¹ • (∑ i : Fin 4, ∑ j : Fin 4,
      (D (fun y : E4 => Gflux y i j) i x • (a j).val.1 x + Gflux x i j • (a j).val.2 i x)) = 0
    rw [hρflux hxC, hSameDiv]
    exact hδx
  have hNormalFlux :
      (fun θ : Sphere => ∑ j : Fin 4, nflux θ j • (TrFlux (a j)).val.1 θ) =ᵐ[σ] 0 := by
    apply EventuallyEq.trans _ haNormal
    apply Eventually.of_forall
    intro θ
    exact Finset.sum_congr rfl fun j _ =>
      congrArg₂ (fun (k : ℝ) (b : L3Boundary) => k • b θ)
        (congrFun (hNormalEq θ) j) (hTrFlux (a j))
  obtain ⟨c, hc, _, _, _, _, hNoFlux⟩ := hCoulomb a a₄ hMatch hδflux hNormalFlux
  refine ⟨c, ?_, hNoFlux⟩
  intro i
  refine ((hc i).trans (hMultiply a i).1).trans ?_
  filter_upwards [hBall] with x hx
  exact congrArg (fun B : Matrix (Fin 4) (Fin 4) ℝ => ∑ j : Fin 4, B i j • (a j).val.1 x)
    (hGflux (Metric.ball_subset_closedBall hx))

private theorem select_metric_inverse
    {W : Submodule ℝ SecondJet} {Trace : Submodule ℝ TraceAmbient} {X : Submodule ℝ (Jet 3)}
    {avg : W →L[ℝ] V} {defect : (L3 × Trace) →L[ℝ] V}
    (Tr : X →L[ℝ] Trace) (grad : MeanZero avg →L[ℝ] (Fin 4 → X))
    (L : MeanZero avg →L[ℝ] Compatible defect) (G : MetricField) (r₀ ε Λ : ℝ)
    (hGOrigin : G 0 = 1) (hr₀ : 0 < r₀) (hΛ : 0 ≤ Λ)
    (hMetric : PositiveDilation Tr grad L G r₀ ε Λ)
    (r : ℝ) (hr : 0 ≤ r) (hrBound : r ≤ r₀) (c : Fin 4 → L4)
    (hNoFlux : NoFlux c) (hcSmall : (∑ i : Fin 4, ‖c i‖) < ε) :
    ∃ (E Pa : MeanZero avg →L[ℝ] Compatible defect) (K : Compatible defect →L[ℝ] MeanZero avg),
      metricDefectRows avg defect Tr grad (fun x => G (r • x)) E ∧
      BracketRows avg defect c Pa ∧
      InverseRows (avg := avg) (defect := defect) (L + Pa + E) K (2 * Λ) := by
  let s := if r = 0 then r₀ / 2 else r
  have hsPos : 0 < s := by
    dsimp only [s]
    split
    · exact half_pos hr₀
    · rename_i hZero
      exact lt_of_le_of_ne hr (Ne.symm hZero)
  have hsBound : s ≤ r₀ := by
    dsimp only [s]
    split
    · exact (half_lt_self hr₀).le
    · exact hrBound
  refine (hMetric s hsPos hsBound).elim (fun E hEPackage => ?_)
  have hE := hEPackage.1
  refine (hEPackage.2 c hNoFlux hcSmall).elim (fun Pa hPaPackage => ?_)
  refine hPaPackage.elim (fun Ja hJaPackage => ?_)
  refine hJaPackage.elim (fun Jg hInverseData => ?_)
  have hPa := hInverseData.1
  have hJa := hInverseData.2.1
  have hJg := hInverseData.2.2
  by_cases hZero : r = 0
  · have hGZero : (fun x : E4 => G (r • x)) = fun _ : E4 => (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
      funext x
      rw [hZero, zero_smul, hGOrigin]
    refine ⟨0, Pa, Ja, ?_, hPa, ?_⟩
    · rw [hGZero]
      exact zero_metric_defect_rows avg defect Tr grad
    · unfold InverseRows at hJa ⊢
      refine ⟨?_, ?_, ?_⟩
      · simpa only [add_zero] using hJa.1
      · simpa only [add_zero] using hJa.2.1
      · intro y
        exact (hJa.2.2 y).trans (mul_le_mul_of_nonneg_right
          (by linarith only [hΛ]) (norm_nonneg _))
  · have hs : s = r := ite_eq_right hZero
    rw [hs] at hE
    exact ⟨E, Pa, Jg, hE, hPa, hJg⟩

private def PhysicalRows
    {W : Submodule ℝ SecondJet} {Trace : Submodule ℝ TraceAmbient} {X : Submodule ℝ (Jet 3)}
    (avg : W →L[ℝ] V) (defect : (L3 × Trace) →L[ℝ] V)
    (tr : X →L[ℝ] L3Boundary) (grad : MeanZero avg →L[ℝ] (Fin 4 → X))
    (G : MetricField) (L : MeanZero avg →L[ℝ] Compatible defect) (c : Fin 4 → L4) : Prop :=
  ∀ u : MeanZero avg,
    ((fun x : E4 => (L u).val.1 x) =ᵐ[μ]
      fun x => (∑ i : Fin 4, ∑ j : Fin 4,
        (D (fun y : E4 => G y i j) i x • u.val.val.2.1 j x +
          G x i j • u.val.val.2.2 j i x)) +
        ∑ i : Fin 4, bracket (c i x) (u.val.val.2.1 i x)) ∧
    ((fun θ : Sphere => (L u).val.2.val.1 θ) =ᵐ[σ]
      fun θ => -(∑ i : Fin 4, ∑ j : Fin 4,
        ((θ : E4) i * G (θ : E4) i j) • tr (grad u j) θ))

private theorem same_physical_signed_rows
    {W : Submodule ℝ SecondJet} {Trace : Submodule ℝ TraceAmbient} {X : Submodule ℝ (Jet 3)}
    (avg : W →L[ℝ] V) (defect : (L3 × Trace) →L[ℝ] V)
    (tr : X →L[ℝ] L3Boundary) (hGraph : actualTraceGraph X tr)
    (Tr : X →L[ℝ] Trace) (grad : MeanZero avg →L[ℝ] (Fin 4 → X))
    (L : MeanZero avg →L[ℝ] Compatible defect)
    (hTrace : (Trace : Set TraceAmbient) =
      {a | (fun q : Sphere × Sphere => a.2 q) =ᵐ[σ.prod σ] gap (fun θ => a.1 θ)})
    (hTraceComplete : CompleteSpace Trace)
    (hW : (W : Set SecondJet) =
      {a | (∀ i, weak a.1 (a.2.1 i) i) ∧ ∀ i j, weak (a.2.1 i) (a.2.2 i j) j})
    (hDefect : ∀ y : L3 × Trace, defect y =
      (∫ x : E4, y.1 x ∂μ) + (∫ θ : Sphere, y.2.val.1 θ ∂σ))
    (hTrSmooth : ∀ (F : E4 → V) (a : X), ContDiff ℝ ∞ F → HasCompactSupport F → smoothRead a.val F →
      (fun θ : Sphere => (Tr a).val.1 θ) =ᵐ[σ] fun θ => F (θ : E4))
    (hGrad : ∀ u : MeanZero avg, ∀ j, (grad u j).val = (u.val.val.2.1 j, u.val.val.2.2 j))
    (hLBulk : ∀ u : MeanZero avg, (L u).val.1 = ∑ i : Fin 4, u.val.val.2.2 i i)
    (hLGreen : ∀ u : MeanZero avg, ∀ ψ : E4 → ℝ, ContDiff ℝ ∞ ψ →
      (∑ i : Fin 4, ∫ x : E4, D ψ i x • u.val.val.2.1 i x ∂μ) =
        -(∫ x : E4, ψ x • (L u).val.1 x ∂μ) - (∫ θ : Sphere, ψ (θ : E4) • (L u).val.2.val.1 θ ∂σ)) :
    ∀ (G : MetricField), (∀ i j, ContDiff ℝ ∞ (fun x => G x i j)) →
      ∀ (E Pa : MeanZero avg →L[ℝ] Compatible defect) (c : Fin 4 → L4),
        metricDefectRows avg defect Tr grad G E → BracketRows avg defect c Pa →
        PhysicalRows avg defect tr grad G (L + Pa + E) c := by
  have hWPair : (W : Set SecondJet) =
      {a | weakPair (a.1, a.2.1) ∧ ∀ i : Fin 4, weakPair (a.2.1 i, a.2.2 i)} :=
    hW.trans (Set.ext fun a =>
      and_congr (weak_pair_reorder (a.1, a.2.1)).symm
        (forall_congr' fun i => (weak_pair_reorder (a.2.1 i, a.2.2 i)).symm))
  have hTr := trace_first_slot_eq hGraph Tr hTrSmooth
  intro G hG E Pa c hE hPa u
  have hOut :=
    OriginalUnitBallP3CurvedNeumannMapHasItsActualSignedRows.the_same_unit_ball_p3_curved_neumann_map_has_its_actual_signed_rows
      Trace W hTrace hTraceComplete hWPair avg defect hDefect X Tr grad hGraph.1 hTrSmooth hGrad
      L hLBulk hLGreen G hG E Pa c hPa hE u
  refine ⟨hOut.1, hOut.2.trans ?_⟩
  apply Eventually.of_forall
  intro θ
  apply congrArg (fun v : V => -v)
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact congrArg (fun b : L3Boundary => ((θ : E4) i * G (θ : E4) i j) • b θ)
    (hTr (grad u j))

private def UniformMetricFamily
    {W : Submodule ℝ SecondJet} {Trace : Submodule ℝ TraceAmbient} {X : Submodule ℝ (Jet 3)}
    (avg : W →L[ℝ] V) (defect : (L3 × Trace) →L[ℝ] V)
    (tr : X →L[ℝ] L3Boundary) (grad : MeanZero avg →L[ℝ] (Fin 4 → X)) : Prop :=
  let W₀ := MeanZero avg
  let Y₀ := Compatible defect
  ∀ g : MetricField, (∀ i j, ContDiff ℝ ∞ (fun x => g x i j)) →
    (∀ x ∈ ClosedBall, (g x).PosDef) → g 0 = 1 →
    ∃ (ρ : E4 → ℝ) (G : MetricField) (r₀ ε Cinv : ℝ),
      ContDiff ℝ ∞ ρ ∧ (∀ i j, ContDiff ℝ ∞ (fun x => G x i j)) ∧
      (∀ x ∈ ClosedBall, ρ x = Real.sqrt (g x).det ∧ 0 < ρ x ∧ G x = ρ x • (g x)⁻¹) ∧
      ρ 0 = 1 ∧ G 0 = 1 ∧ 0 < r₀ ∧ r₀ ≤ 1 ∧ 0 < ε ∧ 0 ≤ Cinv ∧
      ∀ r : ℝ, 0 ≤ r → r ≤ r₀ →
        let gᵣ := fun x : E4 => g (r • x)
        let Gᵣ := fun x : E4 => G (r • x)
        let ρᵣ := fun x : E4 => ρ (r • x)
        let n := fun θ : Sphere =>
          let x : E4 := θ
          let u := fun i : Fin 4 => x i
          (Real.sqrt (dotProduct u (((gᵣ x)⁻¹).mulVec u)))⁻¹ • ((gᵣ x)⁻¹).mulVec u
        ∀ (a : Fin 4 → X) (a₄ : Fin 4 → Lp V 4 μ),
          (∀ j, (fun x : E4 => a₄ j x) =ᵐ[μ] fun x => (a j).val.1 x) →
          ‖a₄‖ < ε →
          (fun x : E4 => -(ρᵣ x)⁻¹ •
            (∑ i : Fin 4, ∑ j : Fin 4,
              (D (fun y : E4 => Gᵣ y i j) i x • (a j).val.1 x + Gᵣ x i j • (a j).val.2 i x)))
              =ᵐ[μ] 0 →
          (fun θ : Sphere => ∑ j : Fin 4, n θ j • tr (a j) θ) =ᵐ[σ] 0 →
          ∃ (c : Fin 4 → Lp V 4 μ) (L : W₀ →L[ℝ] Y₀) (K : Y₀ →L[ℝ] W₀),
            (∀ i, (fun x : E4 => c i x) =ᵐ[μ] fun x => ∑ j : Fin 4, Gᵣ x i j • (a j).val.1 x) ∧
            L.comp K = ContinuousLinearMap.id ℝ Y₀ ∧ K.comp L = ContinuousLinearMap.id ℝ W₀ ∧
            (∀ y : Y₀, ‖(K y).val.val‖ ≤ Cinv * ‖y.val‖) ∧
            ∀ u : W₀,
              ((fun x : E4 => (L u).val.1 x) =ᵐ[μ]
                fun x => (∑ i : Fin 4, ∑ j : Fin 4,
                  (D (fun y : E4 => Gᵣ y i j) i x • u.val.val.2.1 j x +
                    Gᵣ x i j • u.val.val.2.2 j i x)) +
                  ∑ i : Fin 4, bracket (c i x) (u.val.val.2.1 i x)) ∧
              ((fun θ : Sphere => (L u).val.2.val.1 θ) =ᵐ[σ]
                fun θ => -(∑ i : Fin 4, ∑ j : Fin 4,
                  ((θ : E4) i * Gᵣ (θ : E4) i j) • tr (grad u j) θ))

private theorem uniform_metric_family
    {W : Submodule ℝ SecondJet} {Trace : Submodule ℝ TraceAmbient} {X : Submodule ℝ (Jet 3)}
    (avg : W →L[ℝ] V) (defect : (L3 × Trace) →L[ℝ] V)
    (tr : X →L[ℝ] L3Boundary) (hGraph : actualTraceGraph X tr)
    (Tr : X →L[ℝ] Trace) (grad : MeanZero avg →L[ℝ] (Fin 4 → X))
    (Lflat : MeanZero avg →L[ℝ] Compatible defect)
    (hTrace : (Trace : Set TraceAmbient) =
      {a | (fun q : Sphere × Sphere => a.2 q) =ᵐ[σ.prod σ] gap (fun θ => a.1 θ)})
    (hTraceComplete : CompleteSpace Trace)
    (εflat Λ : ℝ) (hεflat : 0 < εflat) (hΛ : 0 ≤ Λ)
    (hDilation : ParentDilation Tr grad Lflat εflat Λ)
    (hSigned : ∀ (G : MetricField), (∀ i j, ContDiff ℝ ∞ (fun x => G x i j)) →
      ∀ (E Pa : MeanZero avg →L[ℝ] Compatible defect) (c : Fin 4 → L4),
        metricDefectRows avg defect Tr grad G E → BracketRows avg defect c Pa →
        PhysicalRows avg defect tr grad G (Lflat + Pa + E) c) :
    UniformMetricFamily avg defect tr grad := by
  dsimp only [UniformMetricFamily]
  intro g hg hPos hOrigin
  refine (hDilation g hg hPos hOrigin).elim (fun ρ hDensity => ?_)
  refine hDensity.elim (fun G hGram => ?_)
  refine hGram.elim (fun r₀ hMetricData => ?_)
  have hρ := hMetricData.1
  have hG := hMetricData.2.1
  have hRows := hMetricData.2.2.1
  have hGOrigin := hMetricData.2.2.2.1
  have hr₀ := hMetricData.2.2.2.2.1
  have hr₀One := hMetricData.2.2.2.2.2.1
  have hMetric := hMetricData.2.2.2.2.2.2
  clear hMetricData
  refine (uniform_coefficient_bound G hG).elim (fun M hMdata => ?_)
  have hM := hMdata.1
  have hMbound := hMdata.2
  clear hMdata
  have hρOrigin : ρ 0 = 1 := by
    have h0 : (0 : E4) ∈ ClosedBall := Metric.mem_closedBall_self zero_le_one
    rw [(hRows 0 h0).1, hOrigin, Matrix.det_one, Real.sqrt_one]
  let Γ : ℝ := 2 * Λ
  let ε : ℝ := εflat / (1 + 16 * M)
  have hε : 0 < ε := div_pos hεflat (by linarith only [hM])
  refine ⟨ρ, G, r₀, ε, Γ, hρ, hG, hRows, hρOrigin, hGOrigin, hr₀, hr₀One, hε,
    mul_nonneg (by norm_num) hΛ, ?_⟩
  intro r hr hrBound
  try dsimp only
  let gᵣ (x : E4) := g (r • x)
  let Gᵣ (x : E4) := G (r • x)
  let ρᵣ (x : E4) := ρ (r • x)
  have hArg : ContDiff ℝ ∞ (fun x : E4 => r • x) := ContDiff.const_smul r contDiff_id
  have hgᵣ (i j : Fin 4) : ContDiff ℝ ∞ (fun x => gᵣ x i j) := (hg i j).comp hArg
  have hGᵣ (i j : Fin 4) : ContDiff ℝ ∞ (fun x => Gᵣ x i j) := (hG i j).comp hArg
  have hMaps (x : E4) (hx : x ∈ ClosedBall) : r • x ∈ ClosedBall :=
    unit_dilation_closed r hr (hrBound.trans hr₀One) x hx
  intro a a₄ hMatch hSmall hδ haNormal
  refine (same_metric_coulomb_columns tr hGraph Trace hTrace hTraceComplete
    gᵣ Gᵣ ρᵣ hgᵣ (fun x hx => hPos _ (hMaps x hx)) (fun x hx => hRows _ (hMaps x hx))
    a a₄ hMatch hδ haNormal).elim (fun c hC => ?_)
  have hcExact := hC.1
  have hNoFlux := hC.2
  clear hC
  have hcSmall : (∑ i : Fin 4, ‖c i‖) < εflat :=
    coefficient_rows_stay_small Gᵣ M εflat hM hGᵣ
      (fun x hx => hMbound _ (hMaps x hx)) a a₄ c hMatch hcExact hSmall
  refine (select_metric_inverse Tr grad Lflat G r₀ εflat Λ hGOrigin hr₀ hΛ hMetric
    r hr hrBound c hNoFlux hcSmall).elim (fun E hMetricInverse => ?_)
  refine hMetricInverse.elim (fun Pa hPaInverse => ?_)
  refine hPaInverse.elim (fun K hRowsInverse => ?_)
  have hE := hRowsInverse.1
  have hPaSigned := hRowsInverse.2.1
  have hLeft := hRowsInverse.2.2.1
  have hRight := hRowsInverse.2.2.2.1
  have hK := hRowsInverse.2.2.2.2
  clear hRowsInverse
  let W₀ := LinearMap.ker avg.toLinearMap
  let Y₀ := LinearMap.ker defect.toLinearMap
  exact ⟨c, (Lflat + Pa + E : W₀ →L[ℝ] Y₀), K, hcExact, hLeft, hRight, hK,
    hSigned Gᵣ hGᵣ E Pa c hE hPaSigned⟩

set_option backward.isDefEq.respectTransparency true in
theorem the_same_unit_ball_neumann_inverse_takes_uniform_actual_branch_inputs :
    ExpectedActualUniformNeumannBranchInput := by
  intro X tr hGraph
  obtain ⟨W, Trace, hW, hTrace, hWClosed, hWComplete, hTraceClosed, hTraceComplete,
    avg, defect, hAvg, hDefect, hAClosed, hAComplete, hYClosed, hYComplete, TrFlat, grad,
    Lflat, hTrFlatSmooth, hGrad, hLBulk, hLGreen, εflat, Λ, hεflat, hΛ, hDilation⟩ :=
    actual_parent_branch X tr hGraph
  have hSigned := same_physical_signed_rows avg defect tr hGraph TrFlat grad Lflat
    hTrace hTraceComplete hW hDefect hTrFlatSmooth hGrad hLBulk hLGreen
  have hUniform := uniform_metric_family avg defect tr hGraph TrFlat grad Lflat hTrace hTraceComplete
    εflat Λ hεflat hΛ hDilation hSigned
  exact ⟨W, Trace, hW, hTrace, hWClosed, hWComplete, hTraceClosed, hTraceComplete,
    avg, defect, hAvg, hDefect, hAClosed, hAComplete, hYClosed, hYComplete, grad, hGrad, hUniform⟩

#print axioms the_same_unit_ball_neumann_inverse_takes_uniform_actual_branch_inputs

end KnotHolonomy.ProofExecution20261113.OriginalUnitBallNeumannInverseTakesUniformActualBranchInputs
