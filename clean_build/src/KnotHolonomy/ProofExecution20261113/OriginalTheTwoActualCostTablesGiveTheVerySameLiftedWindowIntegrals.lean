import KnotHolonomy.ProofExecution20261113.OriginalTheVerySameEscapingIndicesSelectAllPhysicalResidualsAfterTheThreshold


noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open scoped _root_.Topology ContDiff Manifold Bundle ENNReal NNReal BigOperators InnerProductSpace Classical

set_option maxHeartbeats 1070000000
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.Family.KnotComplement
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest (Measured)
open OriginalASDActualEndPlateausLocalizeTheNativeConnection
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalASDWeakCurvatureTransformsUnderItsActualGauge
open KnotHolonomy.Dots.Development.GaugeGeometry
open CovariantSobolev
open OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness

open OriginalASDEndHigherGraphAndPhysicalDecay

open KnotHolonomy.Dots.Development
open SphereIntegration ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open OriginalASDRegularSourcePRO002NativeEndFiberRead
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalASDNativeAdjointEndDerivativeUsesTheSameBoundaryHilbertConnection
open OriginalASDRegularSourcePRO002NativeEndJointNorm
open Pro002Resume.OriginalEndSmoothMap
open Pro002Resume.OriginalEndJointRankOneCoefficients
open OriginalTheSingleQuaternionEndReadingAlreadyDetectsBothLocationsOfEscape
local notation "F₄" => PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)

namespace KnotHolonomy.ProofExecution20261113.OriginalTheTwoActualCostTablesGiveTheVerySameLiftedWindowIntegrals

universe u

private theorem choose_lifted_row {Y : Type} [MeasurableSpace Y]
    (μ : Measure (ℝ × Y)) (g : ℝ × Y → F₄) (hg : MemLp g 2 μ)
    (ι : (ℝ × Y) ≃ᵐ (ℝ × ULift.{u} Y)) :
    ∃ r : Lp F₄ 2 (μ.map ι), ∀ᵐ p ∂μ, r (ι p) = g p := by
  let G := fun q => g (ι.symm q)
  have hG : MemLp G 2 (μ.map ι) := by
    apply (ι.memLp_map_measure_iff).2
    simpa only [G, Function.comp_def, MeasurableEquiv.symm_apply_apply] using hg
  refine ⟨hG.toLp G, ?_⟩
  have heq : ∀ᵐ q ∂μ.map ι, hG.toLp G q = G q := hG.coeFn_toLp
  filter_upwards [ae_of_ae_map ι.measurable.aemeasurable heq] with p hp
  exact hp.trans (congrArg g (ι.symm_apply_apply p))

theorem the_two_actual_cost_tables_give_the_very_same_lifted_window_integrals :
  ∀ (K : Representative) (ν a : ℕ),
  ∀ (b : ℕ → ℝ) (E₀ : ℝ)
    (vrow : ∀ e : Bool, ℕ × ℕ → ℝ × EndBase K e → Quaternion ℝ × F₄),
  let m₀ := fun (n : ℕ) (e : Bool) =>
    ((volume : Measure ℝ).restrict (Icc (a : ℝ) (b n))).prod (endBaseVolume K ν e)
  (∀ n : ℕ, a ≤ n → ∀ e : Bool,
    MemLp (fun p => (vrow e (a,n) p).2) 2 (m₀ n e) ∧
    (∫ p, (1 + p.1 - (a : ℝ)) * ‖(vrow e (a,n) p).2‖ ^ 2 ∂m₀ n e) ≤ 25 * E₀) →
  let Z := fun e : Bool => ULift.{u} (EndBase K e)
  let f := fun (e : Bool) (p : ℝ × EndBase K e) => (p.1, (ULift.up p.2 : Z e))
  let ν₁ := fun (n : ℕ) (e : Bool) => (m₀ n e).map (f e)
  ∃ r₁ : ∀ n : ℕ, a ≤ n → ∀ e : Bool, Lp F₄ 2 (ν₁ n e),
    ∀ n hn e,
      (∀ᵐ p ∂ν₁ n e, p.1 ∈ Icc (a : ℝ) (b n)) ∧
      (∫ p, (1 + p.1 - (a : ℝ)) * ‖r₁ n hn e p‖ ^ 2 ∂ν₁ n e) ≤ 25 * E₀ ∧
      (∀ᵐ p ∂m₀ n e, r₁ n hn e (f e p) = (vrow e (a,n) p).2) ∧
      ∀ j : ℕ,
        (∫ p in {p : ℝ × Z e | |p.1 - (j : ℝ)| ≤ 2}, ‖r₁ n hn e p‖ ^ 2 ∂ν₁ n e) =
        ∫ p in {p : ℝ × EndBase K e | |p.1 - (j : ℝ)| ≤ 2},
          ‖(vrow e (a,n) p).2‖ ^ 2 ∂m₀ n e := by
  intro K ν a b E₀ vrow m₀ hrows Z f ν₁
  let ι : ∀ e : Bool, (ℝ × EndBase K e) ≃ᵐ (ℝ × Z e) :=
    fun _ => (MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.ulift.symm
  have hchoice : ∀ (n : ℕ) (_hn : a ≤ n) (e : Bool),
      ∃ r : Lp F₄ 2 (ν₁ n e), ∀ᵐ p ∂m₀ n e, r (f e p) = (vrow e (a,n) p).2 := by
    intro n hn e
    exact choose_lifted_row (m₀ n e) (fun p => (vrow e (a,n) p).2)
      (hrows n hn e).1 (ι e)
  choose r₁ hr using hchoice
  refine ⟨r₁, ?_⟩
  intro n hn e
  have heq : ∀ᵐ p ∂m₀ n e, r₁ n hn e (ι e p) = (vrow e (a,n) p).2 :=
    hr n hn e
  refine ⟨?_, ?_, heq, ?_⟩
  · have htime : ∀ᵐ s ∂(volume : Measure ℝ).restrict (Icc (a : ℝ) (b n)),
        s ∈ Icc (a : ℝ) (b n) := ae_restrict_mem measurableSet_Icc
    let _ : SFinite (endBaseVolume K ν e) := by dsimp [endBaseVolume]; infer_instance
    have hbase : ∀ᵐ p ∂m₀ n e, p.1 ∈ Icc (a : ℝ) (b n) :=
      (Measure.quasiMeasurePreserving_fst (ν := endBaseVolume K ν e)).ae htime
    exact ((ι e).measurableEmbedding.ae_map_iff
      (μ := m₀ n e) (p := fun p => p.1 ∈ Icc (a : ℝ) (b n))).2 hbase
  · refine le_trans (le_of_eq ?_) (hrows n hn e).2
    refine (integral_map_equiv (μ := m₀ n e) (ι e)
      (fun p => (1 + p.1 - (a : ℝ)) * ‖r₁ n hn e p‖ ^ 2)).trans ?_
    apply integral_congr_ae
    filter_upwards [heq] with p hp
    exact congrArg (fun z : F₄ => (1 + p.1 - (a : ℝ)) * ‖z‖ ^ 2) hp
  · intro j
    refine (setIntegral_map_equiv (μ := m₀ n e) (ι e)
      (fun p => ‖r₁ n hn e p‖ ^ 2) {p | |p.1 - (j : ℝ)| ≤ 2}).trans ?_
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (s := {p : ℝ × EndBase K e | |p.1 - (j : ℝ)| ≤ 2}) heq] with p hp
    exact congrArg (fun z : F₄ => ‖z‖ ^ 2) hp

private theorem checkedExpected :
  ∀ (K : Representative) (ν a : ℕ),
  ∀ (b : ℕ → ℝ) (E₀ : ℝ)
    (vrow : ∀ e : Bool, ℕ × ℕ → ℝ × EndBase K e → Quaternion ℝ × F₄),
  let m₀ := fun (n : ℕ) (e : Bool) =>
    ((volume : Measure ℝ).restrict (Icc (a : ℝ) (b n))).prod (endBaseVolume K ν e)
  (∀ n : ℕ, a ≤ n → ∀ e : Bool,
    MemLp (fun p => (vrow e (a,n) p).2) 2 (m₀ n e) ∧
    (∫ p, (1 + p.1 - (a : ℝ)) * ‖(vrow e (a,n) p).2‖ ^ 2 ∂m₀ n e) ≤ 25 * E₀) →
  let Z := fun e : Bool => ULift.{u} (EndBase K e)
  let f := fun (e : Bool) (p : ℝ × EndBase K e) => (p.1, (ULift.up p.2 : Z e))
  let ν₁ := fun (n : ℕ) (e : Bool) => (m₀ n e).map (f e)
  ∃ r₁ : ∀ n : ℕ, a ≤ n → ∀ e : Bool, Lp F₄ 2 (ν₁ n e),
    ∀ n hn e,
      (∀ᵐ p ∂ν₁ n e, p.1 ∈ Icc (a : ℝ) (b n)) ∧
      (∫ p, (1 + p.1 - (a : ℝ)) * ‖r₁ n hn e p‖ ^ 2 ∂ν₁ n e) ≤ 25 * E₀ ∧
      (∀ᵐ p ∂m₀ n e, r₁ n hn e (f e p) = (vrow e (a,n) p).2) ∧
      ∀ j : ℕ,
        (∫ p in {p : ℝ × Z e | |p.1 - (j : ℝ)| ≤ 2}, ‖r₁ n hn e p‖ ^ 2 ∂ν₁ n e) =
        ∫ p in {p : ℝ × EndBase K e | |p.1 - (j : ℝ)| ≤ 2},
          ‖(vrow e (a,n) p).2‖ ^ 2 ∂m₀ n e := the_two_actual_cost_tables_give_the_very_same_lifted_window_integrals.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheTwoActualCostTablesGiveTheVerySameLiftedWindowIntegrals
