import KnotHolonomy.ProofExecution20261113.PrepD190ZeroCoreSynchronizedGaugesKeepTheirActualScaledBudgetActualPair
import KnotHolonomy.ProofExecution20261113.OriginalFiniteCoulombAtlasHasItsCommonNativeLimit
import KnotHolonomy.ProofExecution20261113.OriginalObservedBubbleAtlasHasItsSamePositiveNativeLimit
import KnotHolonomy.ProofExecution20261113.OriginalDelayedCoulombChartsKeepTheirActualCommonStages
import KnotHolonomy.ProofExecution20261113.OriginalDelayedNativeChartStagesSupplyTheirActualSamePairJets
import KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapExhaustionHasItsActualGlobalLimits
import KnotHolonomy.ProofExecution20261113.OriginalDelayedNativeAtlasKeepsAllItsActualLimitsWithOneSmoothCocycle

noncomputable section
open Set Filter MeasureTheory Matrix KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ENNReal ContDiff BigOperators BoundedContinuousFunction
  InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

namespace KnotHolonomy.ProofExecution20261113.OriginalPuncturedD190AtlasHasItsActualCommonVariableRadiusClock

open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate
  (E4 V MetricField Ball ClosedBall Sphere μ σ)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet actualTraceGraph)
open OriginalBallMetricChoicesShareTheirActualFirstRows (physicalCoefficientRows)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues
  (BoundaryTrace metricDelta traceNormal)
open OriginalDilationCurvatureHasItsActualCriticalSlots (Curvature)
open OriginalH1GaugeHasItsActualWeakSecondJet (GaugeSecondJet weakMatrixSecond)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualAd matrixRead curvatureRow)
open OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge
  (integerDeck integerLift integerRotationEntry)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows
  (positiveProjectedPair nativePairRead)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open OriginalPhysicalCoulombHasItsSameLocalW16 (physicalVolume)
open OriginalDeckCoulombGaugeGivesItsActualPhysicalW16 (SamePhysicalLocalW16)
open OriginalProtectedAffineMassIsItsActualWeakCurvatureEnergy (protectedCurvatureDensity)
open OriginalCoulombOverlapHasItsActualRelativeGauge
  (overlapGaugeValue overlapRelativeRow overlapRelativeSecondRow)
open OriginalRelativeCoulombOverlapKeepsItsActualLimit (MatrixOverlapJet)
open OriginalCoulombOverlapWindowsShareTheirActualSubsequence (OverlapWindowLimit)
open OriginalCoulombOverlapExhaustionHasItsActualGlobalLimits
  (IsActualOverlapCompactExhaustion ExhaustedOverlapRowsOf
   the_actual_open_overlap_has_its_own_compact_exhaustion)
open OriginalFiniteCoulombAtlasHasItsCommonNativeLimit
  (NativeCoulombStage NativeCoulombStageBounds stageEnergy NativeCoulombLimit
    NativeCoulombLimitOf the_same_actual_finite_coulomb_atlas_has_its_common_native_limit)
open OriginalNativeAtlasLimitSuppliesItsActualSmallWindowRows
  (nativeLimitValue actualStageNativeValue)
open OriginalWeakPolarComparisonCarriesItsActualSobolevJets (derivativeRow)
open OriginalCoulombAtlasHasItsActualAffineOverlapJets (actualAtlasCoordinateTransition)
open OriginalGoodBallCoulombHasItsSameHolderFields (innerBall)

open PrepD190ZeroCoreSynchronizedGaugesKeepTheirActualScaledBudget.Synchronized
  (the_same_separator_good_cover_keeps_the_scaled_stage_budgets)
open OriginalDelayedCoulombChartsKeepTheirActualCommonStages
  (the_actual_delayed_coulomb_charts_keep_their_same_common_stages)
open OriginalDelayedNativeChartStagesSupplyTheirActualSamePairJets
  (the_actual_delayed_native_chart_stages_supply_their_same_pair_jets)
open OriginalDelayedNativeAtlasKeepsAllItsActualLimitsWithOneSmoothCocycle
  (the_actual_delayed_native_atlas_keeps_its_same_limits_with_one_smooth_cocycle)
open private core_cutoff from
  KnotHolonomy.ProofExecution20261113.OriginalObservedBubbleAtlasHasItsSamePositiveNativeLimit

/-- One selected D194 chart for all uses, with an absolute delay; in particular,
    the proof does not reselect a gauge after a pair has been named. -/
def OriginalSlot {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V)
    {X : Submodule ℝ (Jet 2)} (tr : BoundaryTrace 2 X)
    (ε δ E Q C₃ C₆ Csec CH₁ M α : ℝ) (ν ell : ℕ) (x₀ : E4) (U : Set E4)
    (g₀ : MetricField) (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (e : ℕ → E4 → ℝ) (ι : ℕ → ℕ) (Y : ℕ → E4) (s : ℕ → ℝ)
    (z : E4) (r : ℝ) (N order : ℕ) (stage : ℕ → NativeCoulombStage X)
    (v : ℕ → GaugeSecondJet) (Ain : ℕ → Fin 4 → X) : Prop :=
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  let F₀ := fun n x => curvatureRow (fun i => A n i x) (fun i j => J n i j x)
  let ξ₀ := fun n x => positiveProjectedPair (g₀ x) (nativePairRead (F₀ n x))
  let observed := fun n => (volume : Measure E4).withDensity (fun x => ENNReal.ofReal (e n x))
  let base := fun n => Y n + s n • z
  let l := fun n => s n * r
  let ψ := fun n (x : E4) => base n + l n • x
  let tail := fun n => n + N
  let fixed := ∀ n (k : ℤ), integerDeck ν k (base n - x₀) = base n - x₀
  NativeCoulombStageBounds b (Metric.closedBall (0 : E4) (3/16)) E 8 Q C₃ C₆ Csec δ M stage ∧
  (∀ n, weakMatrixSecond (v n) ∧
    ((fun x : E4 => (v n).1 x) =ᵐ[μ] fun x => ((stage n).aGauge x : Matrix2))) ∧
  (∀ n, ∀ᵐ x ∂μ, ∀ i, (v n).2.1 i x =
    ((stage n).aGauge x : Matrix2) * matrixRead (l (tail n) • A (ι (tail n)) i (ψ (tail n) x)) -
      matrixRead (((stage n).a i).val.1 x) * ((stage n).aGauge x : Matrix2)) ∧
  (∀ n, (stage n).scale = l (tail n) ∧
    (stage n).e = (fun x => (l (tail n))^4 * e (ι (tail n)) (ψ (tail n) x)) ∧
    0 < l (tail n) ∧ l (tail n) ≤ 1 ∧ ψ (tail n) '' ClosedBall ⊆ U) ∧
  (∀ n (B : Set E4), MeasurableSet B →
      (∫ x in B, (stage n).e x) = ∫ x in ψ (tail n) '' B, e (ι (tail n)) x) ∧
  NeZero order ∧ (fixed → order = ν) ∧ (¬ fixed → order = 1) ∧
  (∀ n k x, ψ (tail n) (integerDeck order k x) =
    x₀ + integerDeck order k (ψ (tail n) x - x₀)) ∧
  (∀ n, observed (ι (tail n)) (Metric.closedBall (base (tail n)) (l (tail n))) < ENNReal.ofReal α) ∧
  (∀ n x, x ∈ ClosedBall → (stage n).q x = g₀ (ψ (tail n) x) ∧
      (stage n).q x = (stage n).gm x ∧ (1/2 : ℝ) ≤ (stage n).d x ∧ (stage n).d x ≤ 2) ∧
  (∀ n i, (fun x => (Ain n i).val.1 x) =ᵐ[μ] fun x =>
    l (tail n) • A (ι (tail n)) i (ψ (tail n) x)) ∧
  (∀ n j i, (fun x => (Ain n i).val.2 j x) =ᵐ[μ] fun x =>
    (l (tail n))^2 • J (ι (tail n)) j i (ψ (tail n) x)) ∧
  (∀ n i j, (stage n).rawCurvature i j =ᵐ[μ] fun x =>
    (l (tail n))^2 • F₀ (ι (tail n)) (ψ (tail n) x) i j) ∧
  (∀ n (k : ℤ), (fun x => (stage n).aGauge (integerDeck order k x)) =ᵐ[μ]
    fun x => integerLift order ell k * (stage n).aGauge x * (integerLift order ell k)⁻¹) ∧
  (∀ n, ∀ᵐ x ∂μ, ∀ i, (v n).2.1 i x =
    ((stage n).aGauge x : Matrix2) * matrixRead ((Ain n i).val.1 x) -
      matrixRead (((stage n).a i).val.1 x) * ((stage n).aGauge x : Matrix2)) ∧
  (∀ n, traceNormal tr (stage n).normal (stage n).a =ᵐ[σ] (0 : Sphere → V) ∧
    SamePhysicalLocalW16 b (stage n).a (stage n).a₄ (stage n).d E 8 Q C₃ C₆ Csec
      ((l (tail n))^2 * M) ∧
    ‖(fun i => ((stage n).a i).val)‖ + ‖(stage n).a₄‖ ≤
      CH₁ * Real.sqrt (ENNReal.ofReal (∫ x in Ball, (stage n).e x)).toReal) ∧
  (∀ n x p, (stage n).ξ x p = (l (tail n))^2 • ξ₀ (ι (tail n)) (ψ (tail n) x) p) ∧
  (∀ n p, eLpNorm (fun x => (stage n).ξ x p) ⊤ (physicalVolume Ball (stage n).d) ≤
      ENNReal.ofReal ((l (tail n))^2 * M)) ∧
  (∀ n, Integrable (stage n).e (volume : Measure E4) ∧
    (∫ x in Ball, (stage n).e x) < ε^2) ∧
  ∀ n, (∫ x in Metric.closedBall (0 : E4) (1/8), stageEnergy (stage n) x) =
    (∫ x in Metric.closedBall (0 : E4) (1/8), (stage n).e x)

def originalPoint (Y : ℕ → E4) (s : ℕ → ℝ) (z : ℕ → E4) (r : ℕ → ℝ)
    (n i : ℕ) (x : E4) : E4 :=
  (Y n + s n • z i) + (s n * r i) • x

def originalTransfer (z : ℕ → E4) (r : ℕ → ℝ) (i j : ℕ) (x : E4) : E4 :=
  (r j)⁻¹ • (z i - z j) + (r i / r j) • x

def originalOverlap (z : ℕ → E4) (r : ℕ → ℝ) (ij : ℕ × ℕ) : Set E4 :=
  let U := Metric.ball (0 : E4) (1/8)
  U ∩ originalTransfer z r ij.1 ij.2 ⁻¹' U

def pairedGauge {X : Submodule ℝ (Jet 2)}
    (z : ℕ → E4) (r : ℕ → ℝ) (stage : ℕ → ℕ → NativeCoulombStage X)
    (ij : ℕ × ℕ) (n : ℕ) : E4 → Matrix2 :=
  overlapGaugeValue (stage ij.1 n).aGauge
    ((stage ij.2 n).aGauge ∘ originalTransfer z r ij.1 ij.2)

def pairedDerivative {X : Submodule ℝ (Jet 2)}
    (z : ℕ → E4) (r : ℕ → ℝ) (stage : ℕ → ℕ → NativeCoulombStage X)
    (ij : ℕ × ℕ) (n : ℕ) : Fin 4 → E4 → Matrix2 :=
  let v := fun i => actualStageNativeValue (stage i) n
  let b := fun k x => (r ij.1 / r ij.2) • v ij.2 k (originalTransfer z r ij.1 ij.2 x)
  overlapRelativeRow (pairedGauge z r stage ij n) (v ij.1) b

def OriginalPairJet {X : Submodule ℝ (Jet 2)}
    (z : ℕ → E4) (r : ℕ → ℝ) (stage : ℕ → ℕ → NativeCoulombStage X)
    (ij : ℕ × ℕ) (n : ℕ) (C : ℝ) : Prop :=
  let W := originalOverlap z r ij
  let T := originalTransfer z r ij.1 ij.2
  let ratio := r ij.1 / r ij.2
  let v := fun i => actualStageNativeValue (stage i) n
  let jv := fun i l k (x : E4) => (((stage i n).a k).val.2 l : E4 → V) x
  let B := fun k x => ratio • v ij.2 k (T x)
  let JB := fun l k x => ratio^2 • jv ij.2 l k (T x)
  let H := pairedGauge z r stage ij n
  let D := pairedDerivative z r stage ij n
  let J := overlapRelativeSecondRow H (v ij.1) B (jv ij.1) JB
  let η := (volume : Measure E4).restrict W
  MatrixOverlapJet W H D J ∧
  (eLpNorm H 6 η).toReal ≤ C ∧
  (∀ k, (eLpNorm (D k) 6 η).toReal ≤ C) ∧
  ∀ l k, (eLpNorm (J l k) 6 η).toReal ≤ C

/-- All chart readings and all pair readings are on this same g.
    Finite prefix thresholds also dominate every associated overlap delay. -/
def OriginalJoinedClock {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V)
    {X : Submodule ℝ (Jet 2)} (Y : ℕ → E4) (s : ℕ → ℝ) (z : ℕ → E4)
    (r : ℕ → ℝ) (N : ℕ → ℕ) (stage : ℕ → ℕ → NativeCoulombStage X)
    (g start : ℕ → ℕ) (L : ℕ → NativeCoulombLimit (Metric.closedBall (0 : E4) (3/16)) m)
    (C : ℕ × ℕ → ℝ) (startH : ℕ × ℕ → ℕ)
    (H : ℕ × ℕ → E4 → Matrix2) (DH : ℕ × ℕ → Fin 4 → E4 → Matrix2) : Prop :=
  let O := Metric.ball (0 : E4) (3/16)
  let P := Metric.closedBall (0 : E4) (1/8)
  let stored := fun i n => stage i (g n - N i)
  let T := originalTransfer z r
  let W := originalOverlap z r
  let F := fun i => nativeLimitValue b (L i)
  StrictMono g ∧
  (∀ i n, N i ≤ g (start i + n)) ∧
  (∀ i, NativeCoulombLimitOf O P b (fun n => stored i (start i + n)) (L i)) ∧
  (∀ n i j x, originalPoint Y s z r n j (T i j x) = originalPoint Y s z r n i x) ∧
  (∀ i j, IsOpen (W (i,j)) ∧ T i j '' W (i,j) = W (j,i)) ∧
  (∀ i j k x, T j k (T i j x) = T i k x) ∧
  (∀ ij, 0 ≤ C ij ∧ ∀ n,
    OriginalPairJet z r stored ij (max (start ij.1) (start ij.2) + n) (C ij)) ∧
  (∀ d : ℕ, ∃ q : ℕ,
    (∀ i ≤ d, start i ≤ q ∧ ∀ n, (g (q+n) - N i) + N i = g (q+n)) ∧
    ∀ i ≤ d, ∀ j ≤ d, startH (i,j) ≤ q ∧
      ∀ n, OriginalPairJet z r stored (i,j) (q+n) (C (i,j))) ∧
  (∃ (Kex : (ℕ × ℕ) → ℕ → Set E4) (Lh : ∀ ij n, OverlapWindowLimit (Kex ij n)),
    (∀ ij, IsActualOverlapCompactExhaustion (W ij) (Kex ij)) ∧
    ExhaustedOverlapRowsOf W Kex
      (fun ij n => pairedGauge z r stored ij (startH ij + n))
      (fun ij n => pairedDerivative z r stored ij (startH ij + n)) Lh H DH) ∧
  (∀ ij x, x ∈ W ij → H ij x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
  (∀ i x, x ∈ W (i,i) → H (i,i) x = 1) ∧
  (∀ i j k x, x ∈ W (i,j) → T i j x ∈ W (j,k) → x ∈ W (i,k) →
    H (i,j) x * H (j,k) (T i j x) = H (i,k) x) ∧
  (∀ i k, ContDiffOn ℝ ∞ (F i k) O) ∧
  ∀ i j, ContDiffOn ℝ ∞ (H (i,j)) (W (i,j)) ∧
    (∀ k, ContDiffOn ℝ ∞ (DH (i,j) k) (W (i,j))) ∧
    ∀ k x, x ∈ W (i,j) →
      derivativeRow (H (i,j)) k x = DH (i,j) k x ∧
      derivativeRow (H (i,j)) k x = overlapRelativeRow (H (i,j)) (F i)
        (fun l y => (r i / r j) • F j l (T i j y)) k x

/-- The actual transfer is a translation plus the ratio, not the
    equal-radius formula. -/
theorem original_affine_transfer (z : ℕ → E4) (r : ℕ → ℝ) :
    actualAtlasCoordinateTransition z r = originalTransfer z r := by
  funext i j x
  change (r j)⁻¹ • ((z i + r i • x) - z j) =
    (r j)⁻¹ • (z i - z j) + (r i / r j) • x
  rw [show z i + r i • x - z j = z i - z j + r i • x by abel]
  rw [smul_add, smul_smul, div_eq_mul_inv, mul_comm (r i)]

theorem original_transfer_composes (z : ℕ → E4) (r : ℕ → ℝ)
    (hr : ∀ i, 0 < r i) :
    (∀ i x, originalTransfer z r i i x = x) ∧
    ∀ i j k x, originalTransfer z r j k (originalTransfer z r i j x) =
      originalTransfer z r i k x := by
  rw [← original_affine_transfer]
  constructor
  · intro i x
    change (r i)⁻¹ • ((z i + r i • x) - z i) = x
    rw [show z i + r i • x - z i = r i • x by abel, inv_smul_smul₀ (hr i).ne']
  · intro i j k x
    change (r k)⁻¹ • ((z j + r j • ((r j)⁻¹ • ((z i + r i • x) - z j))) - z k) =
      (r k)⁻¹ • ((z i + r i • x) - z k)
    rw [smul_inv_smul₀ (hr j).ne', show z j + (z i + r i • x - z j) = z i + r i • x by abel]

/-- Supremum over all chart and pair delays for the finite prefix, taken
    only after obtaining the one infinite diagonal. -/
theorem original_finite_delay (start : ℕ → ℕ) (startH : ℕ × ℕ → ℕ) (d : ℕ) :
    ∃ q : ℕ, (∀ i ≤ d, start i ≤ q) ∧ ∀ i ≤ d, ∀ j ≤ d, startH (i,j) ≤ q := by
  let I := Finset.range (d+1)
  refine ⟨max (I.sup start) ((I ×ˢ I).sup startH), ?_, ?_⟩
  · intro i hi
    have hi' : i ∈ I := Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
    exact le_trans (Finset.le_sup (f := start) hi') (le_max_left _ _)
  · intro i hi j hj
    have hij : (i,j) ∈ I ×ˢ I := Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hi),
       Finset.mem_range.mpr (Nat.lt_succ_of_le hj)⟩
    exact le_trans (Finset.le_sup (f := startH) hij) (le_max_right _ _)

/-- Anchor one actual chart at index zero, then refine the same complete
    countable family. No mass lower bound or positive anchor is assumed. -/
theorem original_countable_chart_clock
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V)
    {X : Submodule ℝ (Jet 2)} (tr : BoundaryTrace 2 X)
    (E Q C₃ C₆ Csec δ M : ℝ) (N : ℕ → ℕ) (stage : ℕ → ℕ → NativeCoulombStage X)
    (hTrace : actualTraceGraph X tr) (hE : 0 ≤ E) (hQ : 0 ≤ Q) (hC₃ : 0 ≤ C₃)
    (hC₆ : 0 ≤ C₆) (hCsec : 0 ≤ Csec) (hδ : 0 ≤ δ) (hM : 0 ≤ M)
    (hBounds : ∀ i, NativeCoulombStageBounds b (Metric.closedBall (0 : E4) (3/16))
      E 8 Q C₃ C₆ Csec δ M (stage i)) :
    ∃ (g start : ℕ → ℕ)
      (L : ℕ → NativeCoulombLimit (Metric.closedBall (0 : E4) (3/16)) m),
      StrictMono g ∧ (∀ i n, N i ≤ g (start i + n)) ∧
      ∀ i, NativeCoulombLimitOf (Metric.ball (0 : E4) (3/16))
        (Metric.closedBall (0 : E4) (1/8)) b
        (fun n => stage i (g (start i+n) - N i)) (L i) := by
  let K := Metric.closedBall (0 : E4) (3/16)
  let O := Metric.ball (0 : E4) (3/16)
  let P := Metric.closedBall (0 : E4) (1/8)
  have hWindows : IsCompact K ∧ IsOpen O ∧ O ⊆ K ∧ K ⊆ innerBall ∧
      IsCompact P ∧ P ⊆ O :=
    ⟨isCompact_closedBall _ _, Metric.isOpen_ball, Metric.ball_subset_closedBall,
      Metric.closedBall_subset_ball (by norm_num), isCompact_closedBall _ _,
      Metric.closedBall_subset_ball (by norm_num)⟩
  obtain ⟨χ, hχ, hχCompact, hχO, hχCore⟩ := core_cutoff
  obtain ⟨t₀, L₀, ht₀, hL₀⟩ := the_same_actual_finite_coulomb_atlas_has_its_common_native_limit
    Unit K O P hWindows.1 hWindows.2.1 hWindows.2.2.1 hWindows.2.2.2.1
    hWindows.2.2.2.2.1 hWindows.2.2.2.2.2 m b X tr E 8 Q C₃ C₆ Csec δ M
    hTrace hE (by norm_num) hQ hC₃ hC₆ hCsec hδ hM (fun _ => stage 0)
    (fun _ => hBounds 0) χ hχ hχCompact hχO hχCore id strictMono_id
  let t := fun n => t₀ n + N 0
  have ht : StrictMono t := fun _ _ hp => Nat.add_lt_add_right (ht₀ hp) _
  have hInitial : N 0 ≤ t 0 := Nat.le_add_left _ _
  have hAnchor : NativeCoulombLimitOf O P b (fun n => stage 0 (t n - N 0)) (L₀ ()) := by
    have hEq : (fun n => stage 0 (t n - N 0)) = stage 0 ∘ id ∘ t₀ := by
      funext n
      change stage 0 (t₀ n + N 0 - N 0) = stage 0 (t₀ n)
      rw [Nat.add_sub_cancel]
    rw [hEq]
    exact hL₀ ()
  obtain ⟨u, start, L, hu, _, _, hDelay, hLimits⟩ :=
    the_actual_delayed_coulomb_charts_keep_their_same_common_stages.{0}
      ℕ (fun _ => K) (fun _ => O) (fun _ => P) (fun _ => hWindows)
      m b X tr (fun _ => E) (fun _ => 8) (fun _ => Q) (fun _ => C₃)
      (fun _ => C₆) (fun _ => Csec) (fun _ => δ) (fun _ => M) N stage (fun _ => χ)
      hTrace (fun _ => ⟨hE, by norm_num, hQ, hC₃, hC₆, hCsec, hδ, hM⟩)
      hBounds (fun _ => ⟨hχ, hχCompact, hχO, hχCore⟩)
      t 0 (L₀ ()) ht hInitial hAnchor
  exact ⟨t ∘ u, start, L, ht.comp hu, hDelay, hLimits⟩

/-- Pair compactness is run after the countable chart diagonal and on the
    very same stored gauges.  The last refinement is global over ordered pairs. -/
theorem original_delayed_pair_diagonal
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V)
    {X : Submodule ℝ (Jet 2)} (tr : BoundaryTrace 2 X)
    (E Q C₃ C₆ Csec δ M : ℝ)
    (Y : ℕ → E4) (s : ℕ → ℝ) (ι : ℕ → ℕ) (A : ℕ → Fin 4 → E4 → V)
    (z : ℕ → E4) (r : ℕ → ℝ) (N : ℕ → ℕ) (stage : ℕ → ℕ → NativeCoulombStage X)
    (v : ℕ → ℕ → GaugeSecondJet)
    (hTrace : actualTraceGraph X tr) (hE : 0 ≤ E) (hQ : 0 ≤ Q) (hC₃ : 0 ≤ C₃)
    (hC₆ : 0 ≤ C₆) (hCsec : 0 ≤ Csec) (hδ : 0 ≤ δ) (hM : 0 ≤ M)
    (hs : ∀ n, 0 < s n) (hr : ∀ i, 0 < r i)
    (hBounds : ∀ i, NativeCoulombStageBounds b (Metric.closedBall (0 : E4) (3/16))
      E 8 Q C₃ C₆ Csec δ M (stage i))
    (hGauge : ∀ i n, weakMatrixSecond (v i n) ∧
      ((fun x : E4 => (v i n).1 x) =ᵐ[μ] fun x => ((stage i n).aGauge x : Matrix2)))
    (hSource : ∀ i n, ∀ᵐ x ∂μ, ∀ k, (v i n).2.1 k x =
      ((stage i n).aGauge x : Matrix2) *
        matrixRead ((s (n+N i) * r i) • A (ι (n+N i)) k (originalPoint Y s z r (n+N i) i x)) -
        matrixRead (((stage i n).a k).val.1 x) * ((stage i n).aGauge x : Matrix2)) :
    ∃ (g start : ℕ → ℕ)
      (L : ℕ → NativeCoulombLimit (Metric.closedBall (0 : E4) (3/16)) m)
      (C : ℕ × ℕ → ℝ) (startH : ℕ × ℕ → ℕ)
      (H : ℕ × ℕ → E4 → Matrix2) (DH : ℕ × ℕ → Fin 4 → E4 → Matrix2),
      OriginalJoinedClock b Y s z r N stage g start L C startH H DH := by
  classical
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  let K := Metric.closedBall (0 : E4) (3/16)
  let O := Metric.ball (0 : E4) (3/16)
  let P := Metric.closedBall (0 : E4) (1/8)
  let U := Metric.ball (0 : E4) (1/8)
  let T := originalTransfer z r
  let W := originalOverlap z r
  obtain ⟨g, start, L, hg, hDelay, hLimit⟩ :=
    original_countable_chart_clock b tr E Q C₃ C₆ Csec δ M N stage
      hTrace hE hQ hC₃ hC₆ hCsec hδ hM hBounds
  let stored := fun i n => stage i (g n - N i)
  have hW16 (i n : ℕ) : ‖(stage i n).a₄‖ ≤ δ ∧
      SamePhysicalLocalW16 b (stage i n).a (stage i n).a₄ (stage i n).d E 8 Q C₃ C₆ Csec M :=
    let h := (hBounds i).2.2.2.2 n
    ⟨h.2.1,h.2.2.1⟩
  have hCharts := the_actual_delayed_native_chart_stages_supply_their_same_pair_jets.{0}
    ℕ z r Y s ι A m b X hr hs stage v N start g L E 8 Q C₃ C₆ Csec δ M
    hδ hQ hC₃ hC₆ hW16 hGauge hSource hg hDelay hLimit
  rw [original_affine_transfer] at hCharts
  have hPair (ij : ℕ × ℕ) :
      IsOpen (W ij) ∧ T ij.1 ij.2 '' W ij = W (ij.2,ij.1) ∧
      (∀ n x, originalPoint Y s z r n ij.2 (T ij.1 ij.2 x) =
        originalPoint Y s z r n ij.1 x) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
        OriginalPairJet z r stored ij (max (start ij.1) (start ij.2) + n) C :=
    hCharts ij.1 ij.2
  choose C hC using fun ij => (hPair ij).2.2.2
  choose Kex hKex using fun ij =>
    the_actual_open_overlap_has_its_own_compact_exhaustion (W ij) (hPair ij).1
  have hJet (ij : ℕ × ℕ) (n : ℕ) (hn : max (start ij.1) (start ij.2) ≤ n) :
      OriginalPairJet z r stored ij n (C ij) := by
    have hx := (hC ij).2 (n - max (start ij.1) (start ij.2))
    rwa [Nat.add_sub_of_le hn] at hx
  have hJets (ij : ℕ × ℕ) : ∀ᶠ n in atTop, OriginalPairJet z r stored ij n (C ij) :=
    (eventually_ge_atTop (max (start ij.1) (start ij.2))).mono (hJet ij)
  obtain ⟨hId, hComp⟩ := original_transfer_composes z r hr
  let u := fun i n => (stored i n).aGauge
  have hSU (ij : ℕ × ℕ) (n : ℕ) (x : E4) :
      pairedGauge z r stored ij n x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    (u ij.1 n x * (u ij.2 n (T ij.1 ij.2 x))⁻¹ : SU2).property
  have hSelf (i n : ℕ) (x : E4) : pairedGauge z r stored (i,i) n x = 1 := by
    change (↑(u i n x * (u i n (originalTransfer z r i i x))⁻¹ : SU2) : Matrix2) = 1
    rw [hId i x]
    exact congrArg (fun k : SU2 => (k : Matrix2)) (mul_inv_cancel (u i n x))
  have hTriple (i j k n : ℕ) (x : E4) :
      pairedGauge z r stored (i,j) n x * pairedGauge z r stored (j,k) n (T i j x) =
        pairedGauge z r stored (i,k) n x := by
    change (↑((u i n x * (u j n (T i j x))⁻¹) *
        (u j n (T i j x) * (u k n (T j k (T i j x)))⁻¹) : SU2) : Matrix2) =
      (↑(u i n x * (u k n (T i k x))⁻¹ : SU2) : Matrix2)
    have h : T j k (T i j x) = T i k x := hComp i j k x
    rw [h]
    congr 1
    simp only [mul_assoc, inv_mul_cancel_left]
  have hDomain : IsCompact K ∧ IsOpen O ∧ O ⊆ K ∧ O ⊆ Ball ∧ IsOpen U ∧ U ⊆ O :=
    ⟨isCompact_closedBall _ _, Metric.isOpen_ball, Metric.ball_subset_closedBall,
      Metric.ball_subset_ball (by norm_num), Metric.isOpen_ball, Metric.ball_subset_ball (by norm_num)⟩
  obtain ⟨r₂, startH, Lh, H, DH, hr₂, hNative, hOverlap, hUnitary, hDiag, hCocycle,
    hSmoothA, hSmoothH⟩ :=
    the_actual_delayed_native_atlas_keeps_its_same_limits_with_one_smooth_cocycle.{0}
      ℕ (fun _ => K) (fun _ => O) (fun _ => P) (fun _ => U)
      (fun i j => (r j)⁻¹ • (z i - z j)) (fun i j => r i / r j) Kex
      (fun _ => hDomain) (fun i j => div_pos (hr i) (hr j))
      (fun ij => ⟨(hPair ij).1, hKex ij⟩) m b X stored L start C hLimit
      (fun ij => (hC ij).1) hJets (fun ij n x _ => hSU ij n x)
      (fun i n x _ => hSelf i n x) (fun i j k n x _ _ _ => hTriple i j k n x)
  let Lr (i : ℕ) : NativeCoulombLimit K m :=
    ⟨(L i).reps ∘ (fun n => r₂ (start i+n) - start i), (L i).value, (L i).jet⟩
  have hAt (i p : ℕ) (hp : start i ≤ p) : N i ≤ g (r₂ p) := by
    have h := hDelay i (p - start i)
    rw [Nat.add_sub_of_le hp] at h
    exact h.trans (hg.monotone (hr₂.id_le p))
  refine ⟨g ∘ r₂, start, Lr, C, startH, H, DH, hg.comp hr₂,
    (fun i n => hAt i (start i+n) (Nat.le_add_right _ _)), hNative,
    (fun n i j x => (hPair (i,j)).2.2.1 n x),
    (fun i j => ⟨(hPair (i,j)).1, (hPair (i,j)).2.1⟩), hComp,
    ?_, ?_, ⟨Kex,Lh,hKex,hOverlap⟩, hUnitary, hDiag, hCocycle, hSmoothA, hSmoothH⟩
  · intro ij
    refine ⟨(hC ij).1, fun n => ?_⟩
    let p := max (start ij.1) (start ij.2) + n
    exact hJet ij (r₂ p) ((Nat.le_add_right _ n).trans (hr₂.id_le p))
  · intro d
    obtain ⟨q,hq,hqH⟩ := original_finite_delay start startH d
    refine ⟨q, ?_, ?_⟩
    · intro i hi
      exact ⟨hq i hi, fun n => Nat.sub_add_cancel (hAt i (q+n)
        ((hq i hi).trans (Nat.le_add_right _ _)))⟩
    · intro i hi j hj
      have hp : max (start i) (start j) ≤ q := max_le (hq i hi) (hq j hj)
      exact ⟨hqH i hi j hj, fun n => hJet (i,j) (r₂ (q+n))
        (hp.trans ((Nat.le_add_right q n).trans (hr₂.id_le _)))⟩

def ExactOriginalD190CountableClock : Prop :=
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (m : ℕ) (basisColor : OrthonormalBasis (Fin m) ℝ V),
    ∃ (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X)
      (ε δ E Q C₃ C₆ C_sec CH₁ : ℝ),
      actualTraceGraph X tr ∧ IsClosed (X : Set (Jet 2)) ∧ CompleteSpace X ∧
      0 < ε ∧ 0 < δ ∧ 0 < E ∧ 0 ≤ Q ∧ 0 < C₃ ∧ 0 < C₆ ∧ 0 < C_sec ∧ 0 < CH₁ ∧
    ∀ (ν ell : ℕ) [NeZero ν] (K₀ O U : Set E4) (x₀ : E4) (g₀ : MetricField)
      (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
      (e : ℕ → E4 → ℝ) (M α : ℝ) (ι : ℕ → ℕ)
      (Y : ℕ → E4) (s : ℕ → ℝ) (z : ℕ → E4) (radius : ℕ → ℝ),
      let D := fun k (x : E4) => x₀ + integerDeck ν k (x - x₀)
      let d₀ := fun x : E4 => Real.sqrt ((g₀ x).det)
      let F₀ := fun n x => curvatureRow (fun i => A n i x) (fun i j => J n i j x)
      let ξ₀ := fun n x => positiveProjectedPair (g₀ x) (nativePairRead (F₀ n x))
      let observed := fun n => (volume : Measure E4).withDensity (fun x => ENNReal.ofReal (e n x))
      let base := fun n (x : E4) => Y n + s n • x
      let l := fun n c => s n * radius c
      IsCompact K₀ → IsOpen O → IsOpen U → U ⊆ O → O ⊆ K₀ →
      x₀ ∈ U → g₀ x₀ = 1 → Measurable g₀ →
      (∀ i j, ContDiffOn ℝ ∞ (fun x => g₀ x i j) U) →
      (∀ x ∈ U, (g₀ x).PosDef) →
      (∀ k x, x ∈ U → D k x ∈ U → ∀ i j : Fin 4,
        g₀ (D k x) i j = ∑ p : Fin 4, ∑ q : Fin 4,
          integerRotationEntry ν k i p * g₀ x p q * integerRotationEntry ν k j q) →
      (∀ n, OriginalNativeAffineWeakRows K₀ O (A n) (J n)) →
      (∀ n (k : ℤ) i, A n i =ᵐ[((volume : Measure E4).restrict U)] fun x =>
        ∑ j : Fin 4, integerRotationEntry ν k j i •
          actualAd (integerLift ν ell k)⁻¹ (A n j (D k x))) →
      (∀ n, Integrable (e n) (volume : Measure E4) ∧
        e n =ᵐ[((volume : Measure E4).restrict U)] fun x =>
          protectedCurvatureDensity (d₀ x) g₀ x (F₀ n x)) →
      (∀ n x, 0 ≤ e n x) →
      0 ≤ M → (∀ n p, MemLp (fun x => ξ₀ n x p) ⊤ (physicalVolume U d₀) ∧
        eLpNorm (fun x => ξ₀ n x p) ⊤ (physicalVolume U d₀) ≤ ENNReal.ofReal M) →
      0 < α → α < ε^2 →
      Tendsto Y atTop (𝓝 x₀) → Tendsto s atTop (𝓝 0) →
      (∀ n, 0 < s n) →
      (∀ i, 0 < radius i ∧ radius i ≤ 1 / 8) →
      (∀ i, ∀ᶠ n in atTop,
        observed (ι n) (Metric.closedBall (base n (z i)) (l n i)) < ENNReal.ofReal α) →
      ∃ (N order : ℕ → ℕ) (stage : ℕ → ℕ → NativeCoulombStage X)
        (v : ℕ → ℕ → GaugeSecondJet) (Ain : ℕ → ℕ → Fin 4 → X)
        (g start : ℕ → ℕ)
        (L : ℕ → NativeCoulombLimit (Metric.closedBall (0 : E4) (3/16)) m)
        (C : ℕ × ℕ → ℝ) (startH : ℕ × ℕ → ℕ)
        (H : ℕ × ℕ → E4 → Matrix2) (DH : ℕ × ℕ → Fin 4 → E4 → Matrix2),
        (∀ i, OriginalSlot basisColor tr ε δ E Q C₃ C₆ C_sec CH₁ M α ν ell x₀ U g₀
          A J e ι Y s (z i) (radius i) (N i) (order i) (stage i) (v i) (Ain i)) ∧
        (StrictMono ι → StrictMono (ι ∘ g)) ∧
        OriginalJoinedClock basisColor Y s z radius N stage g start L C startH H DH

/-- The fixed D190 data give a single delayed atlas on arbitrary countably
    many chosen good balls. No simultaneous input tail is assumed. -/
theorem the_same_original_punctured_D190_stages_have_one_variable_radius_clock :
    ExactOriginalD190CountableClock := by
  classical
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  intro m b
  obtain ⟨X,tr,ε,δ,E,Q,C₃,C₆,Csec,CH₁,hTrace,hClosed,hComplete,
    hε,hδ,hE,hQ,hC₃,hC₆,hCsec,hCH,hSync⟩ :=
    the_same_separator_good_cover_keeps_the_scaled_stage_budgets m b
  refine ⟨X,tr,ε,δ,E,Q,C₃,C₆,Csec,CH₁,hTrace,hClosed,hComplete,
    hε,hδ,hE,hQ,hC₃,hC₆,hCsec,hCH,?_⟩
  intro ν ell hν K₀ O U x₀ g₀ A J e M α ι Y s z r D d₀ F₀ ξ₀ observed base l
    hK₀ hO hU hUO hOK hx₀ hgAt hgMeas hgSmooth hgPos hgDeck
    hWeak hDeck he heNonneg hM hSource hα hαε hY hs hsPos hr hSmall
  have hOne (i : ℕ) :
      ∃ (N order : ℕ) (stage : ℕ → NativeCoulombStage X)
        (v : ℕ → GaugeSecondJet) (Ain : ℕ → Fin 4 → X),
        OriginalSlot b tr ε δ E Q C₃ C₆ Csec CH₁ M α ν ell x₀ U g₀
          A J e ι Y s (z i) (r i) N order stage v Ain := by
    let B : Finset E4 := {z i}
    let K : Set E4 := {z i}
    have hmem : z i ∈ B := Finset.mem_singleton_self _
    have hEq (c : E4) (hc : c ∈ B) : c = z i := Finset.mem_singleton.mp hc
    have hSub : (B : Set E4) ⊆ K := fun c hc => hEq c hc
    have hCover : K ⊆ ⋃ c ∈ B, Metric.ball c (r i / 8) := by
      intro x hx
      obtain rfl : x = z i := hx
      exact Set.mem_iUnion.2 ⟨z i, Set.mem_iUnion.2
        ⟨hmem, Metric.mem_ball_self (div_pos (hr i).1 (by norm_num))⟩⟩
    have hEach : ∀ᶠ n in atTop, ∀ c ∈ B, observed (ι n)
        (Metric.closedBall (base n c) (s n * r i)) < ENNReal.ofReal α := by
      filter_upwards [hSmall i] with n hn
      intro c hc
      rw [hEq c hc]
      exact hn
    obtain ⟨N,hTail,_,_,hCap,hChart⟩ :=
      @hSync ν ell hν K₀ O U K x₀ g₀ A J e M α ι Y s (fun _ => r i) B
        hK₀ hO hU hUO hOK hx₀ hgAt hgMeas hgSmooth hgPos hgDeck
        hWeak hDeck he heNonneg hM hSource hα hαε hY hs hsPos
        isCompact_singleton hSub hCover (fun _ _ => hr i) hEach
    obtain ⟨order,hOrder,q,G,gm,d,normal,Γ,F,aGauge,v,Ain,a,a₄,hFixed,hMoving,
      hEquiv,hScale,hSmooth,hMetric,hRows,hGM,hInvMeas,hΓMeas,hΓActual,
      hGram,hInv,hΓ,hAin,hJin,hF,hGauge,hDeckGauge,hGaugeDerivative,hCoulomb,
      hRead₄,hCovariance,hForcing,hForcingRead,hEnergy,hDensity,hPlateau,hChange⟩ :=
      hChart (z i) hmem
    let tail := fun n : ℕ => n + N
    let ψ := fun n => originalPoint Y s z r n i
    let stage : ℕ → NativeCoulombStage X := fun n =>
      { a := a n
        a₄ := a₄ n
        aGauge := aGauge n
        rawCurvature := fun j k x => F n j k x
        ξ := fun x p => (l (tail n) i)^2 • ξ₀ (ι (tail n)) (ψ (tail n) x) p
        q := q n
        G := G n
        gm := gm n
        d := d n
        normal := normal n
        scale := l (tail n) i
        Γ := Γ n
        e := fun x => (l (tail n) i)^4 * e (ι (tail n)) (ψ (tail n) x) }
    let K₃ := Metric.closedBall (0 : E4) (3/16)
    have hKUnit : K₃ ⊆ ClosedBall := Metric.closedBall_subset_closedBall (by norm_num)
    have hBounds : NativeCoulombStageBounds b K₃ E 8 Q C₃ C₆ Csec δ M stage := by
      refine ⟨?_, hGram, hInv, ?_, ?_⟩
      · have hL := (hs.comp hTail.tendsto_atTop).mul_const (r i)
        rw [zero_mul] at hL
        exact hL
      · intro η hη
        filter_upwards [hΓ η hη] with n hn
        intro x hx j k p
        exact hn x hx k j p
      · intro n
        have hGMRows : ∀ x ∈ K₃, gm n x = q n x ∧ 0 ≤ d n x ∧ d n x ≤ 2 := by
          intro x hx
          obtain ⟨_,_,hk,hl,hu⟩ := hMetric n x (hKUnit hx)
          exact ⟨hk.symm, (by norm_num : (0 : ℝ) ≤ 1/2).trans hl,hu⟩
        exact ⟨hRead₄ n,(hCoulomb n).1,(hCoulomb n).2.2.2.1,
          hGM n,hInvMeas n,hΓMeas n,hGMRows,
          (fun x hx j k p => hΓActual n x j k p hx),hSmooth n,
          (fun x hx => (hMetric n x hx).1),hRows n,(hGauge n).2.1,
          (hCoulomb n).2.2.1,(fun p => (hForcing n p).1),
          hForcingRead n,hCovariance n,hEnergy n⟩
    refine ⟨N,order,stage,v,Ain,hBounds,
      (fun n => ⟨(hGauge n).1,(hGauge n).2.2⟩), ?_,
      (fun n => ⟨rfl,rfl,hScale n⟩),hChange,hOrder,hFixed,hMoving,hEquiv,
      (fun n => hCap n (z i) hmem),(fun n x hx => (hMetric n x hx).2),hAin,hJin,hF,
      hDeckGauge,hGaugeDerivative,(fun n => ⟨(hCoulomb n).2.1,(hCoulomb n).2.2.2.2⟩),
      (fun _ _ _ => rfl),(fun n p => (hForcing n p).2),hDensity,hPlateau⟩
    intro n
    filter_upwards [hGaugeDerivative n, ae_all_iff.2 (hAin n)] with x hx hAx
    intro k
    have hAt := hx k
    rw [hAx k] at hAt
    exact hAt
  choose N order stage v Ain hSlot using hOne
  obtain ⟨g,start,L,C,startH,H,DH,hJoin⟩ :=
    original_delayed_pair_diagonal b tr E Q C₃ C₆ Csec δ M Y s ι A z r N stage v
      hTrace hE.le hQ hC₃.le hC₆.le hCsec.le hδ.le hM hsPos (fun i => (hr i).1)
      (fun i => (hSlot i).1) (fun i => (hSlot i).2.1) (fun i => (hSlot i).2.2.1)
  exact ⟨N,order,stage,v,Ain,g,start,L,C,startH,H,DH,hSlot,
    (fun hι => hι.comp hJoin.1),hJoin⟩

open Lean in
run_cmd do
  let env ← getEnv
  let decl := ``original_countable_chart_clock
  let some (.thmInfo info) := env.find? decl | throwError "B2944 theorem absent {decl}"
  let edges : List (Name × Nat) := [(``KnotHolonomy.ProofExecution20261113.OriginalFiniteCoulombAtlasHasItsCommonNativeLimit.the_same_actual_finite_coulomb_atlas_has_its_common_native_limit, 41),
    (``KnotHolonomy.ProofExecution20261113.OriginalDelayedCoulombChartsKeepTheirActualCommonStages.the_actual_delayed_coulomb_charts_keep_their_same_common_stages, 31)]
  for (head, minimum) in edges do
    let some app := info.value.find? (fun e => e.getAppFn.isConstOf head && e.getAppNumArgs' ≥ minimum) |
      throwError "B2944 missing original applied proof head {decl} {head} {minimum}"
    logInfo m!"B2944_ACTUAL_EDGE {decl} {head} argv={app.getAppNumArgs'}"
  let axs ← Lean.collectAxioms decl
  unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
    throwError "B2944 unexpected axioms {decl} {axs}"
  logInfo m!"B2944_STD3 {decl} {axs}"

open Lean in
run_cmd do
  let env ← getEnv
  let decl := ``original_delayed_pair_diagonal
  let some (.thmInfo info) := env.find? decl | throwError "B2944 theorem absent {decl}"
  let edges : List (Name × Nat) := [(``original_countable_chart_clock, 22),
    (``KnotHolonomy.ProofExecution20261113.OriginalDelayedNativeChartStagesSupplyTheirActualSamePairJets.the_actual_delayed_native_chart_stages_supply_their_same_pair_jets, 36),
    (``original_affine_transfer, 2),
    (``original_transfer_composes, 3),
    (``KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapExhaustionHasItsActualGlobalLimits.the_actual_open_overlap_has_its_own_compact_exhaustion, 2),
    (``KnotHolonomy.ProofExecution20261113.OriginalDelayedNativeAtlasKeepsAllItsActualLimitsWithOneSmoothCocycle.the_actual_delayed_native_atlas_keeps_its_same_limits_with_one_smooth_cocycle, 25),
    (``original_finite_delay, 3)]
  for (head, minimum) in edges do
    let some app := info.value.find? (fun e => e.getAppFn.isConstOf head && e.getAppNumArgs' ≥ minimum) |
      throwError "B2944 missing original applied proof head {decl} {head} {minimum}"
    logInfo m!"B2944_ACTUAL_EDGE {decl} {head} argv={app.getAppNumArgs'}"
  let axs ← Lean.collectAxioms decl
  unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
    throwError "B2944 unexpected axioms {decl} {axs}"
  logInfo m!"B2944_STD3 {decl} {axs}"

open Lean in
run_cmd do
  let env ← getEnv
  let decl := ``the_same_original_punctured_D190_stages_have_one_variable_radius_clock
  let some (.thmInfo info) := env.find? decl | throwError "B2944 theorem absent {decl}"
  let edges : List (Name × Nat) := [(``KnotHolonomy.ProofExecution20261113.PrepD190ZeroCoreSynchronizedGaugesKeepTheirActualScaledBudget.Synchronized.the_same_separator_good_cover_keeps_the_scaled_stage_budgets, 2),
    (``original_delayed_pair_diagonal, 33)]
  for (head, minimum) in edges do
    let some app := info.value.find? (fun e => e.getAppFn.isConstOf head && e.getAppNumArgs' ≥ minimum) |
      throwError "B2944 missing original applied proof head {decl} {head} {minimum}"
    logInfo m!"B2944_ACTUAL_EDGE {decl} {head} argv={app.getAppNumArgs'}"
  let axs ← Lean.collectAxioms decl
  unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
    throwError "B2944 unexpected axioms {decl} {axs}"
  logInfo m!"B2944_STD3 {decl} {axs}"

#print axioms the_same_original_punctured_D190_stages_have_one_variable_radius_clock
end KnotHolonomy.ProofExecution20261113.OriginalPuncturedD190AtlasHasItsActualCommonVariableRadiusClock
