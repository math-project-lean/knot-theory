import KnotHolonomy.ProofExecution20261113.OriginalFiniteCoulombAtlasHasItsCommonNativeLimit
import KnotHolonomy.ProofExecution20261113.OriginalCountableCoulombAtlasHasItsActualCommonNativeLimit

noncomputable section
open Set Filter MeasureTheory
open scoped _root_.Topology ContDiff ENNReal BigOperators InnerProductSpace
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalDelayedCoulombChartsKeepTheirActualCommonStages

universe u
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet actualTraceGraph)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues (BoundaryTrace)
open OriginalGoodBallCoulombHasItsSameHolderFields (innerBall)
open OriginalFiniteCoulombAtlasHasItsCommonNativeLimit
  (NativeCoulombStage NativeCoulombStageBounds NativeCoulombLimit NativeCoulombLimitOf)

def ExpectedActualDelayedCoulombChartsKeepTheirSameCommonStages : Prop :=
  ∀ (I : Type u) [Countable I] (K O P : I → Set E4),
    (∀ i, IsCompact (K i) ∧ IsOpen (O i) ∧ O i ⊆ K i ∧ K i ⊆ innerBall ∧
      IsCompact (P i) ∧ P i ⊆ O i) →
    ∀ (m : ℕ) (basis : OrthonormalBasis (Fin m) ℝ V)
      (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X)
      (E Z Q C₃ C₆ Csec A₀ M : I → ℝ)
      (N : I → ℕ) (stage : I → ℕ → NativeCoulombStage X) (χ : I → E4 → ℝ),
    actualTraceGraph X tr →
    (∀ i, 0 ≤ E i ∧ 0 ≤ Z i ∧ 0 ≤ Q i ∧ 0 ≤ C₃ i ∧ 0 ≤ C₆ i ∧
      0 ≤ Csec i ∧ 0 ≤ A₀ i ∧ 0 ≤ M i) →
    (∀ i, NativeCoulombStageBounds basis (K i)
      (E i) (Z i) (Q i) (C₃ i) (C₆ i) (Csec i) (A₀ i) (M i) (stage i)) →
    (∀ i, ContDiff ℝ ∞ (χ i) ∧ HasCompactSupport (χ i) ∧ tsupport (χ i) ⊆ O i ∧
      ∀ x ∈ P i, χ i x = 1 ∧ ∀ j, fderiv ℝ (χ i) x (S4StereographicMetric.basis j) = 0) →
    ∀ (t : ℕ → ℕ) (i₀ : I) (L₀ : NativeCoulombLimit (K i₀) m),
      StrictMono t → N i₀ ≤ t 0 →
      NativeCoulombLimitOf (O i₀) (P i₀) basis (fun n => stage i₀ (t n - N i₀)) L₀ →
      ∃ (r : ℕ → ℕ) (start : I → ℕ) (L : ∀ i, NativeCoulombLimit (K i) m),
        StrictMono r ∧ start i₀ = 0 ∧
        L i₀ = ⟨L₀.reps ∘ r, L₀.value, L₀.jet⟩ ∧
        (∀ i n, N i ≤ t (r (start i + n))) ∧
        ∀ i, NativeCoulombLimitOf (O i) (P i) basis
          (fun n => stage i (t (r (start i + n)) - N i)) (L i)

set_option maxHeartbeats 1500000

open private nativeLimit_subsequence from
  KnotHolonomy.ProofExecution20261113.OriginalFiniteCoulombAtlasHasItsCommonNativeLimit

/-- Natural subtraction is cofinal, so translating the stage index preserves all stage bounds. -/
private theorem stageBounds_subtract_offset {m : ℕ} {basis : OrthonormalBasis (Fin m) ℝ V}
    {X : Submodule ℝ (Jet 2)} {K : Set E4} {E Z Q C₃ C₆ Csec A₀ M : ℝ}
    {stage : ℕ → NativeCoulombStage X}
    (hBounds : NativeCoulombStageBounds basis K E Z Q C₃ C₆ Csec A₀ M stage) (offset : ℕ) :
    NativeCoulombStageBounds basis K E Z Q C₃ C₆ Csec A₀ M (fun n => stage (n - offset)) := by
  have hShift : Tendsto (fun n : ℕ => n - offset) atTop atTop :=
    Filter.tendsto_atTop.2 fun k =>
      Filter.eventually_atTop.2 ⟨k + offset, fun n hn => by
        change k ≤ n - offset
        omega⟩
  rcases hBounds with ⟨hScale, hMetric, hInverse, hChristoffel, hStage⟩
  exact ⟨hScale.comp hShift,
    fun ε hε => hShift.eventually (hMetric ε hε),
    fun ε hε => hShift.eventually (hInverse ε hε),
    fun ε hε => hShift.eventually (hChristoffel ε hε),
    fun n => hStage (n - offset)⟩

/-- Each chart skips the portion of the same absolute subsequence before its initial stage. -/
theorem the_actual_delayed_coulomb_charts_keep_their_same_common_stages :
    ExpectedActualDelayedCoulombChartsKeepTheirSameCommonStages.{u} := by
  classical
  intro I _ K O P hWindows m basis X tr E Z Q C₃ C₆ Csec A₀ M N stage χ
    hTrace hNonnegative hBounds hCutoffs t i₀ L₀ ht hInitial hPositive
  let shiftedStage (i : I) (n : ℕ) := stage i (n - N i)
  have hShiftedBounds (i : I) :
      NativeCoulombStageBounds basis (K i) (E i) (Z i) (Q i)
        (C₃ i) (C₆ i) (Csec i) (A₀ i) (M i) (shiftedStage i) :=
    stageBounds_subtract_offset (hBounds i) (N i)
  obtain ⟨r, baseLimit, hr, hBasePositive, hBaseLimits⟩ :=
    OriginalCountableCoulombAtlasHasItsActualCommonNativeLimit.the_actual_countable_coulomb_atlas_has_its_same_common_native_limit.{u}
      I K O P hWindows m basis X tr E Z Q C₃ C₆ Csec A₀ M shiftedStage χ
      hTrace hNonnegative hShiftedBounds hCutoffs t i₀ L₀ ht hPositive
  let start (i : I) := if i = i₀ then 0 else N i
  have hStartPositive : start i₀ = 0 := by simp [start]
  let tail (i : I) (n : ℕ) := start i + n
  let limit (i : I) : NativeCoulombLimit (K i) m :=
    ⟨(baseLimit i).reps ∘ tail i, (baseLimit i).value, (baseLimit i).jet⟩
  refine ⟨r, start, limit, hr, hStartPositive, ?_, ?_, ?_⟩
  · change (⟨(baseLimit i₀).reps ∘ (fun n => start i₀ + n),
        (baseLimit i₀).value, (baseLimit i₀).jet⟩ : NativeCoulombLimit (K i₀) m) =
      ⟨L₀.reps ∘ r, L₀.value, L₀.jet⟩
    rw [hStartPositive]
    simp only [Nat.zero_add]
    exact hBasePositive
  · intro i n
    by_cases hi : i = i₀
    · subst i
      exact hInitial.trans (ht.monotone (Nat.zero_le _))
    · change N i ≤ t (r ((if i = i₀ then 0 else N i) + n))
      rw [ite_eq_right hi]
      exact (Nat.le_add_right (N i) n).trans ((hr.id_le _).trans (ht.id_le _))
  · intro i
    have hTail : StrictMono (tail i) := fun a b hab => Nat.add_lt_add_left hab (start i)
    exact nativeLimit_subsequence (b := basis) (s := shiftedStage i ∘ t ∘ r)
      (l := baseLimit i) (r := tail i) (hBaseLimits i) hTail

end KnotHolonomy.ProofExecution20261113.OriginalDelayedCoulombChartsKeepTheirActualCommonStages
