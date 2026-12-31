import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientLocalH1L4
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientScalarFirstOrder

noncomputable section
open Filter MeasureTheory KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDLowerOrderTermsAreCompactOnTheSameLocalizedJets

universe u v w z s

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1137:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_f1db9220baa5_B1137_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private theorem coefficient_exhaustion_L4
    {P : Type u} [MeasurableSpace P] (μ : Measure P)
    {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fact (1 ≤ (4 : ℝ≥0∞))]
    (s₀ : ℕ → Set P) (hs : ∀ n, MeasurableSet (s₀ n))
    (hMono : Monotone s₀) (hCover : ∀ p, ∃ n, p ∈ s₀ n) (a : Lp E 4 μ) :
    ∃ aₙ : ℕ → Lp E 4 μ,
      Tendsto aₙ atTop (nhds a) ∧
      (∀ n, MemLp (fun p => aₙ n p) ∞ μ) ∧
      (∀ n, ∀ᵐ p ∂μ, p ∉ s₀ n → aₙ n p = 0) := by
  let hm := (Lp.memLp a).aestronglyMeasurable
  let g : P → E := hm.mk (fun p => a p)
  have hgSM : StronglyMeasurable g := hm.stronglyMeasurable_mk
  have haG : (fun p => a p) =ᵐ[μ] g := hm.ae_eq_mk
  have hg : MemLp g 4 μ := (memLp_congr_ae haG).mp (Lp.memLp a)
  let A : ℕ → Set P := fun n => s₀ n ∩ {p | ‖g p‖ ≤ (n : ℝ)}
  let clip : ℕ → P → E := fun n => (A n).indicator g
  have hA (n : ℕ) : MeasurableSet (A n) :=
    (hs n).inter (measurableSet_le hgSM.norm.measurable measurable_const)
  have hSM (n : ℕ) : StronglyMeasurable (clip n) := hgSM.indicator (hA n)
  have hLp (n : ℕ) : MemLp (clip n) 4 μ := hg.indicator (hA n)
  let aₙ : ℕ → Lp E 4 μ := fun n => (hLp n).toLp (clip n)
  have hClipped (n : ℕ) : (fun p => aₙ n p) =ᵐ[μ] clip n := (hLp n).coeFn_toLp
  have hBounded (n : ℕ) : MemLp (clip n) ∞ μ := by
    refine memLp_top_of_bound (hSM n).aestronglyMeasurable (n : ℝ) (.of_forall fun p => ?_)
    by_cases hp : p ∈ A n
    · exact (show ‖clip n p‖ = ‖g p‖ by rw [show clip n p = g p from Set.indicator_of_mem hp _]).le.trans
        hp.2
    · rw [show clip n p = 0 from Set.indicator_of_notMem hp _]
      simp
  have hSupport (n : ℕ) : ∀ᵐ p ∂μ, p ∉ s₀ n → aₙ n p = 0 := by
    filter_upwards [hClipped n] with p hp hpn
    exact hp.trans (Set.indicator_of_notMem (fun h : p ∈ A n => hpn h.1) _)
  have hPoint (p : P) : ∀ᶠ n : ℕ in atTop, clip n p = g p := by
    obtain ⟨i,hi⟩ := hCover p
    obtain ⟨j,hj⟩ := exists_nat_ge ‖g p‖
    filter_upwards [eventually_ge_atTop (max i j)] with n hn
    have hin : p ∈ s₀ n := hMono ((le_max_left i j).trans hn) hi
    have hjn : (j : ℝ) ≤ n := by exact_mod_cast (le_max_right i j).trans hn
    exact Set.indicator_of_mem (show p ∈ A n from ⟨hin,hj.trans hjn⟩) _
  let differencePower : ℕ → P → ℝ≥0∞ :=
    fun n p => ‖(clip n - g) p‖ₑ ^ (4 : ℝ)
  have hMeas (n : ℕ) : Measurable (differencePower n) :=
    (ENNReal.continuous_rpow_const (y := (4 : ℝ))).measurable.comp
      (((hSM n).sub hgSM).enorm)
  have hDom (n : ℕ) : differencePower n ≤ᵐ[μ] fun p => ‖g p‖ₑ ^ (4 : ℝ) := by
    refine .of_forall fun p => ?_
    change ‖clip n p - g p‖ₑ ^ (4 : ℝ) ≤ ‖g p‖ₑ ^ (4 : ℝ)
    by_cases hp : p ∈ A n
    · rw [show clip n p = g p from Set.indicator_of_mem hp _]
      simp [ENNReal.zero_rpow_of_pos (by norm_num : 0 < (4 : ℝ))]
    · rw [show clip n p = 0 from Set.indicator_of_notMem hp _]
      simp
  have hFinite : (∫⁻ p, ‖g p‖ₑ ^ (4 : ℝ) ∂μ) ≠ ∞ := by
    simpa using
      (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (p := (4 : ℝ≥0∞))
        (by norm_num) (by simp) hg.eLpNorm_lt_top).ne
  have hPointPower (p : P) : Tendsto (fun n => differencePower n p) atTop (nhds 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hPoint p] with n hp
    change (0 : ℝ≥0∞) = ‖clip n p - g p‖ₑ ^ (4 : ℝ)
    simp [hp,ENNReal.zero_rpow_of_pos (by norm_num : 0 < (4 : ℝ))]
  have hPowerLimit :
      Tendsto (fun n => ∫⁻ p, differencePower n p ∂μ) atTop (nhds 0) := by
    simpa using (tendsto_lintegral_of_dominated_convergence
      (μ := μ) (f := fun _ : P => (0 : ℝ≥0∞)) (fun p => ‖g p‖ₑ ^ (4 : ℝ))
      hMeas hDom hFinite (.of_forall hPointPower))
  have hNormEq (n : ℕ) : eLpNorm (clip n - g) 4 μ =
      (∫⁻ p, differencePower n p ∂μ) ^ (1 / (4 : ℝ)) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp)
      ((hSM n).sub hgSM).aestronglyMeasurable]
    norm_num [differencePower]
  have hNormLimit : Tendsto (fun n => eLpNorm (clip n - g) 4 μ) atTop (nhds 0) := by
    have hRoot : Tendsto (fun n => (∫⁻ p, differencePower n p ∂μ) ^ (1 / (4 : ℝ)))
        atTop (nhds ((0 : ℝ≥0∞) ^ (1 / (4 : ℝ)))) :=
      (ENNReal.continuous_rpow_const (y := (1 / (4 : ℝ)))).continuousAt.tendsto.comp hPowerLimit
    rw [ENNReal.zero_rpow_of_pos (by norm_num : 0 < 1 / (4 : ℝ))] at hRoot
    exact hRoot.congr' (.of_forall fun n => (hNormEq n).symm)
  have hConverges : Tendsto aₙ atTop (nhds (hg.toLp g)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' clip hLp g hg).2 hNormLimit
  have hTarget : hg.toLp g = a := Lp.ext (hg.coeFn_toLp.trans haG.symm)
  rw [hTarget] at hConverges
  exact ⟨aₙ,hConverges,fun n => (memLp_congr_ae (hClipped n)).mpr (hBounded n),hSupport⟩

run_cmd recordBoundary "SAME_L4_FIELD_ACTUAL_DOMINATED_EXHAUSTION"

run_cmd recordBoundary "EXACT_PUBLIC_TYPE_BEGIN"

theorem the_original_fixed_L4_coefficient_compacts_the_same_localized_L2_and_L4_jet :
∀ (P : Type u) [MeasurableSpace P] (μ : Measure P)
    (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (E : Type w) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Type z) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (H : Type s) [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H],
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩;
  ∀ (s₀ : ℕ → Set P), (∀ n, MeasurableSet (s₀ n)) → Monotone s₀ →
    (∀ p : P, ∃ n, p ∈ s₀ n) →
    ∀ (J₂ : X →L[ℝ] Lp F 2 μ) (J₄ : X →L[ℝ] Lp F 4 μ),
      (∀ x : X, (fun p => J₂ x p) =ᵐ[μ] fun p => J₄ x p) →
      (∀ n, ∃ Jn : X →L[ℝ] Lp F 2 μ,
        IsCompactOperator Jn ∧
        ∀ x : X, (fun p => Jn x p) =ᵐ[μ] (s₀ n).indicator (fun p => J₂ x p)) →
      ∀ (B : E →L[ℝ] F →L[ℝ] H) (a : Lp E 4 μ),
        let K := ((originalL4L4BilinearToL2 μ B) a).comp J₄;
        IsCompactOperator K ∧
        (∀ x : X, (fun p => K x p) =ᵐ[μ] fun p => B (a p) (J₂ x p)) ∧
        ∃ (aₙ : ℕ → Lp E 4 μ) (Kₙ : ℕ → X →L[ℝ] Lp H 2 μ),
          Tendsto aₙ atTop (nhds a) ∧
          (∀ n, MemLp (fun p => aₙ n p) ∞ μ) ∧
          (∀ n, ∀ᵐ p ∂μ, p ∉ s₀ n → aₙ n p = 0) ∧
          (∀ n, Kₙ n = ((originalL4L4BilinearToL2 μ B) (aₙ n)).comp J₄) ∧
          (∀ n, IsCompactOperator (Kₙ n)) ∧
          (∀ n, ‖K - Kₙ n‖ ≤ ‖B‖ * ‖a - aₙ n‖ * ‖J₄‖) ∧
          Tendsto Kₙ atTop (nhds K)
:= by
  classical
  intro P _ μ X _ _ E _ _ F _ _ H _ _ _
  let : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  intro s₀ hs hMono hCover J₂ J₄ hSame hLocalized B a K
  obtain ⟨aₙ,hCoeffLimit,hBounded,hSupport⟩ := coefficient_exhaustion_L4 μ s₀ hs hMono hCover a
  let L := originalL4L4BilinearToL2 μ B
  let liftProduct : Lp E 4 μ →L[ℝ] X →L[ℝ] Lp H 2 μ := (L.precompR X).flip J₄
  let Kₙ : ℕ → X →L[ℝ] Lp H 2 μ := fun n => liftProduct (aₙ n)
  have hLiteral (b : Lp E 4 μ) : liftProduct b = (L b).comp J₄ := rfl
  have hPair (x : X) : (fun p => K x p) =ᵐ[μ] fun p => B (a p) (J₂ x p) := by
    filter_upwards [originalL4L4BilinearToL2_has_actual_ae_value μ B a (J₄ x),hSame x] with p hp hjet
    exact hp.trans (congrArg (B (a p)) hjet.symm)
  have hCompactN (n : ℕ) : IsCompactOperator (Kₙ n) := by
    obtain ⟨Jn,hJn,hJnValue⟩ := hLocalized n
    obtain ⟨R,hR⟩ := original_bounded_bilinear_Linfty_field_gives_actual_L2_multiplier
      μ B (fun p => aₙ n p) (hBounded n)
    have hEq : R.comp Jn = Kₙ n := by
      apply ContinuousLinearMap.ext
      intro x
      apply Lp.ext
      filter_upwards [hR (Jn x),hJnValue x,hSame x,hSupport n,
        originalL4L4BilinearToL2_has_actual_ae_value μ B (aₙ n) (J₄ x)] with p hRval hJnval hX hA hL
      change R (Jn x) p = L (aₙ n) (J₄ x) p
      rw [hRval,hL,hJnval]
      by_cases hp : p ∈ s₀ n
      · rw [Set.indicator_of_mem hp]
        exact congrArg (B (aₙ n p)) hX
      · simp [hA hp]
    rw [← hEq]
    exact hJn.clm_comp R
  run_tac liftM (recordBoundary "ACTUAL_LOCALIZED_COMPACT_MULTIPLIERS_AND_AE_VALUES")
  have hOperatorBound (n : ℕ) : ‖K - Kₙ n‖ ≤ ‖B‖ * ‖a - aₙ n‖ * ‖J₄‖ := by
    have hDifference : K - Kₙ n = liftProduct (a - aₙ n) := by
      exact (map_sub liftProduct a (aₙ n)).symm
    rw [hDifference]
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    change ‖L (a - aₙ n) (J₄ x)‖ ≤ (‖B‖ * ‖a - aₙ n‖ * ‖J₄‖) * ‖x‖
    calc
      _ ≤ ‖B‖ * ‖a - aₙ n‖ * ‖J₄ x‖ :=
        originalL4L4BilinearToL2_actual_norm_bound μ B (a - aₙ n) (J₄ x)
      _ ≤ ‖B‖ * ‖a - aₙ n‖ * (‖J₄‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left (J₄.le_opNorm x) (by positivity)
      _ = _ := (mul_assoc _ _ _).symm
  have hOperatorLimit : Tendsto Kₙ atTop (nhds K) :=
    (liftProduct.continuous.tendsto a).comp hCoeffLimit
  have hCompact : IsCompactOperator K :=
    isCompactOperator_of_tendsto hOperatorLimit (.of_forall hCompactN)
  exact ⟨hCompact,hPair,aₙ,Kₙ,hCoeffLimit,hBounded,hSupport,fun n => hLiteral (aₙ n),
    hCompactN,hOperatorBound,hOperatorLimit⟩

run_cmd recordBoundary "SAME_COMPACT_OPERATOR_AND_LITERAL_NORM_CONVERGENCE"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDLowerOrderTermsAreCompactOnTheSameLocalizedJets
