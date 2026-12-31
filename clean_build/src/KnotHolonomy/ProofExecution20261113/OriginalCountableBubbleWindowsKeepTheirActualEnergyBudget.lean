import KnotHolonomy.ProofExecution20261113.OriginalObservedBubbleAtlasHasItsSamePositiveNativeLimit
import KnotHolonomy.ProofExecution20261113.OriginalPositivePlateauFitsTheActualInnerGoodBall

noncomputable section
open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalCountableBubbleWindowsKeepTheirActualEnergyBudget

universe u

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet)
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (coordinateTwoSquare)
open OriginalFiniteCoulombAtlasHasItsCommonNativeLimit
  (NativeCoulombStage NativeCoulombLimit NativeCoulombLimitOf)
open OriginalObservedBubbleAtlasHasItsSamePositiveNativeLimit (actualCommonLimitCurvature)

def ExpectedActualCountableBubbleWindowsKeepTheirSameEnergyBudget : Prop :=
  ∀ (I : Type u) [Countable I] (K O P : I → Set E4)
    (c : I → E4) (r : I → ℝ) (Ω : Set E4),
    let φ := fun i (x : E4) => c i + r i • x
    IsOpen Ω → (∀ i, IsCompact (P i) ∧ 0 < r i) → Ω = ⋃ i, φ i '' (P i) →
    ∀ (m : ℕ) (basis : OrthonormalBasis (Fin m) ℝ V) (X : Submodule ℝ (Jet 2))
      (s : I → ℕ → NativeCoulombStage X) (L : ∀ i, NativeCoulombLimit (K i) m)
      (e : ℕ → E4 → ℝ) (f : E4 → ℝ) (t : ℕ → ℕ) (M : ℝ),
    0 ≤ M → (∀ n, Integrable (e n) (volume : Measure E4) ∧
      (∀ x, 0 ≤ e n x) ∧ (∫ x, e n x ∂(volume : Measure E4)) ≤ M) →
    ContinuousOn f Ω → (∀ x ∈ Ω, 0 ≤ f x) →
    (∀ i, NativeCoulombLimitOf (O i) (P i) basis (s i ∘ t) (L i)) →
    (∀ i, ∀ᶠ n in atTop,
      (s i (t n)).e =ᵐ[(volume : Measure E4).restrict (P i)]
        fun x => (r i)^4 * e (t n) (φ i x)) →
    (∀ i,
      (fun x => coordinateTwoSquare (actualCommonLimitCurvature basis (L i) x))
        =ᵐ[(volume : Measure E4).restrict (P i)] fun x => (r i)^4 * f (φ i x)) →
    (∀ i (Q : Set E4), MeasurableSet Q → Q ⊆ φ i '' (P i) →
      Tendsto (fun n => ∫ x in Q, ‖e (t n) x - f x‖ ∂(volume : Measure E4)) atTop (𝓝 0)) ∧
    IntegrableOn f Ω (volume : Measure E4) ∧
    (∫ x in Ω, f x ∂(volume : Measure E4)) ≤ M


open OriginalPositivePlateauFitsTheActualInnerGoodBall
  (the_actual_affine_quartic_mass_uses_its_own_image)

private theorem energy_budget_of_countable_windows
    {I : Type u} [Countable I] (W : I → Set E4) (Ω : Set E4)
    (g : ℕ → E4 → ℝ) (f : E4 → ℝ) (M : ℝ)
    (hΩ : IsOpen Ω) (hW : ∀ i, IsCompact (W i)) (hCover : Ω = ⋃ i, W i)
    (hM : 0 ≤ M)
    (hStage : ∀ n, Integrable (g n) (volume : Measure E4) ∧
      (∀ x, 0 ≤ g n x) ∧ (∫ x, g n x ∂(volume : Measure E4)) ≤ M)
    (hf : ContinuousOn f Ω) (hNonneg : ∀ x ∈ Ω, 0 ≤ f x)
    (hLocal : ∀ i, Tendsto (fun n => ∫ x in W i, ‖g n x - f x‖ ∂(volume : Measure E4))
      atTop (𝓝 0)) :
    IntegrableOn f Ω (volume : Measure E4) ∧
      (∫ x in Ω, f x ∂(volume : Measure E4)) ≤ M := by
  classical
  let μ : Measure E4 := volume
  let U (J : Finset I) := ⋃ i ∈ J, W i
  let error (n : ℕ) (x : E4) := ‖g n x - f x‖
  have hSub (i : I) : W i ⊆ Ω := hCover.symm ▸ Set.subset_iUnion W i
  have hUSub (J : Finset I) : U J ⊆ Ω :=
    Set.iUnion₂_subset fun i _ => hSub i
  have hUCompact (J : Finset I) : IsCompact (U J) := J.isCompact_biUnion fun i _ => hW i
  have hIntegrableW (i : I) : IntegrableOn f (W i) μ :=
    ContinuousOn.integrableOn_compact (hW i) (hf.mono (hSub i))
  have hIntegrableU (J : Finset I) : IntegrableOn f (U J) μ :=
    ContinuousOn.integrableOn_compact (hUCompact J) (hf.mono (hUSub J))
  -- Subadditivity is applied to the error, with the finite union kept as one set.
  have hError (J : Finset I) :
      Tendsto (fun n => ∫ x in U J, error n x ∂μ) atTop (𝓝 0) := by
    induction J using Finset.induction_on with
    | empty => simp [U]
    | @insert i J hi ih =>
      have hInsert : U (insert i J) = W i ∪ U J := by simp [U]
      rw [hInsert]
      have hAdd := (hLocal i).add ih
      refine squeeze_zero (g := fun n => (∫ x in W i, error n x ∂μ) + (∫ x in U J, error n x ∂μ)) (fun n => integral_nonneg fun x => norm_nonneg _) ?_ ?_
      · intro n
        have hWi : Integrable (error n) (μ.restrict (W i)) :=
          (((hStage n).1.integrableOn (s := W i)).sub (hIntegrableW i)).norm
        have hUJ : Integrable (error n) (μ.restrict (U J)) :=
          (((hStage n).1.integrableOn (s := U J)).sub (hIntegrableU J)).norm
        calc
          (∫ x in W i ∪ U J, error n x ∂μ) ≤
              ∫ x, error n x ∂(μ.restrict (W i) + μ.restrict (U J)) :=
            integral_mono_measure (Measure.restrict_union_le _ _)
              (Eventually.of_forall fun x => norm_nonneg (g n x - f x)) (hWi.add_measure hUJ)
          _ = (∫ x in W i, error n x ∂μ) + (∫ x in U J, error n x ∂μ) :=
            integral_add_measure hWi hUJ
      · simpa only [error, μ, add_zero] using hAdd
  have hFiniteBound (J : Finset I) : (∫ x in U J, f x ∂μ) ≤ M := by
    have hLimit : Tendsto (fun n => M + ∫ x in U J, error n x ∂μ) atTop (𝓝 M) := by
      simpa only [add_zero] using tendsto_const_nhds.add (hError J)
    apply ge_of_tendsto hLimit
    refine Eventually.of_forall fun n => ?_
    have hInt : Integrable (g n) (μ.restrict (U J)) := (hStage n).1.integrableOn
    have hNorm := norm_integral_le_integral_norm (μ := μ.restrict (U J))
      (fun x => g n x - f x)
    rw [integral_sub hInt (hIntegrableU J), Real.norm_eq_abs] at hNorm
    have hLower := neg_le_abs ((∫ x in U J, g n x ∂μ) - (∫ x in U J, f x ∂μ))
    have hGlobal : (∫ x in U J, g n x ∂μ) ≤ M :=
      (setIntegral_le_integral (hStage n).1 (Eventually.of_forall (hStage n).2.1)).trans
        (hStage n).2.2
    change _ ≤ M + ∫ x in U J, ‖g n x - f x‖ ∂μ
    linarith
  have hFiniteNonneg (J : Finset I) : 0 ≤ᵐ[μ.restrict (U J)] f :=
    (ae_restrict_mem (hUCompact J).measurableSet).mono fun x hx => hNonneg x (hUSub J hx)
  have hNonnegΩ : 0 ≤ᵐ[μ.restrict Ω] f :=
    (ae_restrict_mem hΩ.measurableSet).mono hNonneg
  have hFiniteLIntegral (J : Finset I) :
      (∫⁻ x in U J, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal M := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hIntegrableU J) (hFiniteNonneg J)]
    exact ENNReal.ofReal_le_ofReal (hFiniteBound J)
  have hDirected : Directed (· ⊆ ·) U := by
    intro J H
    refine ⟨J ∪ H, Set.iUnion₂_mono' ?_, Set.iUnion₂_mono' ?_⟩
    · intro i hi
      exact ⟨i, Finset.mem_union_left H hi, Subset.rfl⟩
    · intro i hi
      exact ⟨i, Finset.mem_union_right J hi, Subset.rfl⟩
  have hUnion : Ω = ⋃ J : Finset I, U J := by
    rw [hCover]
    ext x
    simp only [Set.mem_iUnion, U]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨{i}, i, Finset.mem_singleton_self i, hi⟩
    · rintro ⟨J, i, _, hi⟩
      exact ⟨i, hi⟩
  have hMass : (∫⁻ x in Ω, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal M := by
    rw [hUnion, setLIntegral_iUnion_of_directed _ hDirected]
    exact iSup_le hFiniteLIntegral
  have hInt : IntegrableOn f Ω μ :=
    ⟨hf.aestronglyMeasurable hΩ.measurableSet,
      (hasFiniteIntegral_iff_ofReal hNonnegΩ).2 (hMass.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hInt, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hNonnegΩ hInt.aestronglyMeasurable]
  simpa only [ENNReal.toReal_ofReal hM] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hMass

theorem the_actual_countable_bubble_windows_keep_their_same_energy_budget :
    ExpectedActualCountableBubbleWindowsKeepTheirSameEnergyBudget.{u} := by
  classical
  intro I hCount K O P c r Ω φ hΩ hP hCover m basis X s L e f t M
    hM he hf hNonneg hNative hStage hLimit
  let μ : Measure E4 := volume
  let W (i : I) := φ i '' (P i)
  have hφ (i : I) : Continuous (φ i) := by
    change Continuous (fun x : E4 => c i + r i • x)
    fun_prop
  have hW (i : I) : IsCompact (W i) := (hP i).1.image (hφ i)
  have hWSub (i : I) : W i ⊆ Ω := hCover.symm ▸ Set.subset_iUnion W i
  have hLocal (i : I) (Q : Set E4) (hQ : MeasurableSet Q) (hQSub : Q ⊆ W i) :
      Tendsto (fun n => ∫ x in Q, ‖e (t n) x - f x‖ ∂μ) atTop (𝓝 0) := by
    let A := φ i ⁻¹' Q
    have hA : MeasurableSet A := (hφ i).measurable hQ
    have hInj : Function.Injective (φ i) := by
      intro x y hxy
      apply smul_right_injective E4 (hP i).2.ne'
      exact add_left_cancel hxy
    have hASub : A ⊆ P i := by
      intro x hx
      obtain ⟨y, hy, heq⟩ := hQSub hx
      simpa only [hInj heq] using hy
    have hImage : φ i '' A = Q := by
      refine Subset.antisymm (Set.image_preimage_subset _ _) ?_
      intro x hx
      obtain ⟨y, _, heq⟩ := hQSub hx
      refine ⟨y, ?_, heq⟩
      change φ i y ∈ Q
      rwa [heq]
    -- The compact-window indicator supplies a globally integrable affine input.
    let fW : E4 → ℝ := (W i).indicator f
    have hfW : Integrable fW μ :=
      (ContinuousOn.integrableOn_compact (hW i) (hf.mono (hWSub i))).integrable_indicator
        (hW i).measurableSet
    let D (n : ℕ) (x : E4) := ‖e (t n) x - fW x‖
    let d (n : ℕ) (x : E4) := (r i)^4 * D n (φ i x)
    let stageError (n : ℕ) (x : E4) :=
      ‖(s i (t n)).e x - coordinateTwoSquare (actualCommonLimitCurvature basis (L i) x)‖
    have hNativeError : Tendsto (fun n => ∫ x in P i, stageError n x ∂μ) atTop (𝓝 0) := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, h⟩ := hNative i
      exact h
    have hDAffine (n : ℕ) :=
      the_actual_affine_quartic_mass_uses_its_own_image (D n) (c i) (r i) (hP i).2
        (((he (t n)).1.sub hfW).norm)
    have hEq : (fun n => ∫ x in P i, stageError n x ∂μ) =ᶠ[atTop]
        (fun n => ∫ x in P i, d n x ∂μ) := by
      filter_upwards [hStage i] with n hn
      apply integral_congr_ae
      filter_upwards [hn, hLimit i, ae_restrict_mem (hP i).1.measurableSet] with x heq hlim hx
      have hxW : φ i x ∈ W i := ⟨x, hx, rfl⟩
      dsimp only [stageError, d, D, fW]
      rw [heq, hlim, Set.indicator_of_mem hxW, ← mul_sub, norm_mul,
        Real.norm_of_nonneg (pow_nonneg (hP i).2.le 4)]
    have hScaled := hNativeError.congr' hEq
    have hd (n : ℕ) (x : E4) : 0 ≤ d n x :=
      mul_nonneg (pow_nonneg (hP i).2.le 4) (norm_nonneg _)
    have hAConverges : Tendsto (fun n => ∫ x in A, d n x ∂μ) atTop (𝓝 0) :=
      squeeze_zero (fun n => integral_nonneg (hd n))
        (fun n => setIntegral_mono_set (hDAffine n).1.integrableOn
          (Eventually.of_forall (hd n)) (Eventually.of_forall fun _ hx => hASub hx)) hScaled
    apply hAConverges.congr'
    refine Eventually.of_forall fun n => ?_
    calc
      (∫ x in A, d n x ∂μ) = ∫ x in φ i '' A, D n x ∂μ := (hDAffine n).2 A hA
      _ = ∫ x in Q, D n x ∂μ := by rw [hImage]
      _ = ∫ x in Q, ‖e (t n) x - f x‖ ∂μ := by
        apply setIntegral_congr_fun hQ
        intro x hx
        simp only [D, fW, Set.indicator_of_mem (hQSub hx)]
  refine ⟨hLocal, energy_budget_of_countable_windows W Ω (e ∘ t) f M hΩ hW hCover hM
    (fun n => he (t n)) hf hNonneg ?_⟩
  exact fun i => hLocal i (W i) (hW i).measurableSet Subset.rfl

end KnotHolonomy.ProofExecution20261113.OriginalCountableBubbleWindowsKeepTheirActualEnergyBudget
