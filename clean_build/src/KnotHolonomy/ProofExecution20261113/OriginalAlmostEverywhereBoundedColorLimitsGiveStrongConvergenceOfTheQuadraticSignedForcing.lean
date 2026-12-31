import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002SignedLocalSmoothGain
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFixedReadWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinarySmoothReferenceGain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal (End signedPrincipal)
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets (OrderedWeakJets)
open OriginalASDRegularSourcePRO002HigherOrdinarySmoothReferenceGain (Words)
open OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra
open OriginalASDMeasuredPRO002SignedLocalSmoothGain (same_actual_signed_periodic_coefficients_raise_their_original_local_weak_order)
open scoped _root_.Topology ContDiff ENNReal InnerProductSpace BigOperators
set_option maxHeartbeats 78000000
set_option synthInstance.maxHeartbeats 1600000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 125000000
set_option maxRecDepth 40000

namespace KnotHolonomy.ProofExecution20261113.OriginalAlmostEverywhereBoundedColorLimitsGiveStrongConvergenceOfTheQuadraticSignedForcing

private theorem squared_distance_of_color_classes
    {μ : Measure V} (v w : Lp C 2 μ) :
    dist v w ^ 2 = ∫ x, ‖v x - w x‖ ^ 2 ∂μ := by
  have hinner :
      ‖v - w‖ ^ 2 = ∫ x, ‖(v - w : Lp C 2 μ) x‖ ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    congr 1
    funext x
    exact real_inner_self_eq_norm_sq _
  rw [dist_eq_norm, hinner]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub v w] with x hx
  change (v - w : Lp C 2 μ) x = v x - w x at hx
  rw [hx]

-- Work on the product of the two tails.  The representatives in this
-- integral are the two original reads, so the pointwise hypothesis applies
-- simultaneously for every pair of indices outside the same null set.
private theorem bounded_color_classes_cauchy
    {μ : Measure V} [IsFiniteMeasure μ]
    (X : ℕ → Lp C 2 μ) (D : ℝ)
    (hX : ∀ᵐ x ∂μ,
      (∀ n, ‖X n x‖ ≤ D) ∧ CauchySeq (fun n => X n x)) :
    CauchySeq X := by
  let e : ℕ × ℕ → V → ℝ :=
    fun ij x => ‖X ij.1 x - X ij.2 x‖ ^ 2
  have hmeas (ij : ℕ × ℕ) : AEStronglyMeasurable (e ij) μ := by
    have hdiff : AEStronglyMeasurable
        (fun x => X ij.1 x - X ij.2 x) μ :=
      (Lp.aestronglyMeasurable (X ij.1)).sub
        (Lp.aestronglyMeasurable (X ij.2))
    have hsquare : Continuous (fun r : ℝ => r ^ 2) :=
      continuous_id.pow 2
    exact hsquare.comp_aestronglyMeasurable hdiff.norm
  have hbound (ij : ℕ × ℕ) :
      ∀ᵐ x ∂μ, ‖e ij x‖ ≤ (D + D) ^ 2 := by
    filter_upwards [hX] with x hx
    have hdiff : ‖X ij.1 x - X ij.2 x‖ ≤ D + D :=
      (norm_sub_le _ _).trans (add_le_add (hx.1 ij.1) (hx.1 ij.2))
    dsimp only [e]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hdiff 2
  have hzero : ∀ᵐ x ∂μ,
      Tendsto (fun ij => e ij x) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [hX] with x hx
    have hdist : Tendsto
        (fun ij : ℕ × ℕ => dist (X ij.1 x) (X ij.2 x)) atTop (𝓝 0) :=
      cauchySeq_iff_tendsto_dist_atTop_0.mp hx.2
    simpa only [e, dist_eq_norm, zero_pow (by decide : 2 ≠ 0)] using
      hdist.pow 2
  have hint : Integrable (fun _ : V => (D + D) ^ 2) μ :=
    integrable_const _
  have henergy : Tendsto
      (fun ij => ∫ x, e ij x ∂μ) atTop (𝓝 (0 : ℝ)) := by
    simpa only [integral_zero] using
      (tendsto_integral_filter_of_dominated_convergence
        (μ := μ) (l := atTop) (F := e) (f := fun _ => (0 : ℝ))
        (fun _ => (D + D) ^ 2)
        (Eventually.of_forall hmeas)
        (Eventually.of_forall hbound) hint hzero)
  have hsquared : Tendsto
      (fun ij : ℕ × ℕ => dist (X ij.1) (X ij.2) ^ 2) atTop (𝓝 0) := by
    refine henergy.congr fun ij => ?_
    exact (squared_distance_of_color_classes (X ij.1) (X ij.2)).symm
  apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
  simpa only [Real.sqrt_sq dist_nonneg, Real.sqrt_zero] using hsquared.sqrt

private theorem measurable_color_correction
    {O : Set V} (ho : IsOpen O) (hc : IsCompact (closure O))
    (A : V → C →L[ℝ] C) (T : V → C →L[ℝ] C →L[ℝ] C)
    (ha : ContinuousOn A (closure O)) (ht : ContinuousOn T (closure O))
    (z : Lp C 2 ((volume : Measure V).restrict O)) :
    AEStronglyMeasurable
      (fun x => A x (z x) + T x (z x) (z x))
      ((volume : Measure V).restrict O) := by
  let μ := (volume : Measure V).restrict O
  have hA : AEStronglyMeasurable A μ :=
    ha.aestronglyMeasurable_of_subset_isCompact hc ho.measurableSet subset_closure
  have hT : AEStronglyMeasurable T μ :=
    ht.aestronglyMeasurable_of_subset_isCompact hc ho.measurableSet subset_closure
  have hz : AEStronglyMeasurable (fun x => z x) μ :=
    Lp.aestronglyMeasurable z
  have hEval : Continuous (fun p : (C →L[ℝ] C) × C => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hEval₂ : Continuous
      (fun p : (C →L[ℝ] C →L[ℝ] C) × C => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hlinear : AEStronglyMeasurable (fun x => A x (z x)) μ :=
    hEval.comp_aestronglyMeasurable (hA.prodMk hz)
  have hpartial : AEStronglyMeasurable (fun x => T x (z x)) μ :=
    hEval₂.comp_aestronglyMeasurable (hT.prodMk hz)
  have hquadratic : AEStronglyMeasurable (fun x => T x (z x) (z x)) μ :=
    hEval.comp_aestronglyMeasurable (hpartial.prodMk hz)
  exact hlinear.add hquadratic

set_option synthInstance.maxSize 4096 in
private theorem bounded_cauchy_color_correction
    {O : Set V} (ho : IsOpen O) (hc : IsCompact (closure O))
    (A : V → C →L[ℝ] C) (T : V → C →L[ℝ] C →L[ℝ] C)
    (ha : ContinuousOn A (closure O)) (ht : ContinuousOn T (closure O))
    (X : ℕ → Lp C 2 ((volume : Measure V).restrict O))
    (D : ℝ) (hD : 0 ≤ D)
    (hX : ∀ᵐ x ∂(volume : Measure V).restrict O,
      (∀ n, ‖X n x‖ ≤ D) ∧ CauchySeq (fun n => X n x)) :
    ∃ B : ℝ, ∀ᵐ x ∂(volume : Measure V).restrict O,
      (∀ n, ‖A x (X n x) + T x (X n x) (X n x)‖ ≤ B) ∧
      CauchySeq (fun n => A x (X n x) + T x (X n x) (X n x)) := by
  have bound_on_closure {F : Type} [NormedAddCommGroup F]
      (f : V → F) (hf : ContinuousOn f (closure O)) :
      ∃ b : ℝ, 0 ≤ b ∧ ∀ x ∈ closure O, ‖f x‖ ≤ b := by
    obtain ⟨b, hb⟩ := hc.exists_bound_of_continuousOn hf
    refine ⟨max b 0, le_max_right _ _, ?_⟩
    intro x hx
    exact (hb x hx).trans (le_max_left _ _)
  obtain ⟨a, ha0, ha'⟩ := bound_on_closure (F := C →L[ℝ] C) A ha
  obtain ⟨t, ht0, ht'⟩ := bound_on_closure (F := C →L[ℝ] C →L[ℝ] C) T ht
  refine ⟨a * D + t * D * D, ?_⟩
  filter_upwards [ae_restrict_mem ho.measurableSet, hX] with x hx hx'
  have hax : ‖A x‖ ≤ a := ha' x (subset_closure hx)
  have htx : ‖T x‖ ≤ t := ht' x (subset_closure hx)
  constructor
  · intro n
    have hu := hx'.1 n
    have hlin : ‖A x (X n x)‖ ≤ a * D :=
      ((A x).le_opNorm _).trans
        (mul_le_mul hax hu (norm_nonneg _) ha0)
    have hfirst : ‖T x‖ * ‖X n x‖ ≤ t * D :=
      mul_le_mul htx hu (norm_nonneg _) ht0
    have hquad : ‖T x (X n x) (X n x)‖ ≤ t * D * D :=
      ((T x).le_opNorm₂ _ _).trans
        (mul_le_mul hfirst hu (norm_nonneg _) (mul_nonneg ht0 hD))
    exact (norm_add_le _ _).trans (add_le_add hlin hquad)
  · obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hx'.2
    have hdiag : Continuous (fun v : C => T x v v) :=
      (T x).continuous.clm_apply continuous_id
    have hpoly : Continuous (fun v : C => A x v + T x v v) :=
      (A x).continuous.add hdiag
    have hlim : Tendsto (fun n => A x (X n x) + T x (X n x) (X n x))
        atTop (𝓝 (A x y + T x y y)) :=
      (hpoly.tendsto y).comp hy
    exact hlim.cauchySeq

-- Transfer all countably many representative identities at once before
-- applying the two-index estimate to the new L² classes.
private theorem lift_cauchy_color_reads
    {μ : Measure V} [IsFiniteMeasure μ]
    (r : ℕ → V → C) (hr : ∀ n, AEStronglyMeasurable (r n) μ)
    (B : ℝ) (hb : ∀ᵐ x ∂μ,
      (∀ n, ‖r n x‖ ≤ B) ∧ CauchySeq (fun n => r n x)) :
    ∃ q : ℕ → Lp C 2 μ,
      CauchySeq q ∧ ∀ n, (fun x => q n x) =ᵐ[μ] r n := by
  have hm (n : ℕ) : MemLp (r n) 2 μ := by
    apply MemLp.of_bound (hr n) B
    filter_upwards [hb] with x hx
    exact hx.1 n
  let q : ℕ → Lp C 2 μ := fun n => (hm n).toLp (r n)
  have hread (n : ℕ) : (fun x => q n x) =ᵐ[μ] r n :=
    (hm n).coeFn_toLp
  have hall : ∀ᵐ x ∂μ, ∀ n, q n x = r n x :=
    ae_all_iff.mpr hread
  refine ⟨q, bounded_color_classes_cauchy q B ?_, hread⟩
  filter_upwards [hall, hb] with x hx hbx
  have hseq : (fun n => q n x) = (fun n => r n x) := funext hx
  constructor
  · intro n
    rw [hx n]
    exact hbx.1 n
  · rw [hseq]
    exact hbx.2


theorem bounded_pointwise_limits_of_the_actual_color_read_give_l2_convergence_of_the_whole_semilinear_row :
  ∀ (O : Set V)
    (u : ℕ → Slots O) (p : ℕ → Lp C 2 ((volume : Measure V).restrict O))
    (A : V → C →L[ℝ] C) (T : V → C →L[ℝ] C →L[ℝ] C),
    IsOpen O → IsCompact (closure O) →
    ContinuousOn A (closure O) → ContinuousOn T (closure O) →
    (∃ D : ℝ, 0 ≤ D ∧ ∀ᵐ x ∂(volume : Measure V).restrict O,
      (∀ n, ‖u n [] x‖ ≤ D) ∧ CauchySeq (fun n => u n [] x)) →
    CauchySeq p →
    CauchySeq (fun n => u n []) ∧
    ∃ f : ℕ → Lp C 2 ((volume : Measure V).restrict O),
      CauchySeq f ∧ ∀ n,
        (fun x => f n x) =ᵐ[(volume : Measure V).restrict O]
          fun x => p n x + A x (u n [] x) + T x (u n [] x) (u n [] x) := by
  intro O u p A T ho hc ha ht hu hp
  obtain ⟨D, hD, hpoint⟩ := hu
  let μ := (volume : Measure V).restrict O
  have hfinite : (volume : Measure V) O < ⊤ :=
    (measure_mono (subset_closure : O ⊆ closure O)).trans_lt hc.measure_lt_top
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hfinite.ne
  let X : ℕ → Lp C 2 μ := fun n => u n []
  have hzero : CauchySeq X :=
    bounded_color_classes_cauchy X D hpoint
  refine ⟨hzero, ?_⟩
  let r : ℕ → V → C :=
    fun n x => A x (X n x) + T x (X n x) (X n x)
  have hmeas (n : ℕ) : AEStronglyMeasurable (r n) μ :=
    measurable_color_correction ho hc A T ha ht (X n)
  obtain ⟨B, hb⟩ :=
    bounded_cauchy_color_correction ho hc A T ha ht X D hD hpoint
  obtain ⟨q, hq, hread⟩ :=
    lift_cauchy_color_reads (μ := μ) r hmeas B hb
  refine ⟨fun n => p n + q n, hp.add hq, ?_⟩
  intro n
  filter_upwards [Lp.coeFn_add (p n) (q n), hread n] with x hsum hx
  change (p n + q n : Lp C 2 μ) x = p n x + q n x at hsum
  change q n x = A x (X n x) + T x (X n x) (X n x) at hx
  change (p n + q n : Lp C 2 μ) x =
    p n x + A x (X n x) + T x (X n x) (X n x)
  rw [hsum, hx, add_assoc]

end KnotHolonomy.ProofExecution20261113.OriginalAlmostEverywhereBoundedColorLimitsGiveStrongConvergenceOfTheQuadraticSignedForcing
