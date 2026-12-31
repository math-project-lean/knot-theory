import KnotHolonomy.ProofExecution20261113.OriginalASDCompactLocalWeakJetsHaveOneSmoothPhysicalCore
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFixedReadWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory
open scoped _root_.Topology ContDiff ENNReal InnerProductSpace BigOperators
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets
  (OrderedWeakJets same_fixed_linear_read_preserves_every_actual_ordered_weak_jet)
open OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra
open OriginalASDCompactLocalWeakJetsHaveOneSmoothPhysicalCore
  (the_same_cutoff_local_weak_jets_have_one_compact_smooth_physical_core)
set_option maxHeartbeats 132000000
set_option maxRecDepth 50000
set_option synthInstance.maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 156000000

namespace KnotHolonomy.ProofExecution20261113.OriginalUniformlyBoundedPointwiseCauchyMultipliersKeepTheActualStrongColorRead

-- Use the same representatives for the moving input and for a constant
-- sequence.  The bound is relative to the input, so no restriction on the
-- mass of μ enters the construction.
private theorem lift_multiplier_reads
    {μ : Measure V} (S : ℕ → V → C →L[ℝ] C)
    (hS : ∀ n, AEStronglyMeasurable (S n) μ)
    (D : ℝ) (hb : ∀ᵐ x ∂μ, ∀ n, ‖S n x‖ ≤ D)
    (u : ℕ → Lp C 2 μ) :
    ∃ v : ℕ → Lp C 2 μ,
      ∀ n, (fun x => v n x) =ᵐ[μ] fun x => S n x (u n x) := by
  let r : ℕ → V → C := fun n x => S n x (u n x)
  have heval : Continuous (fun p : (C →L[ℝ] C) × C => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hmeas (n : ℕ) : AEStronglyMeasurable (r n) μ := by
    have hu : AEStronglyMeasurable (fun x => u n x) μ :=
      Lp.aestronglyMeasurable (u n)
    exact heval.comp_aestronglyMeasurable ((hS n).prodMk hu)
  have hbound (n : ℕ) : ∀ᵐ x ∂μ, ‖r n x‖ ≤ D * ‖u n x‖ := by
    filter_upwards [hb] with x hx
    exact ((S n x).le_opNorm (u n x)).trans
      (mul_le_mul_of_nonneg_right (hx n) (norm_nonneg _))
  have hmem (n : ℕ) : MemLp (r n) 2 μ :=
    (Lp.memLp (u n)).of_le_mul (hmeas n) (hbound n)
  refine ⟨fun n => (hmem n).toLp (r n), ?_⟩
  intro n
  exact (hmem n).coeFn_toLp

-- The operator limit is used only at the given point.  Selecting the
-- limit of the evaluated sequence keeps the representative C-valued.
private theorem fixed_input_limit_class
    {μ : Measure V} (S : ℕ → V → C →L[ℝ] C)
    (D : ℝ) (hSD : ∀ᵐ x ∂μ,
      (∀ n, ‖S n x‖ ≤ D) ∧ CauchySeq (fun n => S n x))
    (w : Lp C 2 μ) (q : ℕ → Lp C 2 μ)
    (hq : ∀ n, (fun x => q n x) =ᵐ[μ] fun x => S n x (w x)) :
    ∃ z : Lp C 2 μ, ∀ᵐ x ∂μ,
      (∀ n, ‖q n x‖ ≤ D * ‖w x‖) ∧
      ‖z x‖ ≤ D * ‖w x‖ ∧
      Tendsto (fun n => q n x) atTop (𝓝 (z x)) ∧
      Tendsto (fun n => S n x (w x)) atTop (𝓝 (z x)) := by
  have hall : ∀ᵐ x ∂μ, ∀ n, q n x = S n x (w x) :=
    ae_all_iff.mpr hq
  have hbound : ∀ᵐ x ∂μ, ∀ n, ‖q n x‖ ≤ D * ‖w x‖ := by
    filter_upwards [hall, hSD] with x hx hs
    intro n
    rw [hx n]
    exact ((S n x).le_opNorm (w x)).trans
      (mul_le_mul_of_nonneg_right (hs.1 n) (norm_nonneg _))
  have hex : ∀ᵐ x ∂μ, ∃ c : C,
      Tendsto (fun n => q n x) atTop (𝓝 c) := by
    filter_upwards [hall, hSD] with x hx hs
    obtain ⟨A, hA⟩ := cauchySeq_tendsto_of_complete hs.2
    have hev : Continuous (fun B : C →L[ℝ] C => B (w x)) :=
      continuous_id.clm_apply continuous_const
    refine ⟨A (w x), ?_⟩
    have heq : (fun n => q n x) = (fun n => S n x (w x)) :=
      funext hx
    rw [heq]
    exact (hev.tendsto A).comp hA
  have hm (n : ℕ) : AEStronglyMeasurable (fun x => q n x) μ :=
    Lp.aestronglyMeasurable (q n)
  obtain ⟨g, hg, hlim⟩ :=
    exists_stronglyMeasurable_limit_of_tendsto_ae
      (f := fun n x => q n x) hm hex
  have hgb : ∀ᵐ x ∂μ, ‖g x‖ ≤ D * ‖w x‖ := by
    filter_upwards [hlim, hbound] with x hx hbx
    exact le_of_tendsto hx.norm (Eventually.of_forall hbx)
  have hmem : MemLp g 2 μ :=
    (Lp.memLp w).of_le_mul hg.aestronglyMeasurable hgb
  let z : Lp C 2 μ := hmem.toLp g
  have hz : (fun x => z x) =ᵐ[μ] g := hmem.coeFn_toLp
  refine ⟨z, ?_⟩
  filter_upwards [hall, hbound, hgb, hlim, hz] with x hx hb hgx hl he
  change z x = g x at he
  rw [he]
  refine ⟨hb, hgx, hl, ?_⟩
  have heq : (fun n => q n x) = (fun n => S n x (w x)) :=
    funext hx
  rw [← heq]
  exact hl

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

-- Dominate the squared error by a constant multiple of the energy
-- density of the fixed input.  This also works when μ is infinite.
private theorem fixed_input_strong_convergence
    {μ : Measure V} (w : Lp C 2 μ) (D : ℝ)
    (q : ℕ → Lp C 2 μ) (z : Lp C 2 μ)
    (h : ∀ᵐ x ∂μ,
      (∀ n, ‖q n x‖ ≤ D * ‖w x‖) ∧
      ‖z x‖ ≤ D * ‖w x‖ ∧
      Tendsto (fun n => q n x) atTop (𝓝 (z x))) :
    Tendsto q atTop (𝓝 z) := by
  let e : ℕ → V → ℝ := fun n x => ‖q n x - z x‖ ^ 2
  let b : V → ℝ := fun x => (D + D) ^ 2 * ‖w x‖ ^ 2
  have hw : Integrable (fun x => ‖w x‖ ^ 2) μ :=
    (Lp.memLp w).norm.integrable_sq
  have hb : Integrable b μ := hw.const_mul ((D + D) ^ 2)
  have hmeas (n : ℕ) : AEStronglyMeasurable (e n) μ := by
    have hdiff : AEStronglyMeasurable
        (fun x => q n x - z x) μ :=
      (Lp.aestronglyMeasurable (q n)).sub (Lp.aestronglyMeasurable z)
    have hsquare : Continuous (fun r : ℝ => r ^ 2) :=
      continuous_id.pow 2
    exact hsquare.comp_aestronglyMeasurable hdiff.norm
  have hbound (n : ℕ) : ∀ᵐ x ∂μ, ‖e n x‖ ≤ b x := by
    filter_upwards [h] with x hx
    have hdiff : ‖q n x - z x‖ ≤ (D + D) * ‖w x‖ := by
      rw [add_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hx.1 n) hx.2.1)
    dsimp only [e, b]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hdiff 2
  have hzero : ∀ᵐ x ∂μ,
      Tendsto (fun n => e n x) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [h] with x hx
    have hd : Tendsto (fun n => dist (q n x) (z x)) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp hx.2.2
    simpa only [e, dist_eq_norm, zero_pow (by decide : 2 ≠ 0)] using
      hd.pow 2
  have henergy : Tendsto
      (fun n => ∫ x, e n x ∂μ) atTop (𝓝 (0 : ℝ)) := by
    simpa only [integral_zero] using
      (tendsto_integral_filter_of_dominated_convergence
        (μ := μ) (l := atTop) (F := e) (f := fun _ => (0 : ℝ))
        b (Eventually.of_forall hmeas)
        (Eventually.of_forall hbound) hb hzero)
  have hsquared : Tendsto
      (fun n => dist (q n) z ^ 2) atTop (𝓝 0) := by
    refine henergy.congr fun n => ?_
    exact (squared_distance_of_color_classes (q n) z).symm
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [Real.sqrt_sq dist_nonneg, Real.sqrt_zero] using hsquared.sqrt

-- Compare at a single index before taking the limit.  Both sides are
-- differences of actual L² classes, represented by pointwise differences.
private theorem transfer_to_moving_input
    {μ : Measure V} (S : ℕ → V → C →L[ℝ] C)
    (D : ℝ) (hb : ∀ᵐ x ∂μ, ∀ n, ‖S n x‖ ≤ D)
    (u v q : ℕ → Lp C 2 μ) (w z : Lp C 2 μ)
    (hv : ∀ n, (fun x => v n x) =ᵐ[μ] fun x => S n x (u n x))
    (hq : ∀ n, (fun x => q n x) =ᵐ[μ] fun x => S n x (w x))
    (hu : Tendsto u atTop (𝓝 w)) (hlim : Tendsto q atTop (𝓝 z)) :
    Tendsto v atTop (𝓝 z) := by
  have hdist (n : ℕ) : dist (v n) (q n) ≤ D * dist (u n) w := by
    rw [dist_eq_norm, dist_eq_norm]
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hb, hv n, hq n, Lp.coeFn_sub (v n) (q n),
      Lp.coeFn_sub (u n) w] with x hx hvx hqx hleft hright
    change v n x = S n x (u n x) at hvx
    change q n x = S n x (w x) at hqx
    change (v n - q n : Lp C 2 μ) x = v n x - q n x at hleft
    change (u n - w : Lp C 2 μ) x = u n x - w x at hright
    rw [hleft, hright, hvx, hqx, ← map_sub]
    exact ((S n x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hx n) (norm_nonneg _))
  have hsmall : Tendsto (fun n => D * dist (u n) w) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_iff_dist_tendsto_zero.mp hu).const_mul D
  have hsum : Tendsto (fun n => D * dist (u n) w + dist (q n) z)
      atTop (𝓝 0) := by
    simpa only [zero_add] using
      hsmall.add (tendsto_iff_dist_tendsto_zero.mp hlim)
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hsum (fun _ => dist_nonneg) ?_
  intro n
  exact (dist_triangle (v n) (q n) z).trans
    (add_le_add (hdist n) le_rfl)

theorem pointwise_cauchy_bounded_endomorphisms_preserve_the_original_l2_cauchy_sequence :
  ∀ (μ : Measure V) (S : ℕ → V → C →L[ℝ] C) (u : ℕ → Lp C 2 μ),
    (∀ n, AEStronglyMeasurable (S n) μ) →
    (∃ D : ℝ, 0 ≤ D ∧ ∀ᵐ x ∂μ, (∀ n, ‖S n x‖ ≤ D) ∧ CauchySeq (fun n => S n x)) →
    CauchySeq u →
    ∃ v : ℕ → Lp C 2 μ, CauchySeq v ∧
      (∀ n, (fun x => v n x) =ᵐ[μ] fun x => S n x (u n x)) ∧
      ∀ w : Lp C 2 μ, Tendsto u atTop (𝓝 w) →
        ∃ z : Lp C 2 μ, Tendsto v atTop (𝓝 z) ∧
          (∀ᵐ x ∂μ, Tendsto (fun n => S n x (w x)) atTop (𝓝 (z x))) := by
  intro μ S u hS hD hu
  obtain ⟨D, _, hSD⟩ := hD
  have hb : ∀ᵐ x ∂μ, ∀ n, ‖S n x‖ ≤ D := by
    filter_upwards [hSD] with x hx
    exact hx.1
  obtain ⟨v, hv⟩ := lift_multiplier_reads S hS D hb u
  have hfor : ∀ w : Lp C 2 μ, Tendsto u atTop (𝓝 w) →
      ∃ z : Lp C 2 μ, Tendsto v atTop (𝓝 z) ∧
        (∀ᵐ x ∂μ, Tendsto (fun n => S n x (w x)) atTop (𝓝 (z x))) := by
    intro w hw
    obtain ⟨q, hq⟩ := lift_multiplier_reads S hS D hb (fun _ => w)
    obtain ⟨z, hz⟩ := fixed_input_limit_class S D hSD w q hq
    have hlim : Tendsto q atTop (𝓝 z) := by
      apply fixed_input_strong_convergence w D q z
      filter_upwards [hz] with x hx
      exact ⟨hx.1, hx.2.1, hx.2.2.1⟩
    refine ⟨z, transfer_to_moving_input S D hb u v q w z hv hq hw hlim, ?_⟩
    filter_upwards [hz] with x hx
    exact hx.2.2.2
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hu
  obtain ⟨z, hz, _⟩ := hfor w hw
  exact ⟨v, hz.cauchySeq, hv, hfor⟩

end KnotHolonomy.ProofExecution20261113.OriginalUniformlyBoundedPointwiseCauchyMultipliersKeepTheActualStrongColorRead
