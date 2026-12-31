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
set_option maxHeartbeats 200000000
set_option maxRecDepth 66000

namespace KnotHolonomy.ProofExecution20261113.OriginalSmoothBilinearRowsPassThroughTwoStrongPhysicalFirstJetLimits

section
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

omit [InnerProductSpace ℝ F] in
private theorem norm_pair_estimate {μ : Measure V} (u v : Lp F 2 μ) :
    Integrable (fun x => ‖u x‖ * ‖v x‖) μ ∧
      (∫ x, ‖u x‖ * ‖v x‖ ∂μ) ≤ ‖u‖ * ‖v‖ := by
  let U : Lp ℝ 2 μ := (Lp.memLp u).norm.toLp (fun x => ‖u x‖)
  let W : Lp ℝ 2 μ := (Lp.memLp v).norm.toLp (fun x => ‖v x‖)
  have hu : ⇑U =ᵐ[μ] fun x => ‖u x‖ := (Lp.memLp u).norm.coeFn_toLp
  have hv : ⇑W =ᵐ[μ] fun x => ‖v x‖ := (Lp.memLp v).norm.coeFn_toLp
  have eu : ‖U‖ = ‖u‖ := by
    rw [Lp.norm_def, eLpNorm_congr_ae hu, eLpNorm_norm _ (Lp.aestronglyMeasurable u), Lp.norm_def]
  have ev : ‖W‖ = ‖v‖ := by
    rw [Lp.norm_def, eLpNorm_congr_ae hv, eLpNorm_norm _ (Lp.aestronglyMeasurable v), Lp.norm_def]
  have he : (fun x => inner ℝ (U x) (W x)) =ᵐ[μ] fun x => ‖u x‖ * ‖v x‖ := by
    filter_upwards [hu, hv] with x hx hy
    simp [hx, hy, mul_comm]
  refine ⟨(L2.integrable_inner (𝕜 := ℝ) U W).congr he, ?_⟩
  rw [← integral_congr_ae he, ← L2.inner_def, ← eu, ← ev]
  exact (le_abs_self _).trans (abs_real_inner_le_norm U W)

private theorem row_estimate {O : Set V} (ho : IsOpen O) (hk : IsCompact (closure O))
    (T : V → F →L[ℝ] F →L[ℝ] F) (ht : ContinuousOn T (closure O))
    (ψ : V → F) (hψ : Continuous ψ) :
    ∃ M : ℝ, ∀ u v : Lp F 2 (volume.restrict O),
      Integrable (fun x => inner ℝ (T x (u x) (v x)) (ψ x)) (volume.restrict O) ∧
      ‖∫ x in O, inner ℝ (T x (u x) (v x)) (ψ x)‖ ≤ M * (‖u‖ * ‖v‖) := by
  have bounded {G : Type} [NormedAddCommGroup G] (r : V → G)
      (hr : ContinuousOn r (closure O)) : ∃ b : ℝ, ∀ x ∈ closure O, ‖r x‖ ≤ b :=
    hk.exists_bound_of_continuousOn hr
  obtain ⟨A, hA⟩ := bounded (G := F →L[ℝ] F →L[ℝ] F) T ht
  obtain ⟨B, hB⟩ := hk.exists_bound_of_continuousOn hψ.continuousOn
  let M := |A| * |B|
  have hM : 0 ≤ M := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  refine ⟨M, ?_⟩
  intro u v
  have measurable_on {G : Type} [NormedAddCommGroup G] (r : V → G)
      (hr : ContinuousOn r (closure O)) : AEStronglyMeasurable r (volume.restrict O) :=
    (hr.mono subset_closure).aestronglyMeasurable ho.measurableSet
  have hT : AEStronglyMeasurable T (volume.restrict O) :=
    measurable_on (G := F →L[ℝ] F →L[ℝ] F) T ht
  have hm : AEStronglyMeasurable (fun x => T x (u x)) (volume.restrict O) := by
    have hc : Continuous (fun z : (F →L[ℝ] F →L[ℝ] F) × F => z.1 z.2) :=
      continuous_fst.clm_apply continuous_snd
    exact hc.comp_aestronglyMeasurable (hT.prodMk (Lp.aestronglyMeasurable u))
  have hn : AEStronglyMeasurable (fun x => T x (u x) (v x)) (volume.restrict O) := by
    have hc : Continuous (fun z : (F →L[ℝ] F) × F => z.1 z.2) :=
      continuous_fst.clm_apply continuous_snd
    exact hc.comp_aestronglyMeasurable (hm.prodMk (Lp.aestronglyMeasurable v))
  have hbound : ∀ᵐ x ∂volume.restrict O,
      ‖inner ℝ (T x (u x) (v x)) (ψ x)‖ ≤ M * (‖u x‖ * ‖v x‖) := by
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    have ht' : ‖T x‖ ≤ |A| := (hA x (subset_closure hx)).trans (le_abs_self _)
    have hp' : ‖ψ x‖ ≤ |B| := (hB x (subset_closure hx)).trans (le_abs_self _)
    calc
      _ ≤ ‖T x (u x) (v x)‖ * ‖ψ x‖ := norm_inner_le_norm _ _
      _ ≤ (|A| * ‖u x‖ * ‖v x‖) * |B| := by
        apply mul_le_mul _ hp' (norm_nonneg _) (by positivity)
        exact ((T x (u x)).le_opNorm (v x)).trans
          (mul_le_mul_of_nonneg_right (((T x).le_opNorm (u x)).trans
            (mul_le_mul_of_nonneg_right ht' (norm_nonneg _))) (norm_nonneg _))
      _ = _ := by unfold M; ring
  obtain ⟨hi, hcs⟩ := norm_pair_estimate u v
  refine ⟨(hi.const_mul M).mono' (hn.inner hψ.aestronglyMeasurable) hbound, ?_⟩
  refine (norm_integral_le_of_norm_le (hi.const_mul M) hbound).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hcs hM

private theorem row_limit {O : Set V} (ho : IsOpen O) (hk : IsCompact (closure O))
    (T : V → F →L[ℝ] F →L[ℝ] F) (ht : ContinuousOn T (closure O))
    (ψ : V → F) (hψ : Continuous ψ)
    {a b : ℕ → Lp F 2 (volume.restrict O)} {u v : Lp F 2 (volume.restrict O)}
    (ha : Tendsto a atTop (𝓝 u)) (hb : Tendsto b atTop (𝓝 v)) :
    Tendsto (fun n => ∫ x in O, inner ℝ (T x (a n x) (b n x)) (ψ x)) atTop
      (𝓝 (∫ x in O, inner ℝ (T x (u x) (v x)) (ψ x))) := by
  obtain ⟨M, hM⟩ := row_estimate ho hk T ht ψ hψ
  let J := fun r s : Lp F 2 (volume.restrict O) =>
    ∫ x in O, inner ℝ (T x (r x) (s x)) (ψ x)
  have split (n : ℕ) :
      J (a n) (b n) - J u v = J (a n - u) (b n) + J u (b n - v) := by
    unfold J
    rw [← integral_sub (hM (a n) (b n)).1 (hM u v).1,
      ← integral_add (hM (a n - u) (b n)).1 (hM u (b n - v)).1]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (a n) u, Lp.coeFn_sub (b n) v] with x hx hy
    simp only [hx, hy, Pi.sub_apply, map_sub, sub_apply, inner_sub_left]
    ring
  have hz₁ : Tendsto (fun n => ‖a n - u‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp ha
  have hz₂ : Tendsto (fun n => ‖b n - v‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hb
  have hz : Tendsto (fun n => M * (‖a n - u‖ * ‖b n‖) + M * (‖u‖ * ‖b n - v‖))
      atTop (𝓝 0) := by
    simpa only [zero_mul, mul_zero, add_zero] using
      ((hz₁.mul hb.norm).const_mul M).add ((hz₂.const_mul ‖u‖).const_mul M)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ hz
  intro n
  change ‖J (a n) (b n) - J u v‖ ≤ _
  rw [split]
  exact (norm_add_le _ _).trans (add_le_add (hM _ _).2 (hM _ _).2)

private theorem smooth_identity {O : Set V} (ho : IsOpen O)
    (d : V) (T : V → F →L[ℝ] F →L[ℝ] F) (ht : ContDiffOn ℝ ∞ T O)
    (f g φ : V → F) (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ O)
    (hg : ContDiff ℝ ∞ g) (hp : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hsub : tsupport φ ⊆ O) :
    (∫ x in O, inner ℝ
      (fderiv ℝ T x d (f x) (g x) + T x (fderiv ℝ f x d) (g x) +
        T x (f x) (fderiv ℝ g x d)) (φ x)) =
    -(∫ x in O, inner ℝ (T x (f x) (g x)) (fderiv ℝ φ x d)) := by
  let H := fun x => T x (f x) (g x)
  have hh : ContDiff ℝ ∞ H := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ O
    · exact ((ht.contDiffAt (ho.mem_nhds hx)).clm_apply hf.contDiffAt).clm_apply
        hg.contDiffAt
    · have hz : x ∉ tsupport f := fun h => hx (hs h)
      have he : H =ᶠ[𝓝 x] fun _ => (0 : F) := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with y hy
        change f y = 0 at hy
        simp [H, hy]
      exact contDiffAt_const.congr_of_eventuallyEq he
  have hd (x : V) (hx : x ∈ O) :
      fderiv ℝ H x d =
        fderiv ℝ T x d (f x) (g x) + T x (fderiv ℝ f x d) (g x) +
          T x (f x) (fderiv ℝ g x d) := by
    have ht₁ := (ht.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)
    have hf₁ := hf.differentiable (by simp) x
    have hg₁ := hg.differentiable (by simp) x
    have hprod := (ht₁.hasFDerivAt.clm_apply hf₁.hasFDerivAt).clm_apply hg₁.hasFDerivAt
    unfold H
    rw [hprod.fderiv]
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply]
    ac_rfl
  have hφ' : Continuous (fun x => fderiv ℝ φ x d) :=
    (hp.continuous_fderiv (by simp)).clm_apply continuous_const
  have hH' : Continuous (fun x => fderiv ℝ H x d) :=
    (hh.continuous_fderiv (by simp)).clm_apply continuous_const
  have hc' : HasCompactSupport (fun x => fderiv ℝ φ x d) :=
    hc.of_isClosed_subset isClosed_closure
      ((tsupport_comp_subset (g := fun L : V →L[ℝ] F => L d) rfl _).trans
        (tsupport_fderiv_subset ℝ))
  have hint {r s : V → F} (hr : Continuous r) (hs' : Continuous s)
      (hcs : HasCompactSupport s) :
      Integrable (fun x => inner ℝ (r x) (s x)) (volume : Measure V) :=
    (hr.inner hs').integrable_of_hasCompactSupport <| hcs.mono fun x hx => by
      by_contra h
      exact hx (by simp [Function.notMem_support.mp h])
  have hparts := integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (B := innerSL ℝ) (v := d) (f := H) (g := φ)
    (hint hH' hp.continuous hc) (hint hh.continuous hφ' hc')
    (hint hh.continuous hp.continuous hc)
    (fun z _ => hh.differentiable (by simp) z)
    (fun z _ => hp.differentiable (by simp) z)
  change (∫ x, inner ℝ (H x) (fderiv ℝ φ x d)) =
    -(∫ x, inner ℝ (fderiv ℝ H x d) (φ x)) at hparts
  have hl : (∫ x in O, inner ℝ (fderiv ℝ H x d) (φ x)) =
      ∫ x, inner ℝ (fderiv ℝ H x d) (φ x) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport φ from
        fun h => hx (hsub h)), inner_zero_right]
  have hr : (∫ x in O, inner ℝ (H x) (fderiv ℝ φ x d)) =
      ∫ x, inner ℝ (H x) (fderiv ℝ φ x d) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [fderiv_of_notMem_tsupport ℝ (show x ∉ tsupport φ from fun h => hx (hsub h))]
      simp
  change _ = -(∫ x in O, inner ℝ (H x) (fderiv ℝ φ x d))
  rw [hr, hparts, neg_neg, ← hl]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
  rw [hd x hx]

end

theorem the_actual_variable_bilinear_product_rule_passes_to_two_local_strong_first_jet_limits :
  ∀ (O : Set V) (i : Fin 4) (T : V → C →L[ℝ] C →L[ℝ] C),
    let d := EuclideanSpace.single i (1 : ℝ)
    let muO := (volume : Measure V).restrict O
    let dx := fun (f : V → C) (x : V) => fderiv ℝ f x d
    let dT := fun x => fderiv ℝ T x d
    IsOpen O → IsCompact (closure O) →
    ContDiffOn ℝ ∞ T O → ContinuousOn T (closure O) → ContinuousOn dT (closure O) →
    ∀ (f g : ℕ → V → C) (a b p q : ℕ → Lp C 2 muO) (u v du dv : Lp C 2 muO),
    (∀ n, ContDiff ℝ ∞ (f n) ∧ HasCompactSupport (f n) ∧ tsupport (f n) ⊆ O ∧
      ContDiff ℝ ∞ (g n) ∧ HasCompactSupport (g n) ∧ tsupport (g n) ⊆ O ∧
      ((fun x => a n x) =ᵐ[muO] f n) ∧ ((fun x => b n x) =ᵐ[muO] g n) ∧
      ((fun x => p n x) =ᵐ[muO] dx (f n)) ∧ ((fun x => q n x) =ᵐ[muO] dx (g n))) →
    Tendsto a atTop (𝓝 u) → Tendsto b atTop (𝓝 v) →
    Tendsto p atTop (𝓝 du) → Tendsto q atTop (𝓝 dv) →
    ∀ φ : V → C, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
      (∫ x, inner ℝ (dT x (u x) (v x) + T x (du x) (v x) + T x (u x) (dv x)) (φ x) ∂muO) =
        -(∫ x, inner ℝ (T x (u x) (v x)) (dx φ x) ∂muO) := by
  intro O i T d muO dx dT ho hk ht hT hT' f g a b p q u v du dv
    hseq ha hb hp hq φ hφ hc hs
  have hdx : Continuous (dx φ) := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  let J := fun (S : V → C →L[ℝ] C →L[ℝ] C) (ψ : V → C) (r s : Lp C 2 muO) =>
    ∫ x, inner ℝ (S x (r x) (s x)) (ψ x) ∂muO
  let L := fun r s t w : Lp C 2 muO =>
    J dT φ r s + J T φ t s + J T φ r w
  obtain ⟨_, h₀⟩ := row_estimate (F := C) ho hk dT hT' φ hφ.continuous
  obtain ⟨_, h₁⟩ := row_estimate (F := C) ho hk T hT φ hφ.continuous
  have expand (r s t w : Lp C 2 muO) :
      (∫ x, inner ℝ (dT x (r x) (s x) + T x (t x) (s x) + T x (r x) (w x)) (φ x) ∂muO) =
        L r s t w := by
    simp only [inner_add_left]
    unfold L J muO
    rw [← integral_add (h₀ r s).1 (h₁ t s).1]
    exact integral_add ((h₀ r s).1.add (h₁ t s).1) (h₁ r w).1
  have hstep (n : ℕ) : L (a n) (b n) (p n) (q n) = -J T (dx φ) (a n) (b n) := by
    obtain ⟨hf, _, hsf, hg, _, _, ea, eb, ep, eq⟩ := hseq n
    rw [← expand]
    refine Eq.trans ?_ ((smooth_identity (F := C) ho d T ht (f n) (g n) φ hf hsf hg hφ hc hs).trans ?_)
    · apply integral_congr_ae
      filter_upwards [ea, eb, ep, eq] with x hax hbx hpx hqx
      change a n x = f n x at hax
      change b n x = g n x at hbx
      change p n x = dx (f n) x at hpx
      change q n x = dx (g n) x at hqx
      rw [hax, hbx, hpx, hqx]
    · apply congrArg Neg.neg
      unfold J
      apply integral_congr_ae
      filter_upwards [ea, eb] with x hax hbx
      change a n x = f n x at hax
      change b n x = g n x at hbx
      rw [hax, hbx]
  have hleft : Tendsto (fun n => L (a n) (b n) (p n) (q n)) atTop (𝓝 (L u v du dv)) :=
    ((row_limit (F := C) ho hk dT hT' φ hφ.continuous ha hb).add
      (row_limit (F := C) ho hk T hT φ hφ.continuous hp hb)).add
      (row_limit (F := C) ho hk T hT φ hφ.continuous ha hq)
  have hright : Tendsto (fun n => -J T (dx φ) (a n) (b n)) atTop (𝓝 (-J T (dx φ) u v)) :=
    (row_limit (F := C) ho hk T hT (dx φ) hdx ha hb).neg
  rw [expand]
  exact tendsto_nhds_unique (Tendsto.congr hstep hleft) hright

end KnotHolonomy.ProofExecution20261113.OriginalSmoothBilinearRowsPassThroughTwoStrongPhysicalFirstJetLimits
