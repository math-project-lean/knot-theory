import KnotHolonomy.ProofExecution20261113.OriginalASDParametrixGlobalGluing
import KnotHolonomy.ProofExecution20261113.OriginalFullAxisOverlapRellich
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedCarrierEquivalences
import KnotHolonomy.ProofExecution20261113.OriginalASDCutoffCommutatorRealization
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.SpecificLimits.Normed

noncomputable section
open MeasureTheory Set Filter Function
open scoped ENNReal NNReal Topology BigOperators InnerProductSpace
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

namespace KnotHolonomy.ProofExecution20261113.OriginalASDNativeCompactModelDefect

universe u v w z

def native_asd_unfrozen_tail_and_stationary_hessian_difference_is_exact_compactExpected : Prop :=
  ∀ (H X : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup X] [NormedSpace ℝ X],
  let Y := Lp H 2 (volume : Measure ℝ)
  ∀ (J : X →L[ℝ] Y),
    (∀ R : ℝ, 0 < R → ∃ JR : X →L[ℝ] Y,
      IsCompactOperator (JR : X → Y) ∧ ∀ x : X, (fun r : ℝ => JR x r) =ᵐ[volume]
        (Set.Icc (-R) R).indicator (fun r => J x r)) →
    ∀ (h : ℝ → ℝ) (B : ℝ → H →L[ℝ] H), Measurable h →
    (∀ r, 0 ≤ h r ∧ h r ≤ 1) → AEStronglyMeasurable B (volume : Measure ℝ) →
    ∀ (CB : ℝ), 0 ≤ CB → (∀ r : ℝ, ‖B r‖ ≤ CB) →
    Tendsto (fun r => ‖B r‖) atTop (𝓝 (0 : ℝ)) →
    Tendsto (fun r => ‖B r‖) atBot (𝓝 (0 : ℝ)) →
    ∀ (A : Type v) [NormedAddCommGroup A] (aR aC : A) (a : ℝ → A)
      (DZ : A → H →L[ℝ] H),
      AEStronglyMeasurable (fun r => DZ (a r)) (volume : Measure ℝ) →
      DZ aR = 0 → DZ aC = 0 →
      Tendsto a atTop (𝓝 aR) → Tendsto a atBot (𝓝 aC) →
      ∀ C₀ C₁ : ℝ, 0 ≤ C₀ → 0 ≤ C₁ →
      (∀ r : ℝ, ‖DZ (a r)‖ ≤ C₀) →
      LipschitzWith (Real.toNNReal C₁) DZ →
      let Z := fun (r : ℝ) => ((1 - h r) • B r) + DZ (a r)
      ∃ (CZ : X →L[ℝ] Y) (CZ_R : ℕ → X →L[ℝ] Y),
        (∀ u : X, (fun r : ℝ => CZ u r) =ᵐ[volume] fun r => Z r (J u r)) ∧
        (∀ R : ℕ, ∀ u : X, (fun r : ℝ => CZ_R R u r) =ᵐ[volume]
          (Set.Icc (-(R + 1 : ℝ)) (R + 1 : ℝ)).indicator (fun r => Z r (J u r))) ∧
        (∀ R : ℕ, IsCompactOperator (CZ_R R : X → Y)) ∧
        (∀ ε > 0, ∃ R₀ : ℕ, ∀ R ≥ R₀, ‖CZ - CZ_R R‖ ≤ ε) ∧
        IsCompactOperator (CZ : X → Y)

def native_weighted_moving_base_body_hessian_has_actual_bounded_localized_extensionExpected : Prop :=
  ∀ (M : Type u) [MeasurableSpace M] (μ : Measure M) [SigmaFinite μ],
  ∀ (F : Type v) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F],
    let L := Lp F 2 μ
    ∀ (K B : Set M), MeasurableSet K → MeasurableSet B →
    ∀ (φ : M → ℝ), Measurable φ → (∀ x, 0 < φ x) →
    ∀ (d e : ℝ), 0 < d → 0 < e →
      (∀ x ∈ B, d ≤ φ x) → (∀ x ∈ K, φ x ≤ e) →
    ∀ (T : Type w) [MeasurableSpace T] (ν : Measure T) [IsFiniteMeasure ν],
    ∀ (f : T → M → M) (B₀ : T → M → F →L[ℝ] F),
      (∀ t, Measurable (f t)) →
      (∀ t x, x ∈ B → f t x ∈ K) →
      ∀ (q b : ℝ), 0 ≤ q → 0 ≤ b →
      (∀ t, Measure.map (f t) (μ.restrict B) ≤ ENNReal.ofReal (q ^ 2) • μ.restrict K) →
      (∀ t x, x ∈ B → ‖B₀ t x‖ ≤ b) →
      AEStronglyMeasurable (fun y : T × M => B₀ y.1 y.2) (ν.prod μ) →
      Measurable (fun y : T × M => f y.1 y.2) →
      let U := fun (u : L) (t : T) (x : M) =>
        B.indicator (fun x => ((φ (f t x) / φ x) : ℝ) • B₀ t x (u (f t x))) x
      let Kval := fun (u : L) (x : M) => ∫ t, U u t x ∂ν
      ∃ KΩ : L →L[ℝ] L,
        (∀ u : L, (fun x => KΩ u x) =ᵐ[μ] Kval u) ∧
        ‖KΩ‖ ≤ (ν Set.univ).toReal * q * b * (e / d) ∧
        (∀ u v : L, (∀ᵐ x ∂μ.restrict K, u x = v x) → KΩ u = KΩ v) ∧
        ∀ (X : Type z) [NormedAddCommGroup X] [NormedSpace ℝ X]
          (J JK : X →L[ℝ] L),
          IsCompactOperator (JK : X → L) →
          (∀ u : X, (fun x => JK u x) =ᵐ[μ.restrict K] fun x => J u x) →
          KΩ.comp J = KΩ.comp JK ∧ IsCompactOperator (KΩ.comp J : X → L)

def native_asd_exact_compact_defect_is_stable_under_the_actual_summable_body_familyExpected : Prop :=
  ∀ (X : Type u) (Y : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y],
  ∀ (P₀ CT : X →L[ℝ] Y) (CΩ : ℕ → X →L[ℝ] Y), IsCompactOperator (CT : X → Y) →
    (∀ n, IsCompactOperator (CΩ n : X → Y)) →
    ∀ bound : ℕ → ℝ, (∀ n, 0 ≤ bound n ∧ ‖CΩ n‖ ≤ bound n) → Summable bound →
    let C := CT + ∑' n, CΩ n
    let P := P₀ + C
    Summable CΩ ∧
    (∀ u : X, P u - P₀ u = CT u + ∑' n, CΩ n u) ∧
    IsCompactOperator (C : X → Y) ∧ IsCompactOperator ((P - P₀ : X →L[ℝ] Y) : X → Y) ∧
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ‖C - (CT + ∑ n ∈ Finset.range N, CΩ n)‖ ≤ ε

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  IO.FS.withFile "AGY19_BOUNDARIES.log" .append fun out => do
    out.putStrLn s!"AGY19:{stage}:NOT_PASS {stamp}"
    out.flush

run_cmd recordBoundary "SUM_BEGIN"

theorem native_asd_exact_compact_defect_is_stable_under_the_actual_summable_body_family :
    native_asd_exact_compact_defect_is_stable_under_the_actual_summable_body_familyExpected.{u,v} := by
  intro X Y _ _ _ _ _ P₀ CT CΩ hCT hCΩ bound hb hsum
  dsimp only
  have hs : Summable CΩ := hsum.of_norm_bounded (fun n => (hb n).2)
  have ht := hs.hasSum.tendsto_sum_nat
  have hc : IsCompactOperator ((∑' n, CΩ n : X →L[ℝ] Y) : X → Y) := by
    apply isCompactOperator_of_tendsto ht
    exact Eventually.of_forall fun N =>
      (compactOperator (RingHom.id ℝ) X Y).sum_mem fun n _ => hCΩ n
  refine ⟨hs, ?_, hCT.add hc, ?_, ?_⟩
  · intro u
    have heval := (ContinuousLinearMap.apply ℝ Y u).hasSum hs.hasSum
    simpa only [add_apply, add_sub_cancel_left, ContinuousLinearMap.apply_apply] using
      congrArg (fun y => CT u + y) heval.tsum_eq.symm
  · rw [add_sub_cancel_left]
    exact hCT.add hc
  · intro ε hε
    have he := (Metric.tendsto_atTop.mp ((tendsto_const_nhds (x := CT)).add ht)) ε hε
    obtain ⟨N₀, hN₀⟩ := he
    refine ⟨N₀, fun N hN => ?_⟩
    simpa only [dist_eq_norm, norm_sub_rev] using (hN₀ N hN).le

run_cmd recordBoundary "SUM_END"

private theorem bounded_operator_multiplier {E H : Type*} [MeasurableSpace E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (μ : Measure E) (Q : E → H →L[ℝ] H) (hQ : AEStronglyMeasurable Q μ)
    (M : ℝ) (hM : 0 ≤ M) (hb : ∀ x, ‖Q x‖ ≤ M) :
    ∃ R : Lp H 2 μ →L[ℝ] Lp H 2 μ, ‖R‖ ≤ M ∧
      ∀ u, (fun x => R u x) =ᵐ[μ] fun x => Q x (u x) := by
  have hm (u : Lp H 2 μ) : MemLp (fun x => Q x (u x)) 2 μ :=
    (Lp.memLp u).of_le_mul
      ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := H) (F := H)).continuous.comp_aestronglyMeasurable
        (hQ.prodMk (Lp.aestronglyMeasurable u)))
      (Eventually.of_forall fun x => ((Q x).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)))
  let m : Lp H 2 μ → Lp H 2 μ := fun u => (hm u).toLp _
  have hv (u : Lp H 2 μ) : (fun x => m u x) =ᵐ[μ] fun x => Q x (u x) := (hm u).coeFn_toLp
  let q : Lp H 2 μ →ₗ[ℝ] Lp H 2 μ := {
    toFun := m
    map_add' := by
      intro u v
      apply Lp.ext
      filter_upwards [hv (u+v), hv u, hv v, Lp.coeFn_add u v, Lp.coeFn_add (m u) (m v)]
        with x h1 h2 h3 h4 h5
      change m (u+v) x = (m u + m v) x
      simp only [Pi.add_apply] at h4 h5
      rw [h1, h5, h4, map_add, h2, h3]
    map_smul' := by
      intro c u
      apply Lp.ext
      filter_upwards [hv (c • u), hv u, Lp.coeFn_smul c u, Lp.coeFn_smul c (m u)]
        with x h1 h2 h3 h4
      change m (c • u) x = (c • m u) x
      simp only [Pi.smul_apply] at h3 h4
      rw [h1, h4, h3, map_smul, h2] }
  have hnorm (u : Lp H 2 μ) : ‖q u‖ ≤ M * ‖u‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hv u] with x hx
    rw [show q u x = m u x from rfl, hx]
    exact ((Q x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _))
  exact ⟨q.mkContinuous M hnorm, q.mkContinuous_norm_le hM hnorm, hv⟩

run_cmd recordBoundary "MULTIPLIER_END"

private theorem compact_vanishing_multiplier
    (H X : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (J : X →L[ℝ] Lp H 2 (volume : Measure ℝ))
    (hJ : ∀ R : ℝ, 0 < R → ∃ JR : X →L[ℝ] Lp H 2 (volume : Measure ℝ),
      IsCompactOperator (JR : X → Lp H 2 (volume : Measure ℝ)) ∧
      ∀ x, (fun r => JR x r) =ᵐ[volume] (Icc (-R) R).indicator (fun r => J x r))
    (Z : ℝ → H →L[ℝ] H) (hZ : AEStronglyMeasurable Z (volume : Measure ℝ))
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ r, ‖Z r‖ ≤ M)
    (ht : Tendsto (fun r => ‖Z r‖) atTop (𝓝 (0 : ℝ)))
    (hb : Tendsto (fun r => ‖Z r‖) atBot (𝓝 (0 : ℝ))) :
    ∃ (CZ : X →L[ℝ] Lp H 2 (volume : Measure ℝ))
      (CZR : ℕ → X →L[ℝ] Lp H 2 (volume : Measure ℝ)),
      (∀ u, (fun r => CZ u r) =ᵐ[volume] fun r => Z r (J u r)) ∧
      (∀ R u, (fun r => CZR R u r) =ᵐ[volume]
        (Icc (-(R + 1 : ℝ)) (R + 1 : ℝ)).indicator (fun r => Z r (J u r))) ∧
      (∀ R, IsCompactOperator (CZR R : X → Lp H 2 (volume : Measure ℝ))) ∧
      (∀ ε > 0, ∃ R₀ : ℕ, ∀ R ≥ R₀, ‖CZ - CZR R‖ ≤ ε) ∧
      IsCompactOperator (CZ : X → Lp H 2 (volume : Measure ℝ)) := by
  obtain ⟨Q, hQnorm, hQ⟩ := bounded_operator_multiplier volume Z hZ M hM hbound
  choose JR hJRcompact hJRval using fun n : ℕ => hJ (n + 1) (by positivity)
  let CZ := Q.comp J
  let CZR := fun n => Q.comp (JR n)
  have hval (u : X) : (fun r => CZ u r) =ᵐ[volume] fun r => Z r (J u r) := hQ (J u)
  have hrval (n : ℕ) (u : X) : (fun r => CZR n u r) =ᵐ[volume]
      (Icc (-(n + 1 : ℝ)) (n + 1 : ℝ)).indicator (fun r => Z r (J u r)) := by
    filter_upwards [hQ (JR n u), hJRval n u] with r h1 h2
    change Q (JR n u) r = _
    rw [h1, h2]
    by_cases hr : r ∈ Icc (-(n + 1 : ℝ)) (n + 1 : ℝ)
    · rw [indicator_of_mem hr, indicator_of_mem hr]
    · rw [indicator_of_notMem hr, indicator_of_notMem hr, map_zero]
  have hcompact (n : ℕ) : IsCompactOperator (CZR n : X → Lp H 2 (volume : Measure ℝ)) :=
    (hJRcompact n).clm_comp Q
  have happrox : ∀ ε > 0, ∃ R₀ : ℕ, ∀ R ≥ R₀, ‖CZ - CZR R‖ ≤ ε := by
    intro ε hε
    let δ := ε / (‖J‖ + 1)
    have hδ : 0 < δ := div_pos hε (by positivity)
    obtain ⟨A, hA⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hδ))
    obtain ⟨B, hB⟩ := eventually_atBot.mp (hb.eventually (gt_mem_nhds hδ))
    obtain ⟨N, hN⟩ := exists_nat_ge (max A (-B))
    refine ⟨N, fun n hn => ?_⟩
    have htail : ∀ r ∉ Icc (-(n + 1 : ℝ)) (n + 1 : ℝ), ‖Z r‖ ≤ δ := by
      intro r hr
      have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
      have hAn : A ≤ (n : ℝ) := (le_max_left A (-B)).trans (hN.trans hNn)
      have hBn : -B ≤ (n : ℝ) := (le_max_right A (-B)).trans (hN.trans hNn)
      by_cases ha : r ≤ (n + 1 : ℝ)
      · exact (hB r (by simp only [mem_Icc, not_and_or, not_le] at hr; grind)).le
      · exact (hA r (by linarith)).le
    have hop : ‖CZ - CZR n‖ ≤ δ * ‖J‖ := by
      apply (CZ - CZR n).opNorm_le_bound (by positivity)
      intro u
      have hpoint : ‖(CZ - CZR n) u‖ ≤ δ * ‖J u‖ := by
        apply Lp.norm_le_mul_norm_of_ae_le_mul
        filter_upwards [hval u, hrval n u, Lp.coeFn_sub (CZ u) (CZR n u)] with r h1 h2 h3
        change ‖(CZ u - CZR n u) r‖ ≤ _
        rw [h3, Pi.sub_apply, h1, h2]
        by_cases hr : r ∈ Icc (-(n + 1 : ℝ)) (n + 1 : ℝ)
        · rw [indicator_of_mem hr, sub_self, norm_zero]
          positivity
        · simp only [indicator_of_notMem hr, sub_zero]
          exact ((Z r).le_opNorm _).trans (mul_le_mul_of_nonneg_right (htail r hr) (norm_nonneg _))
      calc
        ‖(CZ - CZR n) u‖ ≤ δ * ‖J u‖ := hpoint
        _ ≤ δ * (‖J‖ * ‖u‖) := mul_le_mul_of_nonneg_left (J.le_opNorm u) hδ.le
        _ = (δ * ‖J‖) * ‖u‖ := (mul_assoc _ _ _).symm
    refine hop.trans ?_
    change ε / (‖J‖ + 1) * ‖J‖ ≤ ε
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : 0 < ‖J‖ + 1)).mpr
    nlinarith
  have hlim : Tendsto CZR atTop (𝓝 CZ) := by
    apply (Metric.tendsto_atTop (u := CZR) (a := CZ)).2
    intro ε hε
    obtain ⟨N, hN⟩ := happrox (ε / 2) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm (CZR n) CZ, norm_sub_rev (CZR n) CZ]
    exact (hN n hn).trans_lt (by linarith)
  exact ⟨CZ, CZR, hval, hrval, hcompact, happrox,
    isCompactOperator_of_tendsto hlim (Eventually.of_forall hcompact)⟩

run_cmd recordBoundary "TAIL_HELPER_END"

theorem native_asd_unfrozen_tail_and_stationary_hessian_difference_is_exact_compact :
    native_asd_unfrozen_tail_and_stationary_hessian_difference_is_exact_compactExpected.{u,v} := by
  intro H X _ _ _ _ _
  dsimp only
  intro J hJ h B hm hhh hBm CB hCB hB hBt hBb
    A _ aR aC a DZ hDZm hDZR hDZC haR haC C₀ C₁ hC₀ hC₁ hDZ hLip
  let Z := fun r => ((1 - h r) • B r) + DZ (a r)
  have hZ : AEStronglyMeasurable Z (volume : Measure ℝ) :=
    ((aestronglyMeasurable_const.sub hm.aestronglyMeasurable).smul hBm).add hDZm
  have hfactor (r : ℝ) : ‖1 - h r‖ ≤ (1 : ℝ) := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [(hhh r).2])]
    linarith [(hhh r).1]
  have hterm (r : ℝ) : ‖(1 - h r) • B r‖ ≤ ‖B r‖ := by
    rw [norm_smul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hfactor r) (norm_nonneg (B r))
  have hZbound (r : ℝ) : ‖Z r‖ ≤ CB + C₀ :=
    (norm_add_le _ _).trans (add_le_add ((hterm r).trans (hB r)) (hDZ r))
  have htDZ : Tendsto (fun r => ‖DZ (a r)‖) atTop (𝓝 (0 : ℝ)) := by
    simpa only [Function.comp_apply, hDZR, norm_zero] using ((hLip.continuous.tendsto aR).comp haR).norm
  have hbDZ : Tendsto (fun r => ‖DZ (a r)‖) atBot (𝓝 (0 : ℝ)) := by
    simpa only [Function.comp_apply, hDZC, norm_zero] using ((hLip.continuous.tendsto aC).comp haC).norm
  have hnorm (r : ℝ) : ‖Z r‖ ≤ ‖B r‖ + ‖DZ (a r)‖ :=
    (norm_add_le _ _).trans (add_le_add (hterm r) le_rfl)
  have htZ : Tendsto (fun r => ‖Z r‖) atTop (𝓝 (0 : ℝ)) :=
    squeeze_zero (fun r => norm_nonneg _) hnorm (by simpa only [zero_add] using hBt.add htDZ)
  have hbZ : Tendsto (fun r => ‖Z r‖) atBot (𝓝 (0 : ℝ)) :=
    squeeze_zero (fun r => norm_nonneg _) hnorm (by simpa only [zero_add] using hBb.add hbDZ)
  exact compact_vanishing_multiplier H X J hJ Z hZ (CB + C₀) (add_nonneg hCB hC₀) hZbound htZ hbZ

run_cmd recordBoundary "TAIL_END"

private theorem integral_enorm_sq_le {T F : Type*} [MeasurableSpace T]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (ν : Measure T) (g : T → F) (hg : AEStronglyMeasurable g ν) :
    ‖∫ t, g t ∂ν‖ₑ ^ 2 ≤ (ν univ) * ∫⁻ t, ‖g t‖ₑ ^ 2 ∂ν := by
  have hh := ENNReal.lintegral_mul_norm_pow_le
    (hg.enorm.pow_const (2 : ℝ)) (aemeasurable_const : AEMeasurable (fun _ : T => (1 : ℝ≥0∞)) ν)
    (p := (1 / 2 : ℝ)) (q := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  have hh' : (∫⁻ t, ‖g t‖ₑ ∂ν) ≤
      (∫⁻ t, ‖g t‖ₑ ^ 2 ∂ν) ^ (1 / 2 : ℝ) * (ν univ) ^ (1 / 2 : ℝ) := by
    have hpow (a : ℝ≥0∞) : (a ^ (2 : ℕ)) ^ (1 / 2 : ℝ) = a := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    simpa only [ENNReal.rpow_two, hpow, ENNReal.one_rpow, mul_one, lintegral_one] using hh
  calc
    ‖∫ t, g t ∂ν‖ₑ ^ 2 ≤ (∫⁻ t, ‖g t‖ₑ ∂ν) ^ 2 :=
      pow_le_pow_left' (enorm_integral_le_lintegral_enorm g) 2
    _ ≤ ((∫⁻ t, ‖g t‖ₑ ^ 2 ∂ν) ^ (1 / 2 : ℝ) * (ν univ) ^ (1 / 2 : ℝ)) ^ 2 :=
      pow_le_pow_left' hh' 2
    _ = (ν univ) * ∫⁻ t, ‖g t‖ₑ ^ 2 ∂ν := by
      rw [mul_pow]
      simp only [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num [mul_comm]

private theorem moving_base_product_map_bound
    {M T : Type*} [MeasurableSpace M] [MeasurableSpace T]
    (μ : Measure M) [SigmaFinite μ] (ν : Measure T) [IsFiniteMeasure ν]
    (K B : Set M) (f : T → M → M) (hf : Measurable (fun y : T × M => f y.1 y.2))
    (q : ℝ) (hdom : ∀ t, Measure.map (f t) (μ.restrict B) ≤
      ENNReal.ofReal (q ^ 2) • μ.restrict K) :
    Measure.map (fun y : T × M => f y.1 y.2) (ν.prod (μ.restrict B)) ≤
      (ν univ * ENNReal.ofReal (q ^ 2)) • μ.restrict K := by
  apply Measure.le_iff.mpr
  intro s hs
  rw [Measure.map_apply hf hs, Measure.prod_apply (hf hs), Measure.smul_apply, smul_eq_mul]
  calc
    (∫⁻ t, μ.restrict B (Prod.mk t ⁻¹' ((fun y : T × M => f y.1 y.2) ⁻¹' s)) ∂ν)
        ≤ ∫⁻ t, ENNReal.ofReal (q ^ 2) * μ.restrict K s ∂ν := by
          apply lintegral_mono
          intro t
          have hft : Measurable (f t) := hf.comp measurable_prodMk_left
          have hh := hdom t s
          rw [Measure.map_apply hft hs, Measure.smul_apply, smul_eq_mul] at hh
          exact hh
    _ = (ν univ * ENNReal.ofReal (q ^ 2)) * μ.restrict K s := by
      simp only [lintegral_const]
      ac_rfl

run_cmd recordBoundary "BODY_MEASURE_HELPERS_END"

private theorem l2_enorm_sq {E F : Type*} [MeasurableSpace E]
    [NormedAddCommGroup F] (μ : Measure E) (g : E → F) (hg : AEStronglyMeasurable g μ) :
    eLpNorm g 2 μ ^ 2 = ∫⁻ x, ‖g x‖ₑ ^ 2 ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hg]
  norm_num only [ENNReal.toReal_ofNat]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

private theorem moving_base_product_estimate
    {M T F : Type*} [MeasurableSpace M] [MeasurableSpace T]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (μ : Measure M) [SigmaFinite μ] (ν : Measure T) [IsFiniteMeasure ν]
    (K B : Set M) (hB : MeasurableSet B)
    (φ : M → ℝ) (hφ : Measurable φ) (hφpos : ∀ x, 0 < φ x)
    (d e : ℝ) (hd : 0 < d) (he : 0 < e)
    (hdB : ∀ x ∈ B, d ≤ φ x) (heK : ∀ x ∈ K, φ x ≤ e)
    (f : T → M → M) (B₀ : T → M → F →L[ℝ] F)
    (hfK : ∀ t x, x ∈ B → f t x ∈ K)
    (q b : ℝ) (_hq : 0 ≤ q) (hb : 0 ≤ b)
    (hdom : ∀ t, Measure.map (f t) (μ.restrict B) ≤ ENNReal.ofReal (q ^ 2) • μ.restrict K)
    (hB₀ : ∀ t x, x ∈ B → ‖B₀ t x‖ ≤ b)
    (hB₀m : AEStronglyMeasurable (fun y : T × M => B₀ y.1 y.2) (ν.prod μ))
    (hfm : Measurable (fun y : T × M => f y.1 y.2)) (u : Lp F 2 μ) :
    let U := fun y : T × M => B.indicator
      (fun x => (φ (f y.1 x) / φ x) • B₀ y.1 x (u (f y.1 x))) y.2
    AEStronglyMeasurable U (ν.prod μ) ∧
      (∫⁻ y, ‖U y‖ₑ ^ 2 ∂ν.prod μ) ≤
        ν univ * ENNReal.ofReal (q ^ 2) * ENNReal.ofReal (b * (e / d)) ^ 2 * ‖u‖ₑ ^ 2 := by
  dsimp only
  let m := ν.prod (μ.restrict B)
  let S : Set (T × M) := Prod.snd ⁻¹' B
  have hS : MeasurableSet S := hB.preimage measurable_snd
  have hm : m = (ν.prod μ).restrict S := by
    simpa only [Measure.restrict_univ, univ_prod] using (Measure.prod_restrict (μ := ν) (ν := μ) univ B)
  have hmap := moving_base_product_map_bound μ ν K B f hfm q hdom
  have hmapLp : MemLp u 2 (Measure.map (fun y : T × M => f y.1 y.2) m) :=
    ((Lp.memLp u).restrict K).of_measure_le_smul
      (ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top) hmap
  have hum : AEStronglyMeasurable (fun y : T × M => u (f y.1 y.2)) m :=
    (hmapLp.comp_of_map hfm.aemeasurable).aestronglyMeasurable
  have hratio : Measurable (fun y : T × M => φ (f y.1 y.2) / φ y.2) :=
    (hφ.comp hfm).div (hφ.comp measurable_snd)
  have hB₀mr : AEStronglyMeasurable (fun y : T × M => B₀ y.1 y.2) m := by
    rw [hm]
    exact hB₀m.restrict
  have hU : AEStronglyMeasurable (fun y : T × M => S.indicator
      (fun y => (φ (f y.1 y.2) / φ y.2) • B₀ y.1 y.2 (u (f y.1 y.2))) y) (ν.prod μ) := by
    apply (aestronglyMeasurable_indicator_iff hS).mpr
    rw [← hm]
    exact hratio.aestronglyMeasurable.smul
      ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := F) (F := F)).continuous.comp_aestronglyMeasurable
        (hB₀mr.prodMk hum))
  have huId : (fun y : T × M => S.indicator
      (fun y => (φ (f y.1 y.2) / φ y.2) • B₀ y.1 y.2 (u (f y.1 y.2))) y) =
      (fun y : T × M => B.indicator
        (fun x => (φ (f y.1 x) / φ x) • B₀ y.1 x (u (f y.1 x))) y.2) := by
    funext y
    by_cases hy : y.2 ∈ B <;> simp only [indicator, S, mem_preimage, hy, ite_true, ite_false]
  refine ⟨huId ▸ hU, ?_⟩
  have hid (y : T × M) := congrFun huId y
  simp_rw [← hid]
  have hratioBound (t : T) (x : M) (hx : x ∈ B) : |φ (f t x) / φ x| ≤ e / d := by
    rw [abs_of_pos (div_pos (hφpos _) (hφpos _))]
    exact (div_le_div_of_nonneg_right (heK _ (hfK t x hx)) (hφpos x).le).trans
      (div_le_div_of_nonneg_left he.le hd (hdB x hx))
  have hpoint (y : T × M) (hy : y ∈ S) :
      ‖(φ (f y.1 y.2) / φ y.2) • B₀ y.1 y.2 (u (f y.1 y.2))‖ₑ ≤
        ENNReal.ofReal (b * (e / d)) * ‖u (f y.1 y.2)‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (mul_nonneg hb (div_nonneg he.le hd.le))]
    apply ENNReal.ofReal_le_ofReal
    change ‖(φ (f y.1 y.2) / φ y.2) • B₀ y.1 y.2 (u (f y.1 y.2))‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ (e / d) * (b * ‖u (f y.1 y.2)‖) :=
        mul_le_mul (hratioBound y.1 y.2 hy)
          (((B₀ y.1 y.2).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (hB₀ y.1 y.2 hy) (norm_nonneg _)))
          (norm_nonneg _) (by positivity)
      _ = _ := by ring
  calc
    (∫⁻ y, ‖S.indicator (fun y => (φ (f y.1 y.2) / φ y.2) •
        B₀ y.1 y.2 (u (f y.1 y.2))) y‖ₑ ^ 2 ∂ν.prod μ)
        = ∫⁻ y in S, ‖(φ (f y.1 y.2) / φ y.2) • B₀ y.1 y.2 (u (f y.1 y.2))‖ₑ ^ 2 ∂ν.prod μ := by
          rw [← lintegral_indicator hS]
          congr 1
          funext y
          by_cases hy : y ∈ S
          · rw [indicator_of_mem hy, indicator_of_mem hy]
          · rw [indicator_of_notMem hy, indicator_of_notMem hy, enorm_zero, zero_pow (by decide : 2 ≠ 0)]
    _ ≤ ∫⁻ y, (ENNReal.ofReal (b * (e / d)) * ‖u (f y.1 y.2)‖ₑ) ^ 2 ∂m := by
      rw [← hm]
      apply lintegral_mono_ae
      filter_upwards [show ∀ᵐ y ∂m, y ∈ S by rw [hm]; exact ae_restrict_mem hS] with y hy
      exact pow_le_pow_left' (hpoint y hy) 2
    _ = ENNReal.ofReal (b * (e / d)) ^ 2 * ∫⁻ y, ‖u (f y.1 y.2)‖ₑ ^ 2 ∂m := by
      simp_rw [mul_pow]
      rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
    _ ≤ ENNReal.ofReal (b * (e / d)) ^ 2 *
        ((ν univ * ENNReal.ofReal (q ^ 2)) * ∫⁻ x, ‖u x‖ₑ ^ 2 ∂μ.restrict K) := by
      apply mul_le_mul_of_nonneg_left _ zero_le
      rw [← lintegral_map' (hmapLp.aestronglyMeasurable.enorm.pow_const 2) hfm.aemeasurable]
      exact (lintegral_mono' hmap le_rfl).trans_eq (lintegral_smul_measure _ _)
    _ ≤ ENNReal.ofReal (b * (e / d)) ^ 2 *
        ((ν univ * ENNReal.ofReal (q ^ 2)) * ∫⁻ x, ‖u x‖ₑ ^ 2 ∂μ) := by
      gcongr
      exact Measure.restrict_le_self
    _ = _ := by
      rw [← l2_enorm_sq μ u (Lp.aestronglyMeasurable u), ← Lp.enorm_def]
      ac_rfl

run_cmd recordBoundary "BODY_PRODUCT_ESTIMATE_END"

private theorem mean_l2_of_product_bound
    {M T F : Type*} [MeasurableSpace M] [MeasurableSpace T]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (μ : Measure M) [SigmaFinite μ] (ν : Measure T) [IsFiniteMeasure ν]
    (U : T × M → F) (hU : AEStronglyMeasurable U (ν.prod μ))
    (A : ℝ≥0∞) (hA : A < ∞) (hbound : (∫⁻ y, ‖U y‖ₑ ^ 2 ∂ν.prod μ) ≤ A) :
    ∃ h : MemLp (fun x => ∫ t, U (t, x) ∂ν) 2 μ,
      ‖h.toLp (fun x => ∫ t, U (t, x) ∂ν)‖ₑ ^ 2 ≤ ν univ * A ∧
      ∀ᵐ x ∂μ, Integrable (fun t => U (t, x)) ν := by
  have hULp : MemLp U 2 (ν.prod μ) := by
    apply (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero ENNReal.ofNat_ne_top hU).mpr
    simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two] using hbound.trans_lt hA
  have hsections : ∀ᵐ x ∂μ, Integrable (fun t => U (t, x)) ν := by
    have hsq := (memLp_two_iff_integrable_sq_norm hU).mp hULp
    filter_upwards [hsq.prod_left_ae, hU.prod_swap.prodMk_left] with x hx hxm
    apply MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    exact (memLp_two_iff_integrable_sq_norm hxm).mpr hx
  have hmeanm : AEStronglyMeasurable (fun x => ∫ t, U (t, x) ∂ν) μ :=
    hU.prod_swap.integral_prod_right'
  have hsquare : (∫⁻ x, ‖∫ t, U (t, x) ∂ν‖ₑ ^ 2 ∂μ) ≤ ν univ * A := by
    calc
      _ ≤ ∫⁻ x, ν univ * ∫⁻ t, ‖U (t, x)‖ₑ ^ 2 ∂ν ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [hU.prod_swap.prodMk_left] with x hx
        exact integral_enorm_sq_le ν _ hx
      _ = ν univ * ∫⁻ y, ‖U y‖ₑ ^ 2 ∂ν.prod μ := by
        rw [lintegral_const_mul' _ _ (measure_ne_top _ _), ← lintegral_prod_symm _ (hU.enorm.pow_const 2)]
      _ ≤ ν univ * A := mul_le_mul_of_nonneg_left hbound zero_le
  have hmean : MemLp (fun x => ∫ t, U (t, x) ∂ν) 2 μ := by
    apply (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero ENNReal.ofNat_ne_top hmeanm).mpr
    simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two] using
      hsquare.trans_lt (ENNReal.mul_lt_top (measure_lt_top _ _) hA)
  refine ⟨hmean, ?_, hsections⟩
  rw [Lp.enorm_toLp, l2_enorm_sq μ _ hmeanm]
  exact hsquare

private theorem moving_base_ae_pullback
    {M T F : Type*} [MeasurableSpace M] [MeasurableSpace T]
    (μ : Measure M) [SigmaFinite μ] (ν : Measure T) [IsFiniteMeasure ν]
    (K B : Set M) (hB : MeasurableSet B)
    (f : T → M → M) (hf : Measurable (fun y : T × M => f y.1 y.2))
    (q : ℝ) (hdom : ∀ t, Measure.map (f t) (μ.restrict B) ≤ ENNReal.ofReal (q ^ 2) • μ.restrict K)
    (u v : M → F) (huv : u =ᵐ[μ.restrict K] v) :
    ∀ᵐ y : T × M ∂ν.prod μ, y.2 ∈ B → u (f y.1 y.2) = v (f y.1 y.2) := by
  have hmap := moving_base_product_map_bound μ ν K B f hf q hdom
  have hac : Measure.map (fun y : T × M => f y.1 y.2) (ν.prod (μ.restrict B)) ≪ μ.restrict K := by
    intro s hs
    apply le_antisymm _ bot_le
    exact (hmap s).trans_eq (by simp [Measure.smul_apply, hs])
  have heq := ae_eq_comp hf.aemeasurable (hac.ae_eq huv)
  have hm : ν.prod (μ.restrict B) = (ν.prod μ).restrict (Prod.snd ⁻¹' B) := by
    simpa only [Measure.restrict_univ, univ_prod] using (Measure.prod_restrict (μ := ν) (ν := μ) univ B)
  rw [hm] at heq
  exact (ae_restrict_iff' (hB.preimage measurable_snd)).mp heq

run_cmd recordBoundary "BODY_MEAN_AND_PULLBACK_END"

theorem native_weighted_moving_base_body_hessian_has_actual_bounded_localized_extension :
    native_weighted_moving_base_body_hessian_has_actual_bounded_localized_extensionExpected.{u,v,w,z} := by
  intro M _ μ _ F _ _ _
  dsimp only
  intro K B hK hB φ hφ hφpos d e hd he hdB heK T _ ν _ f B₀ hft hfK q b hq hb hdom hB₀ hB₀m hfm
  let L := Lp F 2 μ
  let U := fun (u : L) (y : T × M) => B.indicator
    (fun x => (φ (f y.1 x) / φ x) • B₀ y.1 x (u (f y.1 x))) y.2
  let Kv := fun (u : L) (x : M) => ∫ t, U u (t, x) ∂ν
  let C := q * (b * (e / d))
  have hC : 0 ≤ C := mul_nonneg hq (mul_nonneg hb (div_nonneg he.le hd.le))
  have hdata (u : L) := moving_base_product_estimate μ ν K B hB φ hφ hφpos d e hd he hdB heK
    f B₀ hfK q b hq hb hdom hB₀ hB₀m hfm u
  have hmean (u : L) : ∃ hm : MemLp (Kv u) 2 μ,
      ‖hm.toLp (Kv u)‖ₑ ^ 2 ≤ (ν univ * ENNReal.ofReal C * ‖u‖ₑ) ^ 2 ∧
      ∀ᵐ x ∂μ, Integrable (fun t => U u (t, x)) ν := by
    obtain ⟨hm, hn, hi⟩ := mean_l2_of_product_bound μ ν (U u) (hdata u).1 _
      (by finiteness) (hdata u).2
    refine ⟨hm, hn.trans_eq ?_, hi⟩
    dsimp only [C]
    rw [ENNReal.ofReal_mul hq, ENNReal.ofReal_pow hq]
    ring
  choose hm hnormSq hsections using hmean
  let m : L → L := fun u => (hm u).toLp (Kv u)
  have hmval (u : L) : (fun x => m u x) =ᵐ[μ] Kv u := (hm u).coeFn_toLp
  have hnorm (u : L) : ‖m u‖ ≤ (ν univ).toReal * C * ‖u‖ := by
    have hpow (a : ℝ≥0∞) : (a ^ (2 : ℕ)) ^ (1 / 2 : ℝ) = a := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    have hn : ‖m u‖ₑ ≤ ν univ * ENNReal.ofReal C * ‖u‖ₑ := by
      simpa only [hpow] using ENNReal.rpow_le_rpow (hnormSq u) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have ht := ENNReal.toReal_mono (by finiteness) hn
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC, toReal_enorm] using ht
  have hpull (u v : M → F) (huv : u =ᵐ[μ.restrict K] v) :=
    moving_base_ae_pullback μ ν K B hB f hfm q hdom u v huv
  have hUadd (u v : L) : U (u + v) =ᵐ[ν.prod μ] fun y => U u y + U v y := by
    have hh := hpull ((u + v : L) : M → F) (fun x => u x + v x)
      ((Lp.coeFn_add u v).filter_mono (ae_mono Measure.restrict_le_self))
    filter_upwards [hh] with y hy
    dsimp only [U]
    by_cases hyB : y.2 ∈ B
    · simp only [indicator_of_mem hyB, hy hyB, map_add, smul_add]
    · simp only [indicator_of_notMem hyB, add_zero]
  have hUsmul (c : ℝ) (u : L) : U (c • u) =ᵐ[ν.prod μ] fun y => c • U u y := by
    have hh := hpull ((c • u : L) : M → F) (fun x => c • u x)
      ((Lp.coeFn_smul c u).filter_mono (ae_mono Measure.restrict_le_self))
    filter_upwards [hh] with y hy
    dsimp only [U]
    by_cases hyB : y.2 ∈ B
    · rw [indicator_of_mem hyB, indicator_of_mem hyB, hy hyB, map_smul, smul_comm]
    · simp only [indicator_of_notMem hyB, smul_zero]
  have hKvadd (u v : L) : Kv (u + v) =ᵐ[μ] fun x => Kv u x + Kv v x := by
    have hh := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp (hUadd u v))
    filter_upwards [hh, hsections u, hsections v] with x hx hu hv
    change (fun t => U (u + v) (t, x)) =ᵐ[ν] (fun t => U u (t, x) + U v (t, x)) at hx
    change (∫ t, U (u + v) (t, x) ∂ν) = (∫ t, U u (t, x) ∂ν) + ∫ t, U v (t, x) ∂ν
    rw [integral_congr_ae hx, integral_add hu hv]
  have hKvsmul (c : ℝ) (u : L) : Kv (c • u) =ᵐ[μ] fun x => c • Kv u x := by
    have hh := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp (hUsmul c u))
    filter_upwards [hh] with x hx
    change (fun t => U (c • u) (t, x)) =ᵐ[ν] (fun t => c • U u (t, x)) at hx
    change (∫ t, U (c • u) (t, x) ∂ν) = c • ∫ t, U u (t, x) ∂ν
    rw [integral_congr_ae hx, integral_smul]
  let k : L →ₗ[ℝ] L := {
    toFun := m
    map_add' := by
      intro u v
      apply Lp.ext
      filter_upwards [hmval (u + v), hmval u, hmval v, hKvadd u v, Lp.coeFn_add (m u) (m v)]
        with x h1 h2 h3 h4 h5
      change m (u + v) x = (m u + m v) x
      rw [h1, h5, Pi.add_apply, h2, h3, h4]
    map_smul' := by
      intro c u
      apply Lp.ext
      filter_upwards [hmval (c • u), hmval u, hKvsmul c u, Lp.coeFn_smul c (m u)]
        with x h1 h2 h3 h4
      change m (c • u) x = (c • m u) x
      rw [h1, h4, Pi.smul_apply, h2, h3] }
  let KΩ := k.mkContinuous ((ν univ).toReal * C) hnorm
  have hlocal (u v : L) (huv : ∀ᵐ x ∂μ.restrict K, u x = v x) : KΩ u = KΩ v := by
    have hh : U u =ᵐ[ν.prod μ] U v := by
      filter_upwards [hpull u v huv] with y hy
      dsimp only [U]
      by_cases hyB : y.2 ∈ B
      · rw [indicator_of_mem hyB, indicator_of_mem hyB, hy hyB]
      · rw [indicator_of_notMem hyB, indicator_of_notMem hyB]
    have hKv : Kv u =ᵐ[μ] Kv v := by
      filter_upwards [Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp hh)] with x hx
      exact integral_congr_ae hx
    apply Lp.ext
    filter_upwards [hmval u, hmval v, hKv] with x h1 h2 h3
    change m u x = m v x
    rw [h1, h2, h3]
  refine ⟨KΩ, hmval, ?_, hlocal, ?_⟩
  · have hn := k.mkContinuous_norm_le (mul_nonneg ENNReal.toReal_nonneg hC) hnorm
    dsimp only [C] at hn
    simpa only [mul_assoc] using hn
  · intro X _ _ J JK hcompact hJK
    have heq : KΩ.comp J = KΩ.comp JK := by
      apply ContinuousLinearMap.ext
      intro u
      exact hlocal (J u) (JK u) (hJK u).symm
    refine ⟨heq, ?_⟩
    rw [heq]
    exact hcompact.clm_comp KΩ

run_cmd recordBoundary "BODY_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDNativeCompactModelDefect
