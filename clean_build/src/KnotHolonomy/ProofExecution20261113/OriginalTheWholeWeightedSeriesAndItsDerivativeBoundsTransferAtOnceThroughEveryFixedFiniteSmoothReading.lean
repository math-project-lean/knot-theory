import KnotHolonomy.ProofExecution20261113.OriginalSmoothPathAndFrameEvaluationPreservesTheSameHolderAndDifferentiatedBoundsOnCompactParameters

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function
open scoped Topology
set_option maxRecDepth 12000
set_option maxHeartbeats 12500000
open scoped ContDiff
set_option maxHeartbeats 46000000
set_option maxRecDepth 26000
set_option synthInstance.maxSize 4096
open KnotHolonomy.ProofExecution20261113.OriginalSmoothPathAndFrameEvaluationPreservesTheSameHolderAndDifferentiatedBoundsOnCompactParameters
set_option maxRecDepth 65000
set_option synthInstance.maxSize 4800
set_option maxHeartbeats 186000000
set_option synthInstance.maxHeartbeats 1800000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheWholeWeightedSeriesAndItsDerivativeBoundsTransferAtOnceThroughEveryFixedFiniteSmoothReading

section
variable {E F V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ι : Type} [Fintype ι] {p : ℝ} {step : Prop}

private def controlled (p : ℝ) (step : Prop) (Z : Set E) (L : ℝ) (f : E → V) : Prop :=
  (∀ x ∈ Z, ‖f x‖ ≤ L) ∧
  (∀ x ∈ Z, ∀ y ∈ Z, ‖f x - f y‖ ≤ L * dist x y ^ p) ∧
  (step →
    (∀ x ∈ Z, HasFDerivAt f (fderiv ℝ f x) x ∧ ‖fderiv ℝ f x‖ ≤ L) ∧
    ∀ x ∈ Z, ∀ y ∈ Z, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ L * dist x y ^ p)

private theorem scaleOn {Z Y : Set E} {R L M : ℝ} {f g : E → V}
    (hf : controlled p step Z L f) (hY : Y ⊆ Z)
    (hR : 0 ≤ R) (hm : R * L ≤ M)
    (he : ∀ x ∈ Y, g =ᶠ[𝓝 x] R • f) :
    controlled p step Y M g := by
  have eq : ∀ x ∈ Y, g x = R • f x := fun x hx => (he x hx).eq_of_nhds
  have inc : ∀ x y : E, R * (L * dist x y ^ p) ≤ M * dist x y ^ p := by
    intro x y
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg dist_nonneg _)
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [eq x hx, norm_smul, Real.norm_of_nonneg hR]
    exact (mul_le_mul_of_nonneg_left (hf.1 x (hY hx)) hR).trans hm
  · intro x hx y hy
    rw [eq x hx, eq y hy, ← smul_sub, norm_smul, Real.norm_of_nonneg hR]
    exact (mul_le_mul_of_nonneg_left (hf.2.1 x (hY hx) y (hY hy)) hR).trans (inc x y)
  intro hs
  obtain ⟨hd, hi⟩ := hf.2.2 hs
  have hg : ∀ x ∈ Y, HasFDerivAt g (R • fderiv ℝ f x) x := fun x hx =>
    ((hd x (hY hx)).1.const_smul R).congr_of_eventuallyEq (he x hx)
  constructor
  · intro x hx
    rw [(hg x hx).fderiv, norm_smul, Real.norm_of_nonneg hR]
    exact ⟨hg x hx, (mul_le_mul_of_nonneg_left (hd x (hY hx)).2 hR).trans hm⟩
  intro x hx y hy
  rw [(hg x hx).fderiv, (hg y hy).fderiv, ← smul_sub, norm_smul, Real.norm_of_nonneg hR]
  exact (mul_le_mul_of_nonneg_left (hi x (hY hx) y (hY hy)) hR).trans (inc x y)

private theorem oneReading [FiniteDimensional ℝ V] {O K : Set E}
    (ho : IsOpen O) (hk : IsCompact K) (hc : Convex ℝ K) (hko : K ⊆ O)
    (Q : E → F) (A : E → V →L[ℝ] V) (hq : ContDiffOn ℝ ∞ Q O)
    (ha : ContDiffOn ℝ ∞ (fun z : E × V => A z.1 z.2) (O ×ˢ Set.univ))
    (hp : 0 < p) (hp1 : p ≤ 1) (step : Prop) :
    ∃ M : ℝ, 0 < M ∧ ∀ (R : ℝ) (f : F → V), 0 ≤ R →
      controlled p step (Q '' K) R f →
      controlled p step (interior K) (R * M) (fun x => A x (f (Q x))) := by
  obtain ⟨M, hM, read⟩ :=
    the_same_compact_graph_read_after_an_arbitrary_smooth_parameter_map_preserves_both_estimates
      O K ho hk hc hko Q (fun z : E × V => A z.1 z.2) hq ha p 1 hp hp1 zero_le_one
  refine ⟨M, hM, ?_⟩
  intro R f hR hf
  let v := R⁻¹ • f
  have hv : controlled p step (Q '' K) 1 v := by
    refine scaleOn hf (Subset.refl _) (inv_nonneg.mpr hR) ?_ (fun _ _ => EventuallyEq.rfl)
    by_cases hz : R = 0
    · simp [hz]
    exact (inv_mul_cancel₀ hz).le
  obtain ⟨hb, hi, hd⟩ := read v hv.1 hv.2.1
  have hw : controlled p step K M (fun x => A x (v (Q x))) := by
    refine ⟨hb, hi, ?_⟩
    intro hs
    obtain ⟨hdv, hiv⟩ := hv.2.2 hs
    obtain ⟨hpt, hinc⟩ := hd hdv hiv
    exact ⟨fun x hx => ⟨(hpt x hx).1, (hpt x hx).2.2⟩, hinc⟩
  refine scaleOn hw interior_subset hR le_rfl ?_
  intro x hx
  filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy
  change A y (f (Q y)) = R • A y (R⁻¹ • f (Q y))
  rw [map_smul, smul_smul]
  by_cases hz : R = 0
  · have hzero := hf.1 (Q y) ⟨y, hy, rfl⟩
    rw [hz, norm_le_zero_iff] at hzero
    simp [hzero]
  rw [mul_inv_cancel₀ hz, one_smul]

private theorem addReadings {Z : Set E} {M : ι → ℝ} {B : ℝ} {f : ι → E → V}
    (hf : ∀ i, controlled p step Z (M i) (f i)) (hle : ∑ i, M i ≤ B) :
    controlled p step Z B (fun x => ∑ i, f i x) := by
  have hinc : ∀ x y : E, (∑ i, M i * dist x y ^ p) ≤ B * dist x y ^ p := by
    intro x y
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg dist_nonneg _)
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => (hf i).1 x hx).trans hle)
  · intro x hx y hy
    rw [← Finset.sum_sub_distrib]
    exact (norm_sum_le _ _).trans
      ((Finset.sum_le_sum fun i _ => (hf i).2.1 x hx y hy).trans (hinc x y))
  intro hs
  have hd : ∀ x ∈ Z, HasFDerivAt (fun y => ∑ i, f i y) (∑ i, fderiv ℝ (f i) x) x := by
    intro x hx
    exact HasFDerivAt.fun_sum (A := f) (A' := fun i => fderiv ℝ (f i) x)
      fun i _ => (((hf i).2.2 hs).1 x hx).1
  constructor
  · intro x hx
    rw [(hd x hx).fderiv]
    exact ⟨hd x hx, (norm_sum_le _ _).trans
      ((Finset.sum_le_sum fun i _ => (((hf i).2.2 hs).1 x hx).2).trans hle)⟩
  intro x hx y hy
  rw [(hd x hx).fderiv, (hd y hy).fderiv, ← Finset.sum_sub_distrib]
  exact (norm_sum_le _ _).trans
    ((Finset.sum_le_sum fun i _ => ((hf i).2.2 hs).2 x hx y hy).trans (hinc x y))

end

theorem a_smooth_finite_change_of_each_local_observation_preserves_the_summable_first_derivative_budget_and_the_actual_value :
  ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type} [Fintype ι],
    ∀ (O K : Set E), IsOpen O → IsCompact K → Convex ℝ K → K ⊆ O →
    ∀ (Q : E → F) (A : ι → E → V →L[ℝ] V),
      ContDiffOn ℝ ∞ Q O →
      (∀ i, ContDiffOn ℝ ∞ (fun z : E × V => A i z.1 z.2) (O ×ˢ Set.univ)) →
    ∀ (p : ℝ) (nextStep : Prop), 0 < p → p ≤ 1 →
    let control := fun {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
      (Z : Set T) (L : ℝ) (f : T → V) =>
      (∀ x ∈ Z, ‖f x‖ ≤ L) ∧
      (∀ x ∈ Z, ∀ y ∈ Z, ‖f x - f y‖ ≤ L * dist x y ^ p) ∧
      (nextStep →
        (∀ x ∈ Z, HasFDerivAt f (fderiv ℝ f x) x ∧ ‖fderiv ℝ f x‖ ≤ L) ∧
        ∀ x ∈ Z, ∀ y ∈ Z, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ L * dist x y ^ p)
    ∀ (c : ℕ → ℝ) (f : ι → ℕ → ℕ → F → V) (D : ι → ℕ → ℝ) (B : ι → ℝ),
      let J := Q '' K
      let totals := fun i n x => ∑' h, c h • f i n h x
      let u := fun n h x => ∑ i, A i x (f i n h (Q x))
      let L := fun n x => ∑ i, A i x (totals i n (Q x))
      (∀ i, 0 < B i ∧ (∀ h, 0 ≤ D i h) ∧ Summable (fun h => ‖c h‖ * D i h) ∧
        (∀ n h, control J (D i h) (f i n h)) ∧ ∀ n, control J (B i) (totals i n)) →
      ∃ (D' : ℕ → ℝ) (B' : ℝ),
        0 < B' ∧ (∀ h, 0 ≤ D' h) ∧ Summable (fun h => ‖c h‖ * D' h) ∧
        (∀ n h, control (interior K) (D' h) (u n h)) ∧
        (∀ n, control (interior K) B' (L n)) ∧
        ∀ n x, x ∈ K → HasSum (fun h => c h • u n h x) (L n x) := by
  intro E F _ _ _ _ V _ _ _ ι _ O K ho hk hc hko Q A hq ha p step hp hp1 control c f D B J totals u L H
  choose M hM read using fun i => oneReading ho hk hc hko Q (A i) hq (ha i) hp hp1 step
  let D' := fun h => ∑ i, D i h * M i
  let B' := (∑ i, B i * M i) + 1
  have htotal : 0 ≤ ∑ i, B i * M i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (H i).1.le (hM i).le
  refine ⟨D', B', add_pos_of_nonneg_of_pos htotal zero_lt_one, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    exact Finset.sum_nonneg fun i _ => mul_nonneg ((H i).2.1 h) (hM i).le
  · have hs : Summable (fun h => ∑ i, ‖c h‖ * D i h * M i) :=
      summable_sum (f := fun i h => ‖c h‖ * D i h * M i)
        fun i _ => (H i).2.2.1.mul_right (M i)
    simpa only [D', Finset.mul_sum, mul_assoc] using hs
  · intro n h
    exact addReadings (f := fun i x => A i x (f i n h (Q x)))
      (M := fun i => D i h * M i) (p := p) (step := step)
      (fun i => read i _ _ ((H i).2.1 h) ((H i).2.2.2.1 n h)) le_rfl
  · intro n
    exact addReadings (f := fun i x => A i x (totals i n (Q x)))
      (M := fun i => B i * M i) (p := p) (step := step)
      (fun i => read i _ _ (H i).1.le ((H i).2.2.2.2 n)) (le_add_of_nonneg_right zero_le_one)
  intro n x hx
  let : CompleteSpace V := FiniteDimensional.complete ℝ V
  have hs : ∀ i, HasSum (fun h => c h • A i x (f i n h (Q x))) (A i x (totals i n (Q x))) := by
    intro i
    have ht : Summable (fun h => c h • f i n h (Q x)) := by
      refine .of_norm_bounded (H i).2.2.1 ?_
      intro h
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (((H i).2.2.2.1 n h).1 (Q x) ⟨x, hx, rfl⟩) (norm_nonneg _)
    simpa only [map_smul, totals] using (A i x).hasSum ht.hasSum
  simpa only [u, L, Finset.smul_sum] using
    (hasSum_sum (s := Finset.univ) (f := fun i h => c h • A i x (f i n h (Q x)))
      (a := fun i => A i x (totals i n (Q x))) fun i _ => hs i)

end KnotHolonomy.ProofExecution20261113.OriginalTheWholeWeightedSeriesAndItsDerivativeBoundsTransferAtOnceThroughEveryFixedFiniteSmoothReading
