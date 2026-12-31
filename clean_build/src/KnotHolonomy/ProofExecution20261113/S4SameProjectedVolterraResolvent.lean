import KnotHolonomy.ProofExecution20261113.S4OriginalVolterraKernelConvolution
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Exp

noncomputable section
open MeasureTheory Set Filter Function KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped Topology NNReal ENNReal BigOperators Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.S4SameProjectedVolterraResolvent


private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B674:{stage}:NOT_PASS {← IO.monoMsNow}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_ba9803539a90_B674_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B674" then
    IO.FS.withFile "B674_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

universe u v

private abbrev timeMeasure (t : ℝ) : Measure ℝ :=
  (volume : Measure ℝ).restrict (Ioo 0 t)

section
variable {X : Type u} [MeasurableSpace X]
variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]

private abbrev kernelPair (H L : ℝ → X × X → E →L[ℂ] E)
    (t : ℝ) (w : X × X) (p : ℝ × X) : E →L[ℂ] E :=
  (H (t-p.1) (w.1,p.2)).comp (L p.1 (p.2,w.2))

private abbrev kernelJoin (μ : Measure X) (H L : ℝ → X × X → E →L[ℂ] E)
    (t : ℝ) (w : X × X) : E →L[ℂ] E :=
  ∫ s, ∫ z, kernelPair H L t w (s,z) ∂μ ∂(timeMeasure t)

private abbrev endpointProjected (P : X → E →L[ℂ] E) (H : ℝ → X × X → E →L[ℂ] E) : Prop :=
  ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ w : X × X,
    (P w.1).comp (H t w) = H t w ∧ (H t w).comp (P w.2) = H t w

private abbrev leftAction (A : E →L[ℂ] E) : (E →L[ℂ] E) →L[ℝ] (E →L[ℂ] E) :=
  (ContinuousLinearMap.compL ℂ E E E A).restrictScalars ℝ

private abbrev rightAction (A : E →L[ℂ] E) : (E →L[ℂ] E) →L[ℝ] (E →L[ℂ] E) :=
  ((ContinuousLinearMap.compL ℂ E E E).flip A).restrictScalars ℝ

private theorem projected_kernelJoin [CompleteSpace E]
    (μ : Measure X) [IsFiniteMeasure μ] {P : X → E →L[ℂ] E}
    {H L : ℝ → X × X → E →L[ℂ] E}
    (hH : endpointProjected P H) (hL : endpointProjected P L)
    {t : ℝ} (ht : t ≤ 1) (w : X × X)
    (hI : Integrable (kernelPair H L t w) ((timeMeasure t).prod μ)) :
    (P w.1).comp (kernelJoin μ H L t w) = kernelJoin μ H L t w ∧
      (kernelJoin μ H L t w).comp (P w.2) = kernelJoin μ H L t w := by
  let ν := (timeMeasure t).prod μ
  let G := kernelPair H L t w
  have hs : ∀ᵐ p : ℝ × X ∂ν, p.1 ∈ Ioo 0 t :=
    (Measure.quasiMeasurePreserving_fst (μ := timeMeasure t) (ν := μ)).ae
      (self_mem_ae_restrict measurableSet_Ioo)
  have hTimes {s : ℝ} (hs' : s ∈ Ioo 0 t) :
      0 < t-s ∧ t-s ≤ 1 ∧ 0 < s ∧ s ≤ 1 :=
    ⟨sub_pos.mpr hs'.2, (sub_le_self t hs'.1.le).trans ht, hs'.1, hs'.2.le.trans ht⟩
  have hl : (fun p => leftAction (P w.1) (G p)) =ᵐ[ν] G := by
    filter_upwards [hs] with p hp
    obtain ⟨ha, ha₁, _, _⟩ := hTimes hp
    change (P w.1).comp ((H (t-p.1) (w.1,p.2)).comp (L p.1 (p.2,w.2))) =
      (H (t-p.1) (w.1,p.2)).comp (L p.1 (p.2,w.2))
    rw [← ContinuousLinearMap.comp_assoc, (hH (t-p.1) ha ha₁ (w.1,p.2)).1]
  have hr : (fun p => rightAction (P w.2) (G p)) =ᵐ[ν] G := by
    filter_upwards [hs] with p hp
    obtain ⟨_, _, hb, hb₁⟩ := hTimes hp
    change ((H (t-p.1) (w.1,p.2)).comp (L p.1 (p.2,w.2))).comp (P w.2) =
      (H (t-p.1) (w.1,p.2)).comp (L p.1 (p.2,w.2))
    rw [ContinuousLinearMap.comp_assoc, (hL p.1 hb hb₁ (p.2,w.2)).2]
  have hi : (∫ p, G p ∂ν) = kernelJoin μ H L t w := integral_prod G hI
  constructor
  · change leftAction (P w.1) (kernelJoin μ H L t w) = kernelJoin μ H L t w
    rw [← hi, ← (leftAction (P w.1)).integral_comp_comm hI]
    exact integral_congr_ae hl
  · change rightAction (P w.2) (kernelJoin μ H L t w) = kernelJoin μ H L t w
    rw [← hi, ← (rightAction (P w.2)).integral_comp_comm hI]
    exact integral_congr_ae hr
end

run_cmd recordBoundary "ENDPOINT_COMPOSITION_THROUGH_PRODUCT_INTEGRAL"

private abbrev residualSign (q : ℕ) : ℝ := (-1 : ℝ) ^ (q+1)

private theorem norm_residualSign_smul {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (q : ℕ) (x : Y) :
    ‖residualSign q • x‖ = ‖x‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_pow]
  simp

private theorem summable_signed {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (f : ℕ → Y) (hf : Summable fun q => ‖f q‖) :
    Summable (fun q => residualSign q • f q) := by
  apply Summable.of_norm
  simpa only [norm_residualSign_smul] using hf

private theorem fixed_signed_tsum {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (A : Y →L[ℝ] Y) (f : ℕ → Y) (hs : Summable (fun q => ‖f q‖))
    (hA : ∀ q, A (f q) = f q) :
    A (∑' q, residualSign q • f q) = ∑' q, residualSign q • f q := by
  rw [A.map_tsum (summable_signed f hs)]
  simp only [map_smul, hA]

private theorem residual_order {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (f : ℕ → Y) (B vol t : ℝ) (m : ℕ) (hB : 0 ≤ B) (hv : 0 ≤ vol)
    (ht : 0 ≤ t) (ht₁ : t ≤ 1)
    (hf : Summable fun q => ‖f q‖)
    (hb : ∀ q, ‖f q‖ ≤ (B ^ (q+1) * vol ^ q) * t ^ (m+q) / (q.factorial : ℝ)) :
    ‖∑' q, residualSign q • f q‖ ≤ (B * Real.exp (B * vol)) * t ^ m := by
  have hscaled (q : ℕ) : ‖f q‖ ≤ (B * t ^ m) * ((B * vol) ^ q / (q.factorial : ℝ)) := by
    calc
      _ ≤ (B ^ (q+1) * vol ^ q) * t ^ (m+q) / (q.factorial : ℝ) := hb q
      _ = (B * t ^ m) * ((B * vol) ^ q / (q.factorial : ℝ)) * t ^ q := by
        rw [pow_succ, pow_add, mul_pow]
        ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (pow_le_one₀ ht ht₁)
  refine le_of_tendsto' (summable_signed f hf).hasSum.tendsto_sum_nat.norm ?_
  intro l
  calc
    _ ≤ ∑ q ∈ Finset.range l, ‖f q‖ := by
      simpa only [norm_residualSign_smul] using norm_sum_le (Finset.range l) (fun q => residualSign q • f q)
    _ ≤ ∑ q ∈ Finset.range l, (B * t ^ m) * ((B * vol) ^ q / (q.factorial : ℝ)) :=
      Finset.sum_le_sum fun q _ => hscaled q
    _ = (B * t ^ m) * ∑ q ∈ Finset.range l, (B * vol) ^ q / (q.factorial : ℝ) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ (B * t ^ m) * Real.exp (B * vol) :=
      mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (mul_nonneg hB hv) l) (by positivity)
    _ = _ := by ring

run_cmd recordBoundary "SIGNED_SERIES_FIXED_POINTS_AND_NORM_BOUND"

private theorem augment_same_volterra_witness
    {X : Type u} [MeasurableSpace X] {E : Type v}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (μ : Measure X) [IsFiniteMeasure μ] (P : X → E →L[ℂ] E)
    (H R : ℝ → X × X → E →L[ℂ] E) (W : ℕ → ℝ → X × X → E →L[ℂ] E)
    (B vol : ℝ) (m : ℕ) (hB : 0 ≤ B) (hv : 0 ≤ vol)
    (hPH : endpointProjected P H) (hPR : endpointProjected P R)
    (hW0 : W 0 = R)
    (hStep : ∀ q t, 0 < t → t ≤ 1 → ∀ w : X × X,
      Integrable (kernelPair R (W q) t w) ((timeMeasure t).prod μ) ∧
      W (q+1) t w = kernelJoin μ R (W q) t w ∧
      ‖W q t w‖ ≤ (B ^ (q+1) * vol ^ q) * t ^ (m+q) / (q.factorial : ℝ)) :
    let S := fun (t : ℝ) (w : X × X) => ∑' q : ℕ, residualSign q • W q t w;
    ∀ (K : ℝ → X × X → E →L[ℂ] E),
      (∀ t, 0 < t → t ≤ 1 → ∀ w : X × X,
        Summable (fun q : ℕ => ‖W q t w‖) ∧
        Integrable (kernelPair H S t w) ((timeMeasure t).prod μ) ∧
        K t w = H t w + kernelJoin μ H S t w) →
      (∀ q : ℕ, endpointProjected P (W q)) ∧ endpointProjected P S ∧ endpointProjected P K ∧
      (∀ t, 0 < t → t ≤ 1 → ∀ w : X × X, ‖S t w‖ ≤ (B * Real.exp (B * vol)) * t ^ m) := by
  intro S K hLast
  have hProjW : ∀ q, endpointProjected P (W q) := by
    intro q
    induction q with
    | zero => simpa only [hW0] using hPR
    | succ q ih =>
      intro t ht ht₁ w
      obtain ⟨hi, heq, _⟩ := hStep q t ht ht₁ w
      rw [heq]
      exact projected_kernelJoin μ hPR ih ht₁ w hi
  have hProjS : endpointProjected P S := by
    intro t ht ht₁ w
    have hs := (hLast t ht ht₁ w).1
    exact ⟨fixed_signed_tsum (leftAction (P w.1)) (fun q => W q t w) hs
      (fun q => (hProjW q t ht ht₁ w).1),
      fixed_signed_tsum (rightAction (P w.2)) (fun q => W q t w) hs
        (fun q => (hProjW q t ht ht₁ w).2)⟩
  have hProjK : endpointProjected P K := by
    intro t ht ht₁ w
    obtain ⟨_, hi, hk⟩ := hLast t ht ht₁ w
    have hJoin := projected_kernelJoin μ hPH hProjS ht₁ w hi
    have hH := hPH t ht ht₁ w
    rw [hk]
    constructor
    · exact ((leftAction (P w.1)).map_add _ _).trans
        (congrArg₂ (· + ·) hH.1 hJoin.1)
    · exact ((rightAction (P w.2)).map_add _ _).trans
        (congrArg₂ (· + ·) hH.2 hJoin.2)
  refine ⟨hProjW, hProjS, hProjK, fun t ht ht₁ w => ?_⟩
  exact residual_order (fun q => W q t w) B vol t m hB hv ht.le ht₁
    (hLast t ht ht₁ w).1 (fun q => (hStep q t ht ht₁ w).2.2)

run_cmd recordBoundary "PROJECTIONS_FOR_ONE_FIXED_RESOLVENT"

theorem the_same_round_volterra_resolvent_preserves_both_original_projections_and_residual_order :
    letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace
    letI : BorelSpace S4 := S4RoundVolume.borelSpace
    let μ := S4RoundVolume.roundVolume;
    letI : IsFiniteMeasure μ := S4OutwardRoundVolumeMeasure.roundVolume_finite_open_positive.1
    let V := {z : ℝ × (S4 × S4) | 0 < z.1 ∧ z.1 ≤ 1};
    let mt := fun t : ℝ => (volume : Measure ℝ).restrict (Ioo (0 : ℝ) t);
    let vol := max 1 (μ.real (Set.univ : Set S4));
    ∀ n m : ℕ,
    let F := EuclideanSpace ℂ (Fin (n+n));
    let M := F →L[ℂ] F;
    let Ker := ℝ → S4 × S4 → M;
    let pair := fun (K L : Ker) (t : ℝ) (w : S4 × S4) (p : ℝ × S4) =>
      (K (t - p.1) (w.1,p.2)).comp (L p.1 (p.2,w.2));
    let join := fun (K L : Ker) (t : ℝ) (w : S4 × S4) =>
      ∫ s, ∫ z : S4, pair K L t w (s,z) ∂μ ∂(mt t);
    let joint := fun (K : Ker) => ContinuousOn (fun p : ℝ × (S4 × S4) => K p.1 p.2) V;
    let projected := fun (P : S4 → M) (K : Ker) =>
      ∀ (t : ℝ), 0 < t → t ≤ 1 → ∀ w : S4 × S4,
        (P w.1).comp (K t w) = K t w ∧ (K t w).comp (P w.2) = K t w
    ∀ (P : S4 → M) (H R : Ker) (A B : ℝ), 0 ≤ A → 0 ≤ B → joint H → joint R →
      projected P H → projected P R →
      (∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x : S4,
        (∫ y : S4, ‖H t (x,y)‖ ∂μ) ≤ A) →
      (∀ t : ℝ, 0 < t → t ≤ 1 → ∀ w : S4 × S4, ‖R t w‖ ≤ B * t ^ m) →
    ∃ (W : ℕ → Ker), W 0 = R ∧
      (∀ q : ℕ, joint (W q)) ∧
      (∀ (q : ℕ) (t : ℝ), 0 < t → t ≤ 1 → ∀ w : S4 × S4,
        Integrable (pair R (W q) t w) ((mt t).prod μ) ∧
        Integrable (pair H (W q) t w) ((mt t).prod μ) ∧
        W (q + 1) t w = join R (W q) t w ∧
        ‖W q t w‖ ≤ (B ^ (q + 1) * vol ^ q) * t ^ (m + q) / (q.factorial : ℝ) ∧
        ‖join H (W q) t w‖ ≤ (A * B ^ (q + 1) * vol ^ q) *
          t ^ (m + q + 1) / (q.factorial : ℝ)) ∧
    let sign := fun q : ℕ => (-1 : ℝ) ^ (q + 1);
    let S := fun (t : ℝ) (w : S4 × S4) => ∑' q : ℕ, (sign q) • W q t w;
    let K := fun (t : ℝ) (w : S4 × S4) =>
      H t w + ∑' q : ℕ, (sign q) • join H (W q) t w;
      joint S ∧ joint K ∧
      (∀ q : ℕ, projected P (W q)) ∧ projected P S ∧ projected P K ∧
      (∀ (t : ℝ), 0 < t → t ≤ 1 → ∀ w : S4 × S4,
        ‖S t w‖ ≤ (B * Real.exp (B * vol)) * t ^ m) ∧
      TendstoUniformlyOn (fun l (p : ℝ × (S4 × S4)) =>
        ∑ q ∈ Finset.range l, (sign q) • W q p.1 p.2) (fun p => S p.1 p.2) atTop V ∧
      TendstoUniformlyOn (fun l (p : ℝ × (S4 × S4)) =>
        H p.1 p.2 + ∑ q ∈ Finset.range l, (sign q) • join H (W q) p.1 p.2)
        (fun p => K p.1 p.2) atTop V ∧
      ∀ (t : ℝ), 0 < t → t ≤ 1 → ∀ w : S4 × S4,
        Summable (fun q : ℕ => ‖W q t w‖) ∧
        Summable (fun q : ℕ => ‖join H (W q) t w‖) ∧
        Integrable (pair R S t w) ((mt t).prod μ) ∧
        Integrable (pair H S t w) ((mt t).prod μ) ∧
        R t w + S t w + join R S t w = 0 ∧
        K t w = H t w + join H S t w ∧
        ‖K t w - H t w‖ ≤ (A * B * Real.exp (B * vol)) * t ^ (m + 1) := by
  dsimp only
  intro n m P H R A B hA hB hH hR hPH hPR hHint hRbound
  letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace
  letI : BorelSpace S4 := S4RoundVolume.borelSpace
  let μ := S4RoundVolume.roundVolume
  letI : IsFiniteMeasure μ := S4OutwardRoundVolumeMeasure.roundVolume_finite_open_positive.1
  let vol := max 1 (μ.real (Set.univ : Set S4))
  have hv : 0 ≤ vol := le_trans zero_le_one (le_max_left _ _)
  obtain ⟨W, hW0, hWjoint, hWstep, hSjoint, hKjoint, hSuni, hKuni, hLast⟩ :=
    S4OriginalVolterraKernelConvolution.original_round_residual_has_the_exact_volterra_kernel_resolvent
      n m H R A B hA hB hH hR hHint hRbound
  let K := fun t w => H t w + ∑' q : ℕ, residualSign q • kernelJoin μ H (W q) t w
  obtain ⟨hWproj, hSproj, hKproj, hSbound⟩ :=
    augment_same_volterra_witness μ P H R W B vol m hB hv hPH hPR hW0
      (fun q t ht ht₁ w => by
        obtain ⟨hI, _, heq, hbd, _⟩ := hWstep q t ht ht₁ w
        exact ⟨hI, heq, hbd⟩) K
      (fun t ht ht₁ w => by
        obtain ⟨hSum, _, _, hI, _, hK, _⟩ := hLast t ht ht₁ w
        exact ⟨hSum, hI, hK⟩)
  exact ⟨W, hW0, hWjoint, hWstep, hSjoint, hKjoint, hWproj, hSproj, hKproj,
    hSbound, hSuni, hKuni, hLast⟩

run_cmd recordBoundary "ACTUAL_B669_W_S_K_READY"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4SameProjectedVolterraResolvent
