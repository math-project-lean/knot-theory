import KnotHolonomy.ProofExecution20261113.S4NativeRoundGaussianConvolution
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Exp

noncomputable section
open MeasureTheory Set Filter Function KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped Topology NNReal ENNReal BigOperators Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B669:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_0bf45abe47f0_B669_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B669" then
    IO.FS.withFile "B669_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

namespace KnotHolonomy.ProofExecution20261113.S4OriginalVolterraKernelConvolution

run_cmd recordBoundary "BEGIN"

private def timeBand (X : Type*) : Set (ℝ × (X × X)) :=
  {p | 0 < p.1 ∧ p.1 ≤ 1}

private def timeMeasure (t : ℝ) : Measure ℝ :=
  volume.restrict (Ioo 0 t)

private instance finite_timeMeasure (t : ℝ) : IsFiniteMeasure (timeMeasure t) := by
  rw [timeMeasure, isFiniteMeasure_restrict]
  simp [Real.volume_Ioo]

private theorem pow_le_one_of_time {s : ℝ} (hs : 0 ≤ s) (hs₁ : s ≤ 1) (m : ℕ) :
    s ^ m ≤ 1 := pow_le_one₀ hs hs₁

private theorem integrate_time_bound (f : ℝ → ℝ) (t : ℝ) (ht : 0 < t) (hf : Integrable f (timeMeasure t))
    (C : ℝ) (m : ℕ) (hbound : ∀ s ∈ Ioo (0 : ℝ) t, f s ≤ C * s ^ m) :
    ∫ s, f s ∂(timeMeasure t) ≤ C * (t ^ (m+1) / (m+1 : ℝ)) := by
  have hC : Integrable (fun s : ℝ => C * s ^ m) (timeMeasure t) :=
    ContinuousOn.integrableOn_compact isCompact_Icc (by fun_prop)
      |>.mono_set Ioo_subset_Icc_self
  calc
    _ ≤ ∫ s, C * s ^ m ∂(timeMeasure t) :=
      integral_mono_ae hf hC ((ae_restrict_mem measurableSet_Ioo).mono hbound)
    _ = _ := by
      rw [integral_const_mul]
      congr 1
      rw [timeMeasure, restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le ht.le,
        integral_pow, zero_pow (Nat.succ_ne_zero m), sub_zero]

section KernelCalculus

variable {X M : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [NormedRing M] [NormedAlgebra ℝ M] [CompleteSpace M]

private def interaction (K L : ℝ → X × X → M) (t : ℝ) (w : X × X) (p : ℝ × X) : M :=
  K (t-p.1) (w.1,p.2) * L p.1 (p.2,w.2)

private def convolution (μ : Measure X) (K L : ℝ → X × X → M) (t : ℝ) (w : X × X) : M :=
  ∫ s, ∫ z, interaction K L t w (s,z) ∂μ ∂(timeMeasure t)

omit [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] [NormedAlgebra ℝ M] [CompleteSpace M] in
private theorem continuous_row {K : ℝ → X × X → M}
    (hK : ContinuousOn (fun p : ℝ × (X × X) => K p.1 p.2) (timeBand X))
    {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) (x : X) :
    Continuous (fun z => K t (x,z)) := by
  rw [← continuousOn_univ]
  exact hK.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
    (fun _ _ => ⟨ht,ht₁⟩)

omit [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] [NormedAlgebra ℝ M] [CompleteSpace M] in
private theorem continuous_col {K : ℝ → X × X → M}
    (hK : ContinuousOn (fun p : ℝ × (X × X) => K p.1 p.2) (timeBand X))
    {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) (y : X) :
    Continuous (fun z => K t (z,y)) := by
  rw [← continuousOn_univ]
  exact hK.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousOn
    (fun _ _ => ⟨ht,ht₁⟩)

omit [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] [NormedAlgebra ℝ M] [CompleteSpace M] in
private theorem continuous_interaction {K L : ℝ → X × X → M}
    (hK : ContinuousOn (fun p : ℝ × (X × X) => K p.1 p.2) (timeBand X))
    (hL : ContinuousOn (fun p : ℝ × (X × X) => L p.1 p.2) (timeBand X))
    {t : ℝ} (ht₁ : t ≤ 1) (w : X × X) :
    ContinuousOn (interaction K L t w) (Ioo (0 : ℝ) t ×ˢ (univ : Set X)) := by
  unfold interaction
  have h₁ : Continuous (fun p : ℝ × X => (t-p.1,(w.1,p.2))) := by fun_prop
  have h₂ : Continuous (fun p : ℝ × X => (p.1,(p.2,w.2))) := by fun_prop
  exact (hK.comp h₁.continuousOn
    (fun _ hp => ⟨sub_pos.mpr hp.1.2, (sub_le_self _ hp.1.1.le).trans ht₁⟩)).mul
    (hL.comp h₂.continuousOn (fun _ hp => ⟨hp.1.1, hp.1.2.le.trans ht₁⟩))

omit [CompactSpace X] [NormedAlgebra ℝ M] [CompleteSpace M] in
private theorem measurable_interaction (μ : Measure X) [IsFiniteMeasure μ] {K L : ℝ → X × X → M}
    (hK : ContinuousOn (fun p : ℝ × (X × X) => K p.1 p.2) (timeBand X))
    (hL : ContinuousOn (fun p : ℝ × (X × X) => L p.1 p.2) (timeBand X))
    {t : ℝ} (ht₁ : t ≤ 1) (w : X × X) :
    AEStronglyMeasurable (interaction K L t w) ((timeMeasure t).prod μ) := by
  have h := (continuous_interaction hK hL ht₁ w).aestronglyMeasurable
    (μ := (volume : Measure ℝ).prod μ) (measurableSet_Ioo.prod (MeasurableSet.univ (α := X)))
  rw [← Measure.prod_restrict, Measure.restrict_univ] at h
  exact h

omit [SecondCountableTopology X] [NormedAlgebra ℝ M] [CompleteSpace M] in
private theorem integrate_interaction_row (μ : Measure X) [IsFiniteMeasure μ] {K L : ℝ → X × X → M}
    (hK : ContinuousOn (fun p : ℝ × (X × X) => K p.1 p.2) (timeBand X))
    (hL : ContinuousOn (fun p : ℝ × (X × X) => L p.1 p.2) (timeBand X))
    (A : ℝ) (hA : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x, (∫ z, ‖K t (x,z)‖ ∂μ) ≤ A)
    {t : ℝ} (ht₁ : t ≤ 1) (w : X × X) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) t)
    (b : ℝ) (hb : 0 ≤ b) (hbounded : ∀ z, ‖L s (z,w.2)‖ ≤ b) :
    Integrable (fun z => interaction K L t w (s,z)) μ ∧
      (∫ z, ‖interaction K L t w (s,z)‖ ∂μ) ≤ A * b := by
  have hts : 0 < t-s := sub_pos.mpr hs.2
  have hts₁ : t-s ≤ 1 := (sub_le_self _ hs.1.le).trans ht₁
  have hs₁ : s ≤ 1 := hs.2.le.trans ht₁
  have hrow := continuous_row hK hts hts₁ w.1
  have hcol := continuous_col hL hs.1 hs₁ w.2
  have hInt : Integrable (fun z => interaction K L t w (s,z)) μ :=
    (hrow.mul hcol).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hMaj : Integrable (fun z => ‖K (t-s) (w.1,z)‖ * b) μ :=
    (hrow.norm.mul continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨hInt, ?_⟩
  calc
    _ ≤ ∫ z, ‖K (t-s) (w.1,z)‖ * b ∂μ :=
      integral_mono hInt.norm hMaj (fun z => (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left (hbounded z) (norm_nonneg _)))
    _ = (∫ z, ‖K (t-s) (w.1,z)‖ ∂μ) * b := integral_mul_const _ _
    _ ≤ A * b := mul_le_mul_of_nonneg_right (hA (t-s) hts hts₁ w.1) hb

omit [NormedAlgebra ℝ M] [CompleteSpace M] in
private theorem integrable_interaction (μ : Measure X) [IsFiniteMeasure μ] {K L : ℝ → X × X → M}
    (hK : ContinuousOn (fun p : ℝ × (X × X) => K p.1 p.2) (timeBand X))
    (hL : ContinuousOn (fun p : ℝ × (X × X) => L p.1 p.2) (timeBand X))
    (A : ℝ) (hA : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x, (∫ z, ‖K t (x,z)‖ ∂μ) ≤ A)
    {t : ℝ} (ht₁ : t ≤ 1) (w : X × X) (b : ℝ → ℝ)
    (hb : ∀ s ∈ Ioo (0 : ℝ) t, 0 ≤ b s)
    (hbounded : ∀ s ∈ Ioo (0 : ℝ) t, ∀ z, ‖L s (z,w.2)‖ ≤ b s)
    (hMajorant : Integrable (fun s => A * b s) (timeMeasure t)) :
    Integrable (interaction K L t w) ((timeMeasure t).prod μ) ∧
      (∀ s ∈ Ioo (0 : ℝ) t, (∫ z, ‖interaction K L t w (s,z)‖ ∂μ) ≤ A * b s) := by
  have hmeas := measurable_interaction μ hK hL ht₁ w
  have hrow s hs := integrate_interaction_row μ hK hL A hA ht₁ w hs (b s) (hb s hs) (hbounded s hs)
  refine ⟨(integrable_prod_iff hmeas).2 ⟨?_, ?_⟩,fun s hs => (hrow s hs).2⟩
  · exact (ae_restrict_mem measurableSet_Ioo).mono (fun s hs => (hrow s hs).1)
  · apply hMajorant.mono' hmeas.norm.integral_prod_right'
    exact (ae_restrict_mem measurableSet_Ioo).mono (fun s hs => by
      rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
      exact (hrow s hs).2)

omit [CompleteSpace M] in
private theorem convolution_polynomial_bound (μ : Measure X) [IsFiniteMeasure μ]
    {K L : ℝ → X × X → M}
    (hK : ContinuousOn (fun p : ℝ × (X × X) => K p.1 p.2) (timeBand X))
    (hL : ContinuousOn (fun p : ℝ × (X × X) => L p.1 p.2) (timeBand X))
    (A : ℝ) (hA : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x, (∫ z, ‖K t (x,z)‖ ∂μ) ≤ A)
    (C : ℝ) (hC : 0 ≤ C) (m : ℕ)
    (hLC : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ w, ‖L t w‖ ≤ C * t ^ m)
    {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) (w : X × X) :
    Integrable (interaction K L t w) ((timeMeasure t).prod μ) ∧
      (∫ p, ‖interaction K L t w p‖ ∂((timeMeasure t).prod μ)) ≤
        (A*C) * (t ^ (m+1) / (m+1 : ℝ)) ∧
      ‖convolution μ K L t w‖ ≤ (A*C) * (t ^ (m+1) / (m+1 : ℝ)) := by
  have hMajorant : Integrable (fun s : ℝ => A * (C * s ^ m)) (timeMeasure t) :=
    ContinuousOn.integrableOn_compact isCompact_Icc (by fun_prop)
      |>.mono_set Ioo_subset_Icc_self
  have h := integrable_interaction μ hK hL A hA ht₁ w (fun s => C*s^m)
    (fun s hs => mul_nonneg hC (pow_nonneg hs.1.le m))
    (fun s hs z => hLC s hs.1 (hs.2.le.trans ht₁) (z,w.2)) hMajorant
  have hbound :
      (∫ p, ‖interaction K L t w p‖ ∂((timeMeasure t).prod μ)) ≤
        (A*C) * (t ^ (m+1) / (m+1 : ℝ)) := by
    rw [integral_prod _ h.1.norm]
    exact integrate_time_bound _ t ht h.1.integral_norm_prod_left _ m
      (fun s hs => by simpa only [mul_assoc] using h.2 s hs)
  refine ⟨h.1,hbound,?_⟩
  rw [convolution, ← integral_prod _ h.1]
  exact (norm_integral_le_integral_norm _).trans hbound

run_cmd recordBoundary "SAME_PRODUCT_MEASURE_AND_TIME_MOMENTS"

private def scaledInteraction (K L : ℝ → X × X → M) (p : ℝ × (X × X))
    (u : ℝ × X) : M :=
  interaction K L p.1 p.2 (p.1*u.1,u.2)

private theorem time_scale_facts {t r : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1)
    (hr : r ∈ Ioo (0 : ℝ) 1) :
    0 < t*r ∧ t*r ≤ 1 ∧ 0 < t-t*r ∧ t-t*r ≤ 1 := by
  have h₁ := mul_pos ht hr.1
  have h₂ : t*r < t := by simpa only [mul_one] using mul_lt_mul_of_pos_left hr.2 ht
  exact ⟨h₁,h₂.le.trans ht₁,sub_pos.mpr h₂,(sub_le_self _ h₁.le).trans ht₁⟩

omit [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] [NormedAlgebra ℝ M] [CompleteSpace M] in
private theorem continuous_scaled_interaction {K L : ℝ → X × X → M}
    (hK : ContinuousOn (fun p : ℝ × (X × X) => K p.1 p.2) (timeBand X))
    (hL : ContinuousOn (fun p : ℝ × (X × X) => L p.1 p.2) (timeBand X))
    (p : ℝ × (X × X)) (hp : p ∈ timeBand X) :
    ContinuousOn (scaledInteraction K L p) (Ioo (0 : ℝ) 1 ×ˢ (univ : Set X)) := by
  unfold scaledInteraction interaction
  have h₁ : Continuous (fun u : ℝ × X => (p.1-p.1*u.1,(p.2.1,u.2))) := by fun_prop
  have h₂ : Continuous (fun u : ℝ × X => (p.1*u.1,(u.2,p.2.2))) := by fun_prop
  exact (hK.comp h₁.continuousOn (fun _ hu => (time_scale_facts hp.1 hp.2 hu.1).2.2)).mul
    (hL.comp h₂.continuousOn (fun _ hu => by
      obtain ⟨hpos,hle,-⟩ := time_scale_facts hp.1 hp.2 hu.1
      exact ⟨hpos,hle⟩))

omit [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] [NormedAlgebra ℝ M] [CompleteSpace M] in
private theorem continuous_scaled_at_space {K L : ℝ → X × X → M}
    (hK : ContinuousOn (fun p : ℝ × (X × X) => K p.1 p.2) (timeBand X))
    (hL : ContinuousOn (fun p : ℝ × (X × X) => L p.1 p.2) (timeBand X))
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (z : X) :
    ContinuousOn (fun p : ℝ × (X × X) => scaledInteraction K L p (r,z)) (timeBand X) := by
  unfold scaledInteraction interaction
  have h₁ : Continuous (fun p : ℝ × (X × X) => (p.1-p.1*r,(p.2.1,z))) := by fun_prop
  have h₂ : Continuous (fun p : ℝ × (X × X) => (p.1*r,(z,p.2.2))) := by fun_prop
  exact (hK.comp h₁.continuousOn (fun _ hp => (time_scale_facts hp.1 hp.2 hr).2.2)).mul
    (hL.comp h₂.continuousOn (fun _ hp => by
      obtain ⟨hpos,hle,-⟩ := time_scale_facts hp.1 hp.2 hr
      exact ⟨hpos,hle⟩))

omit [CompleteSpace M] in
private theorem continuous_scaled_row_integral (μ : Measure X) [IsFiniteMeasure μ]
    {K L : ℝ → X × X → M}
    (hK : ContinuousOn (fun p : ℝ × (X × X) => K p.1 p.2) (timeBand X))
    (hL : ContinuousOn (fun p : ℝ × (X × X) => L p.1 p.2) (timeBand X))
    (C : ℝ) (hLBound : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ w, ‖L t w‖ ≤ C)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ContinuousOn (fun p : ℝ × (X × X) => ∫ z, scaledInteraction K L p (r,z) ∂μ) (timeBand X) := by
  intro p₀ hp₀
  let δ := p₀.1 / 2
  let lower := δ * (1-r)
  have hlower : 0 < lower := mul_pos (by dsimp [δ]; linarith [hp₀.1]) (sub_pos.mpr hr.2)
  let S := Icc lower 1 ×ˢ (univ : Set (X × X))
  have hS : IsCompact S := isCompact_Icc.prod isCompact_univ
  have hSub : S ⊆ timeBand X := fun _ hp => ⟨hlower.trans_le hp.1.1,hp.1.2⟩
  have hBounded := hS.bddAbove_image (hK.mono hSub).norm
  obtain ⟨B,hB⟩ := hBounded
  have hMainBound : ∀ p ∈ S, ‖K p.1 p.2‖ ≤ max 0 B :=
    fun p hp => (hB (mem_image_of_mem _ hp)).trans (le_max_right _ _)
  have hNear : ∀ᶠ p : ℝ × (X × X) in 𝓝[timeBand X] p₀, δ < p.1 := by
    have hOpen : IsOpen {p : ℝ × (X × X) | δ < p.1} :=
      isOpen_lt continuous_const continuous_fst
    exact nhdsWithin_le_nhds (hOpen.mem_nhds (by dsimp [δ]; linarith [hp₀.1]))
  apply tendsto_integral_filter_of_norm_le_const
  · filter_upwards [self_mem_nhdsWithin] with p hp
    obtain ⟨htr,htr₁,htsub,htsub₁⟩ := time_scale_facts hp.1 hp.2 hr
    exact ((continuous_row hK htsub htsub₁ p.2.1).mul
      (continuous_col hL htr htr₁ p.2.2)).aestronglyMeasurable
  · refine ⟨max 0 B * C, ?_⟩
    filter_upwards [self_mem_nhdsWithin, hNear] with p hp hδ
    obtain ⟨htr,htr₁,htsub,htsub₁⟩ := time_scale_facts hp.1 hp.2 hr
    refine Eventually.of_forall (fun z => (norm_mul_le _ _).trans ?_)
    have htime : lower ≤ p.1-p.1*r := by
      calc
        lower ≤ p.1 * (1-r) := mul_le_mul_of_nonneg_right hδ.le (sub_nonneg.mpr hr.2.le)
        _ = _ := by ring
    exact mul_le_mul (hMainBound (p.1-p.1*r,(p.2.1,z)) ⟨⟨htime,htsub₁⟩,mem_univ _⟩)
      (hLBound _ htr htr₁ _) (norm_nonneg _) (le_max_left _ _)
  · exact Eventually.of_forall (fun z => continuous_scaled_at_space hK hL hr z p₀ hp₀)

omit [CompleteSpace M] in
private theorem continuous_convolution (μ : Measure X) [IsFiniteMeasure μ]
    {K L : ℝ → X × X → M}
    (hK : ContinuousOn (fun p : ℝ × (X × X) => K p.1 p.2) (timeBand X))
    (hL : ContinuousOn (fun p : ℝ × (X × X) => L p.1 p.2) (timeBand X))
    (A : ℝ) (hA : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x, (∫ z, ‖K t (x,z)‖ ∂μ) ≤ A)
    (C : ℝ) (hC : 0 ≤ C) (hLBound : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ w, ‖L t w‖ ≤ C) :
    ContinuousOn (fun p : ℝ × (X × X) => convolution μ K L p.1 p.2) (timeBand X) := by
  let inner := fun (p : ℝ × (X × X)) (r : ℝ) => ∫ z, scaledInteraction K L p (r,z) ∂μ
  have hDCT : ContinuousOn (fun p => ∫ r, inner p r ∂(timeMeasure 1)) (timeBand X) := by
    intro p₀ hp₀
    apply tendsto_integral_filter_of_norm_le_const
    · filter_upwards [self_mem_nhdsWithin] with p hp
      have hm := (continuous_scaled_interaction hK hL p hp).aestronglyMeasurable
        (μ := (volume : Measure ℝ).prod μ) (measurableSet_Ioo.prod (MeasurableSet.univ (α := X)))
      rw [← Measure.prod_restrict, Measure.restrict_univ] at hm
      exact hm.integral_prod_right'
    · refine ⟨A*C,?_⟩
      filter_upwards [self_mem_nhdsWithin] with p hp
      exact (ae_restrict_mem measurableSet_Ioo).mono (fun r hr => by
        have hs : p.1*r ∈ Ioo (0 : ℝ) p.1 := by
          exact ⟨mul_pos hp.1 hr.1, by
            simpa only [mul_one] using mul_lt_mul_of_pos_left hr.2 hp.1⟩
        calc
          ‖inner p r‖ ≤ ∫ z, ‖scaledInteraction K L p (r,z)‖ ∂μ :=
            norm_integral_le_integral_norm _
          _ ≤ A*C := (integrate_interaction_row μ hK hL A hA hp.2 p.2 hs C hC
            (fun z => hLBound _ hs.1 (hs.2.le.trans hp.2) (z,p.2.2))).2)
    · exact (ae_restrict_mem measurableSet_Ioo).mono (fun r hr =>
        continuous_scaled_row_integral μ hK hL C hLBound hr p₀ hp₀)
  apply (continuous_fst.continuousOn.smul hDCT).congr
  intro p hp
  have ht : 0 < p.1 := hp.1
  let f := fun s : ℝ => ∫ z, interaction K L p.1 p.2 (s,z) ∂μ
  change (∫ s, f s ∂(timeMeasure p.1)) = p.1 • ∫ r, f (p.1*r) ∂(timeMeasure 1)
  simp only [timeMeasure,restrict_Ioo_eq_restrict_Ioc]
  rw [← intervalIntegral.integral_of_le ht.le, ← intervalIntegral.integral_of_le zero_le_one]
  exact (by simpa only [mul_zero,mul_one] using intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) f p.1
    : p.1 • (∫ r in (0:ℝ)..1, f (p.1*r)) = ∫ s in (0:ℝ)..p.1, f s).symm

run_cmd recordBoundary "FIXED_TIME_DOMINATED_CONTINUITY"

private def majorant (B v : ℝ) (q : ℕ) : ℝ :=
  B ^ (q+1) * v ^ q / (q.factorial : ℝ)

private theorem majorant_nonneg {B v : ℝ} (hB : 0 ≤ B) (hv : 0 ≤ v) (q : ℕ) :
    0 ≤ majorant B v q := by unfold majorant; positivity

private theorem hasSum_majorant (B v : ℝ) :
    HasSum (majorant B v) (B * Real.exp (B*v)) := by
  rw [Real.exp_eq_exp_ℝ]
  have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (B*v)).mul_left B
  convert h using 1
  ext q
  simp only [majorant,smul_eq_mul,mul_pow,pow_succ B q,div_eq_mul_inv]
  ring

private theorem majorant_step {B v t : ℝ} (hB : 0 ≤ B) (hv : 0 ≤ v) (ht : 0 ≤ t)
    (m q : ℕ) :
    (B*v*majorant B v q) * (t ^ (m+q+1) / ((m+q : ℕ)+1 : ℝ)) ≤
      majorant B v (q+1) * t ^ (m+(q+1)) := by
  have hC : 0 ≤ B*v*majorant B v q := mul_nonneg (mul_nonneg hB hv) (majorant_nonneg hB hv _)
  have hD : (q : ℝ)+1 ≤ ((m+q : ℕ)+1 : ℝ) := by
    push_cast
    linarith [show 0 ≤ (m : ℝ) by positivity]
  have hQ : 0 < (q : ℝ)+1 := by positivity
  have hF : (q.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero q
  calc
    _ ≤ (B*v*majorant B v q) * (t ^ (m+q+1) / ((q : ℝ)+1)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (pow_nonneg ht _) hQ hD) hC
    _ = _ := by
      rw [← Nat.add_assoc m q 1, majorant, majorant, Nat.factorial_succ]
      push_cast
      rw [pow_succ B (q+1),pow_succ v q]
      field_simp [hF, hQ.ne']

private theorem polynomial_moment_le {t : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ 1) (m q : ℕ) :
    t ^ (m+q+1) / ((m+q : ℕ)+1 : ℝ) ≤ t ^ (m+1) := by
  calc
    _ ≤ t ^ (m+q+1) := div_le_self (pow_nonneg ht _) (le_add_of_nonneg_left (Nat.cast_nonneg _))
    _ = t ^ (m+1) * t ^ q := by rw [← pow_add]; congr 1; omega
    _ ≤ t ^ (m+1) := mul_le_of_le_one_right (pow_nonneg ht _) (pow_le_one_of_time ht ht₁ q)

private theorem norm_sign_smul {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (q : ℕ) (z : Y) : ‖(-1 : ℝ) ^ (q+1) • z‖ = ‖z‖ := by
  simp [norm_smul,norm_pow]

private theorem convolution_series (μ : Measure X) [IsFiniteMeasure μ]
    (K : ℝ → X × X → M) (W : ℕ → ℝ → X × X → M)
    (hK : ContinuousOn (fun p : ℝ × (X × X) => K p.1 p.2) (timeBand X))
    (hW : ∀ q, ContinuousOn (fun p : ℝ × (X × X) => W q p.1 p.2) (timeBand X))
    (A : ℝ) (hA : 0 ≤ A)
    (hRow : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x, (∫ z, ‖K t (x,z)‖ ∂μ) ≤ A)
    (C : ℕ → ℝ) (hC : ∀ q, 0 ≤ C q) (hCSum : Summable C) (m : ℕ)
    (hBound : ∀ q t, 0 < t → t ≤ 1 → ∀ w, ‖W q t w‖ ≤ C q * t ^ (m+q))
    (S : ℝ → X × X → M)
    (hS : S = fun t w => ∑' q : ℕ, (-1 : ℝ) ^ (q+1) • W q t w)
    (hSCont : ContinuousOn (fun p : ℝ × (X × X) => S p.1 p.2) (timeBand X))
    {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) (w : X × X) :
    Integrable (interaction K S t w) ((timeMeasure t).prod μ) ∧
      HasSum (fun q : ℕ => (-1 : ℝ) ^ (q+1) • convolution μ K (W q) t w) (convolution μ K S t w) := by
  have hBound' q s hs hs₁ u := (hBound q s hs hs₁ u).trans
    (mul_le_of_le_one_right (hC q) (pow_le_one_of_time hs.le hs₁ (m+q)))
  have hSum (s : ℝ) (hs : 0 < s) (hs₁ : s ≤ 1) (u : X × X) :
      Summable (fun q : ℕ => ‖(-1 : ℝ) ^ (q+1) • W q s u‖) :=
    .of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => by rw [norm_sign_smul]; exact hBound' q s hs hs₁ u) hCSum
  have hSMaj (s : ℝ) (hs : 0 < s) (hs₁ : s ≤ 1) (u : X × X) :
      ‖S s u‖ ≤ ∑' q : ℕ, C q := by
    rw [hS]
    exact (norm_tsum_le_tsum_norm (hSum s hs hs₁ u)).trans
      ((hSum s hs hs₁ u).tsum_le_tsum (fun q => by rw [norm_sign_smul]; exact hBound' q s hs hs₁ u) hCSum)
  have hSInt : Integrable (interaction K S t w) ((timeMeasure t).prod μ) :=
    (integrable_interaction μ hK hSCont A hRow ht₁ w (fun _ => ∑' q, C q)
      (fun _ _ => tsum_nonneg hC) (fun s hs z => hSMaj s hs.1 (hs.2.le.trans ht₁) (z,w.2))
      (integrable_const _)).1
  let F := fun (q : ℕ) (p : ℝ × X) => (-1 : ℝ) ^ (q+1) • interaction K (W q) t w p
  let μt := (timeMeasure t).prod μ
  have hFacts (q : ℕ) := convolution_polynomial_bound μ hK (hW q) A hRow (C q) (hC q) (m+q)
    (hBound q) ht ht₁ w
  have hF (q : ℕ) : Integrable (F q) μt := (hFacts q).1.smul ((-1 : ℝ) ^ (q+1))
  have hFSum : Summable (fun q : ℕ => ∫ p, ‖F q p‖ ∂μt) := by
    refine .of_nonneg_of_le (fun q => integral_nonneg (fun _ => norm_nonneg _)) ?_ (hCSum.mul_left A)
    intro q
    simp only [F,norm_sign_smul]
    exact (hFacts q).2.1.trans
      (mul_le_of_le_one_right (mul_nonneg hA (hC q))
        ((polynomial_moment_le ht.le ht₁ m q).trans (pow_le_one_of_time ht.le ht₁ (m+1))))
  have hIn : ∀ᵐ p ∂μt, p.1 ∈ Ioo (0 : ℝ) t := by
    apply (Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Ioo)).2
    exact (ae_restrict_mem measurableSet_Ioo).mono (fun s hs => Eventually.of_forall (fun _ => hs))
  have hTerms : (fun p => ∑' q, F q p) =ᵐ[μt] interaction K S t w := by
    refine hIn.mono (fun p hp => ?_)
    have h := (hSum p.1 hp.1 (hp.2.le.trans ht₁) (p.2,w.2)).of_norm.hasSum
    have hm := h.mul_left (K (t-p.1) (w.1,p.2))
    simpa only [F, interaction,hS,Algebra.mul_smul_comm] using hm.tsum_eq
  have hExact : (∫ p, (∑' q, F q p) ∂μt) = convolution μ K S t w := by
    rw [integral_congr_ae hTerms, integral_prod _ hSInt]
    rfl
  have hLine (q : ℕ) : (∫ p, F q p ∂μt) =
      (-1 : ℝ) ^ (q+1) • convolution μ K (W q) t w := by
    simp only [F,integral_smul,convolution,μt,integral_prod _ (hFacts q).1]
  refine ⟨hSInt, ?_⟩
  simpa only [hLine,hExact] using hasSum_integral_of_summable_integral_norm hF hFSum

run_cmd recordBoundary "ABSOLUTE_CONVERGENCE_TERM_BY_TERM"

private def generalResolventClaim (μ : Measure X) (M : Type*) [NormedRing M]
    [NormedAlgebra ℝ M] [CompleteSpace M] (m : ℕ) : Prop :=
    let V := timeBand X;
    let mt := timeMeasure;
    let vol := max 1 (μ.real (Set.univ : Set X));
    let Ker := ℝ → X × X → M;
    let pair := interaction (X := X) (M := M);
    let join := convolution μ (M := M);
    let joint := fun (K : Ker) => ContinuousOn (fun p : ℝ × (X × X) => K p.1 p.2) V;
    ∀ (H R : Ker) (A B : ℝ), 0 ≤ A → 0 ≤ B → joint H → joint R →
      (∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x : X,
        (∫ y : X, ‖H t (x,y)‖ ∂μ) ≤ A) →
      (∀ t : ℝ, 0 < t → t ≤ 1 → ∀ w : X × X, ‖R t w‖ ≤ B * t ^ m) →
    ∃ (W : ℕ → Ker), W 0 = R ∧
      (∀ q : ℕ, joint (W q)) ∧
      (∀ (q : ℕ) (t : ℝ), 0 < t → t ≤ 1 → ∀ w : X × X,
        Integrable (pair R (W q) t w) ((mt t).prod μ) ∧
        Integrable (pair H (W q) t w) ((mt t).prod μ) ∧
        W (q + 1) t w = join R (W q) t w ∧
        ‖W q t w‖ ≤ (B ^ (q + 1) * vol ^ q) * t ^ (m + q) / (q.factorial : ℝ) ∧
        ‖join H (W q) t w‖ ≤ (A * B ^ (q + 1) * vol ^ q) *
          t ^ (m + q + 1) / (q.factorial : ℝ)) ∧
    let sign := fun q : ℕ => (-1 : ℝ) ^ (q + 1);
    let S := fun (t : ℝ) (w : X × X) => ∑' q : ℕ, (sign q) • W q t w;
    let K := fun (t : ℝ) (w : X × X) =>
      H t w + ∑' q : ℕ, (sign q) • join H (W q) t w;
      joint S ∧ joint K ∧
      TendstoUniformlyOn (fun l (p : ℝ × (X × X)) =>
        ∑ q ∈ Finset.range l, (sign q) • W q p.1 p.2) (fun p => S p.1 p.2) atTop V ∧
      TendstoUniformlyOn (fun l (p : ℝ × (X × X)) =>
        H p.1 p.2 + ∑ q ∈ Finset.range l, (sign q) • join H (W q) p.1 p.2)
        (fun p => K p.1 p.2) atTop V ∧
      ∀ (t : ℝ), 0 < t → t ≤ 1 → ∀ w : X × X,
        Summable (fun q : ℕ => ‖W q t w‖) ∧
        Summable (fun q : ℕ => ‖join H (W q) t w‖) ∧
        Integrable (pair R S t w) ((mt t).prod μ) ∧
        Integrable (pair H S t w) ((mt t).prod μ) ∧
        R t w + S t w + join R S t w = 0 ∧
        K t w = H t w + join H S t w ∧
        ‖K t w - H t w‖ ≤ (A * B * Real.exp (B * vol)) * t ^ (m + 1)

private theorem volterra_kernel_resolvent (μ : Measure X) [IsFiniteMeasure μ] (m : ℕ) :
    generalResolventClaim μ M m := by
  unfold generalResolventClaim
  intro V mt vol Ker pair join joint H R A B hA hB hH hR hHRow hRBound
  let C := majorant B vol
  have hv : 0 ≤ vol := (zero_le_one : (0:ℝ) ≤ 1).trans (le_max_left _ _)
  have hC (q : ℕ) : 0 ≤ C q := majorant_nonneg hB hv q
  have hCsum : HasSum C (B*Real.exp (B*vol)) := hasSum_majorant B vol
  have hRRow (t : ℝ) (ht : 0 < t) (ht₁ : t ≤ 1) (x : X) :
      (∫ z, ‖R t (x,z)‖ ∂μ) ≤ B*vol := by
    have hr : Integrable (fun z => ‖R t (x,z)‖) μ :=
      (continuous_row hR ht ht₁ x).norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    calc
      _ ≤ ∫ z, B ∂μ := integral_mono hr (integrable_const _) (fun z => (hRBound t ht ht₁ (x,z)).trans
        (mul_le_of_le_one_right hB (pow_le_one_of_time ht.le ht₁ m)))
      _ = B * μ.real univ := by simp [integral_const,smul_eq_mul,mul_comm]
      _ ≤ B * vol := mul_le_mul_of_nonneg_left (le_max_right _ _) hB
  let W : ℕ → Ker := Nat.rec R (fun _ L => join R L)
  have hWSucc (q : ℕ) : W (q+1) = join R (W q) := rfl
  have hW (q : ℕ) : joint (W q) ∧
      ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ w : X × X, ‖W q t w‖ ≤ C q * t ^ (m+q) := by
    induction q with
    | zero =>
        refine ⟨hR,?_⟩
        intro t ht ht₁ w
        simpa [C,majorant,W] using hRBound t ht ht₁ w
    | succ q ih =>
        rw [hWSucc]
        have hUnif (t : ℝ) (ht : 0 < t) (ht₁ : t ≤ 1) (w : X × X) :
            ‖W q t w‖ ≤ C q :=
          (ih.2 t ht ht₁ w).trans (mul_le_of_le_one_right (hC q) (pow_le_one_of_time ht.le ht₁ (m+q)))
        refine ⟨continuous_convolution μ hR ih.1 (B*vol) hRRow (C q) (hC q) hUnif,?_⟩
        intro t ht ht₁ w
        exact (convolution_polynomial_bound μ hR ih.1 (B*vol) hRRow (C q) (hC q) (m+q)
          ih.2 ht ht₁ w).2.2.trans (majorant_step hB hv ht.le m q)
  have hWCont (q : ℕ) : joint (W q) := (hW q).1
  have hWBound (q : ℕ) : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ w : X × X,
      ‖W q t w‖ ≤ C q * t ^ (m+q) := (hW q).2
  have hWUnif (q : ℕ) (t : ℝ) (ht : 0 < t) (ht₁ : t ≤ 1) (w : X × X) :
      ‖W q t w‖ ≤ C q :=
    (hWBound q t ht ht₁ w).trans (mul_le_of_le_one_right (hC q) (pow_le_one_of_time ht.le ht₁ (m+q)))
  have hWStep (q : ℕ) (t : ℝ) (ht : 0 < t) (ht₁ : t ≤ 1) (w : X × X) :=
    (convolution_polynomial_bound μ hR (hWCont q) (B*vol) hRRow (C q) (hC q) (m+q)
      (hWBound q) ht ht₁ w).1
  have hJoinStep (q : ℕ) (t : ℝ) (ht : 0 < t) (ht₁ : t ≤ 1) (w : X × X) :=
    convolution_polynomial_bound μ hH (hWCont q) A hHRow (C q) (hC q) (m+q) (hWBound q) ht ht₁ w
  have hHBound (q : ℕ) (t : ℝ) (ht : 0 < t) (ht₁ : t ≤ 1) (w : X × X) :
      ‖join H (W q) t w‖ ≤ (A*C q) * t ^ (m+1) :=
    (hJoinStep q t ht ht₁ w).2.2.trans
      (mul_le_mul_of_nonneg_left (polynomial_moment_le ht.le ht₁ m q) (mul_nonneg hA (hC q)))
  have hHUnif (q : ℕ) (t : ℝ) (ht : 0 < t) (ht₁ : t ≤ 1) (w : X × X) :
      ‖join H (W q) t w‖ ≤ A*C q :=
    (hHBound q t ht ht₁ w).trans
      (mul_le_of_le_one_right (mul_nonneg hA (hC q)) (pow_le_one_of_time ht.le ht₁ (m+1)))
  have hHEqBound (q : ℕ) (t : ℝ) (ht : 0 < t) (ht₁ : t ≤ 1) (w : X × X) :
      ‖join H (W q) t w‖ ≤
        (A*B^(q+1)*vol^q)*t^(m+q+1)/(q.factorial : ℝ) := by
    refine (hJoinStep q t ht ht₁ w).2.2.trans ?_
    calc
      _ ≤ (A*C q)*t^(m+q+1) :=
        mul_le_mul_of_nonneg_left (div_le_self (pow_nonneg ht.le _) (le_add_of_nonneg_left (Nat.cast_nonneg _)))
          (mul_nonneg hA (hC q))
      _ = _ := by dsimp only [C,majorant]; ring
  refine ⟨W,rfl,hWCont,?_,?_⟩
  · intro q t ht ht₁ w
    refine ⟨hWStep q t ht ht₁ w,(hJoinStep q t ht ht₁ w).1,congrFun (congrFun (hWSucc q) t) w,
      ?_,hHEqBound q t ht ht₁ w⟩
    simpa only [C,majorant,div_mul_eq_mul_div] using hWBound q t ht ht₁ w
  intro sign S K
  have hUS : TendstoUniformlyOn (fun l (p : ℝ × (X × X)) =>
      ∑ q ∈ Finset.range l, sign q • W q p.1 p.2) (fun p => S p.1 p.2) atTop V :=
    tendstoUniformlyOn_tsum_nat hCsum.summable (fun q p hp => by
      change ‖(-1 : ℝ)^(q+1) • W q p.1 p.2‖ ≤ C q
      rw [norm_sign_smul]
      exact hWUnif q _ hp.1 hp.2 _)
  let T := fun (t : ℝ) (w : X × X) => ∑' q : ℕ, sign q • join H (W q) t w
  have hUT : TendstoUniformlyOn (fun l (p : ℝ × (X × X)) =>
      ∑ q ∈ Finset.range l, sign q • join H (W q) p.1 p.2) (fun p => T p.1 p.2) atTop V :=
    tendstoUniformlyOn_tsum_nat (hCsum.summable.mul_left A) (fun q p hp => by
      change ‖(-1 : ℝ)^(q+1) • join H (W q) p.1 p.2‖ ≤ A*C q
      rw [norm_sign_smul]
      exact hHUnif q _ hp.1 hp.2 _)
  have hSCont : joint S := hUS.continuousOn ((Eventually.of_forall (fun l =>
    continuousOn_finsetSum (Finset.range l) (fun q _ =>
      continuousOn_const.smul (hWCont q)))).frequently)
  have hTCont : joint T := hUT.continuousOn ((Eventually.of_forall (fun l =>
    continuousOn_finsetSum (Finset.range l) (fun q _ => continuousOn_const.smul
      (continuous_convolution μ hH (hWCont q) A hHRow (C q) (hC q) (hWUnif q))))).frequently)
  have hUK : TendstoUniformlyOn (fun l (p : ℝ × (X × X)) =>
      H p.1 p.2 + ∑ q ∈ Finset.range l, sign q • join H (W q) p.1 p.2)
      (fun p => K p.1 p.2) atTop V := by
    apply Metric.tendstoUniformlyOn_iff.2
    intro ε hε
    refine ((Metric.tendstoUniformlyOn_iff.1 hUT) ε hε).mono (fun l hl p hp => ?_)
    change dist (H p.1 p.2 + T p.1 p.2)
      (H p.1 p.2 + ∑ q ∈ Finset.range l, sign q • join H (W q) p.1 p.2) < ε
    simpa only [dist_add_left] using hl p hp
  refine ⟨hSCont,hH.add hTCont,hUS,hUK,?_⟩
  intro t ht ht₁ w
  have hWSummable : Summable (fun q => ‖W q t w‖) :=
    .of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => hWUnif q t ht ht₁ w) hCsum.summable
  have hHSummable : Summable (fun q => ‖join H (W q) t w‖) :=
    .of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => hHUnif q t ht ht₁ w) (hCsum.summable.mul_left A)
  have hRTerms := convolution_series μ R W hR hWCont (B*vol) (mul_nonneg hB hv) hRRow C hC
    hCsum.summable m hWBound S rfl hSCont ht ht₁ w
  have hHTerms := convolution_series μ H W hH hWCont A hA hHRow C hC
    hCsum.summable m hWBound S rfl hSCont ht ht₁ w
  refine ⟨hWSummable,hHSummable,hRTerms.1,hHTerms.1,?_,?_,?_⟩
  · have hSigned : Summable (fun q => sign q • W q t w) := by
      apply Summable.of_norm
      simpa only [sign,norm_sign_smul] using hWSummable
    have hSplit : S t w = - R t w + ∑' q, -(sign q • join R (W q) t w) := by
      change (∑' q, sign q • W q t w) = _
      rw [hSigned.tsum_eq_zero_add]
      congr 1
      · simp [sign,W]
      · apply tsum_congr
        intro q
        rw [hWSucc]
        simp only [sign,pow_succ (-1 : ℝ) (q+1),mul_neg_one,neg_smul]
    change R t w + S t w + convolution μ R S t w = 0
    rw [hSplit,tsum_neg,hRTerms.2.tsum_eq]
    abel
  · exact congrArg (fun Q : M => H t w + Q) hHTerms.2.tsum_eq
  · change ‖H t w + T t w - H t w‖ ≤ _
    rw [add_sub_cancel_left]
    have hSigned : Summable (fun q => ‖sign q • join H (W q) t w‖) := by
      simpa only [sign,norm_sign_smul] using hHSummable
    have hMaj := ((hCsum.mul_left A).mul_right (t^(m+1)))
    calc
      ‖T t w‖ ≤ ∑' q : ℕ, ‖sign q • join H (W q) t w‖ := norm_tsum_le_tsum_norm hSigned
      _ ≤ ∑' q : ℕ, (A*C q) * t^(m+1) :=
        hSigned.tsum_le_tsum (fun q => by
          change ‖(-1 : ℝ)^(q+1) • join H (W q) t w‖ ≤ _
          rw [norm_sign_smul]
          exact hHBound q t ht ht₁ w) hMaj.summable
      _ = _ := by rw [hMaj.tsum_eq]; ring

run_cmd recordBoundary "EXACT_ABSTRACT_VOLTERRA_CONVOLUTION_IDENTITY"

end KernelCalculus

private def nativeResolventClaim : Prop :=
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
    ∀ (H R : Ker) (A B : ℝ), 0 ≤ A → 0 ≤ B → joint H → joint R →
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
        ‖K t w - H t w‖ ≤ (A * B * Real.exp (B * vol)) * t ^ (m + 1)

set_option linter.unusedVariables false in
set_option linter.style.haveILetI false in
theorem original_round_residual_has_the_exact_volterra_kernel_resolvent : nativeResolventClaim := by
  unfold nativeResolventClaim
  letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace
  letI : BorelSpace S4 := S4RoundVolume.borelSpace
  intro μ V mt vol n m F M
  letI : IsFiniteMeasure μ := S4OutwardRoundVolumeMeasure.roundVolume_finite_open_positive.1
  exact volterra_kernel_resolvent (M := M) μ m

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4OriginalVolterraKernelConvolution
