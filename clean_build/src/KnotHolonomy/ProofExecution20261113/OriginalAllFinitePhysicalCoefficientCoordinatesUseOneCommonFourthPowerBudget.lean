import KnotHolonomy.ProofExecution20261113.OriginalEveryActualStrongScalarReadingSuppliesTwoUniformFourthPowerRows

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 32000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 60000000
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory
open scoped _root_.Topology ContDiff BigOperators ENNReal
open KnotHolonomy.ProofExecution20261113
open OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore (E4 Ball μ D)
open OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation (weakSixLocalDirection)
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
  (StrongReadAt)
open OriginalEveryActualStrongScalarReadingSuppliesTwoUniformFourthPowerRows

namespace KnotHolonomy.ProofExecution20261113.OriginalAllFinitePhysicalCoefficientCoordinatesUseOneCommonFourthPowerBudget

variable {ι : Type} [Fintype ι] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

-- The extra open set keeps the chosen ball inside the source even when ι is empty.
private lemma common_ball {x : E4} (h : x ∈ Ball)
    (r : ι → ℝ) (hr : ∀ i, 0 < r i) :
    ∃ R : ℝ, 0 < R ∧ Metric.closedBall x R ⊆ Ball ∧
      ∀ i, Metric.ball x R ⊆ Metric.ball x (r i) := by
  let O := ⋂ i, Metric.ball x (r i)
  have hO : IsOpen O := isOpen_iInter_of_finite fun _ => Metric.isOpen_ball
  have hx : x ∈ O := mem_iInter.mpr fun i => Metric.mem_ball_self (hr i)
  have hB : IsOpen Ball := Metric.isOpen_ball
  obtain ⟨R, hR, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((hB.inter hO).mem_nhds ⟨h, hx⟩)
  refine ⟨R, hR, fun _ hz => (hsub hz).1, ?_⟩
  intro i z hz
  exact mem_iInter.mp (hsub (Metric.ball_subset_closedBall hz)).2 i

private def combine (b : ι → E) (u : ι → E4 → ℝ) : E4 → E :=
  fun z => ∑ i, u i z • b i

private lemma combine_continuous {U : Set E4} (b : ι → E) {u : ι → E4 → ℝ}
    (hc : ∀ i, ContinuousOn (u i) U) :
    ContinuousOn (combine b u) U := by
  unfold combine
  exact continuousOn_finsetSum _ fun i _ => (hc i).smul continuousOn_const

private lemma combine_bound (b : ι → E) {u : ι → E4 → ℝ} {d : ι → ℝ}
    (z : E4) (hb : ∀ i, |u i z| ≤ d i) :
    ‖combine b u z‖ ≤ ∑ i, d i * ‖b i‖ := by
  unfold combine
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hb i) (norm_nonneg _)

-- Estimate each vector summand by a scalar function with exactly the same norm.
private lemma fourth_single (v : E) {u : E4 → ℝ} {d : ℝ}
    (hu : MemLp u 4 volume) (hb : (eLpNorm u 4 volume).toReal ≤ d) :
    MemLp (fun z => u z • v) 4 volume ∧
    (eLpNorm (fun z => u z • v) 4 volume).toReal ≤ d * ‖v‖ := by
  have hscalar : MemLp (‖v‖ • u) 4 volume := hu.const_smul _
  have heq (z : E4) : ‖u z • v‖ ≤ ‖(‖v‖ • u) z‖ := by
    apply le_of_eq
    calc
      ‖u z • v‖ = ‖u z‖ * ‖v‖ := norm_smul _ _
      _ = ‖v‖ * ‖u z‖ := mul_comm _ _
      _ = ‖(‖v‖ • u) z‖ := by
        rw [Pi.smul_apply, norm_smul, norm_norm]
  have hm := hu.aestronglyMeasurable.smul_const v
  refine ⟨hscalar.of_le hm (Eventually.of_forall heq), ?_⟩
  calc
    _ ≤ (eLpNorm (‖v‖ • u) 4 volume).toReal :=
      ENNReal.toReal_mono hscalar.eLpNorm_ne_top (eLpNorm_mono hm heq)
    _ = (eLpNorm u 4 volume).toReal * ‖v‖ := by
      rw [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_enorm, norm_norm, mul_comm]
    _ ≤ d * ‖v‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg _)

omit [NormedSpace ℝ E] in
private lemma fourth_sum {F : ι → E4 → E} {d : ι → ℝ}
    (hm : ∀ i, MemLp (F i) 4 volume)
    (hb : ∀ i, (eLpNorm (F i) 4 volume).toReal ≤ d i) :
    MemLp (fun z => ∑ i, F i z) 4 volume ∧
    (eLpNorm (fun z => ∑ i, F i z) 4 volume).toReal ≤ ∑ i, d i := by
  have heq : (fun z => ∑ i, F i z) = ∑ i, F i := by
    funext z
    rw [Finset.sum_apply]
  have hfin : ∀ i ∈ (Finset.univ : Finset ι), eLpNorm (F i) 4 volume ≠ ⊤ :=
    fun i _ => (hm i).eLpNorm_ne_top
  refine ⟨memLp_finsetSum _ (f := F) (fun i _ => hm i), ?_⟩
  rw [heq]
  calc
    _ ≤ (∑ i, eLpNorm (F i) 4 volume).toReal :=
      ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hfin) (eLpNorm_sum_le (by norm_num))
    _ = ∑ i, (eLpNorm (F i) 4 volume).toReal := ENNReal.toReal_sum hfin
    _ ≤ ∑ i, d i := Finset.sum_le_sum fun i _ => hb i

private lemma combine_fourth (b : ι → E) {u : ι → E4 → ℝ} {d : ι → ℝ}
    (hm : ∀ i, MemLp (u i) 4 volume)
    (hb : ∀ i, (eLpNorm (u i) 4 volume).toReal ≤ d i) :
    MemLp (combine b u) 4 volume ∧
    (eLpNorm (combine b u) 4 volume).toReal ≤ ∑ i, d i * ‖b i‖ := by
  have hv (i : ι) := fourth_single (b i) (hm i) (hb i)
  exact fourth_sum (F := fun i z => u i z • b i) (d := fun i => d i * ‖b i‖)
    (fun i => (hv i).1) (fun i => (hv i).2)

private lemma window_finite {U : Set E4} (hUB : U ⊆ Ball) :
    IsFiniteMeasure ((volume : Measure E4).restrict U) := by
  let : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  exact ⟨(Measure.restrict_mono hUB le_rfl Set.univ).trans_lt (measure_lt_top μ _)⟩

private lemma local_fourth {U : Set E4} (hU : IsOpen U) (hUB : U ⊆ Ball)
    {u : E4 → ℝ} (hc : ContinuousOn u U) {d : ℝ} (hb : ∀ z ∈ U, |u z| ≤ d) :
    MemLp u 4 (volume.restrict U) := by
  let : IsFiniteMeasure ((volume : Measure E4).restrict U) := window_finite hUB
  refine MemLp.of_bound (hc.aestronglyMeasurable hU.measurableSet) d ?_
  refine ae_restrict_of_forall_mem hU.measurableSet fun z hz => ?_
  rw [Real.norm_eq_abs]
  exact hb z hz

-- All integrals in the weak identity use the restricted measure. In particular
-- the undifferentiated coefficient need only be bounded on this window.
private lemma test_integrable {ν : Measure E4} [IsFiniteMeasure ν]
    {φ u : E4 → ℝ} (hc : Continuous φ) (hs : HasCompactSupport φ)
    (hm : MemLp u 4 ν) :
    Integrable (fun z => φ z • u z) ν := by
  have h : MemLp (fun z => φ z • u z) 4 ν :=
    (hc.memLp_top_of_hasCompactSupport hs ν).smul hm
  exact h.integrable (by norm_num)

private lemma combine_integral [CompleteSpace E]
    {ν : Measure E4} [IsFiniteMeasure ν] (b : ι → E)
    {φ : E4 → ℝ} (hc : Continuous φ) (hs : HasCompactSupport φ)
    {u : ι → E4 → ℝ} (hm : ∀ i, MemLp (u i) 4 ν) :
    (∫ z, φ z • combine b u z ∂ν) =
      ∑ i, (∫ z, φ z • u i z ∂ν) • b i := by
  let F := fun (i : ι) (z : E4) => (φ z • u i z) • b i
  have hint (i : ι) : Integrable (F i) ν :=
    (test_integrable hc hs (hm i)).smul_const (b i)
  calc
    _ = ∫ z, ∑ i, F i z ∂ν := by
      apply integral_congr_ae
      refine Eventually.of_forall fun z => ?_
      change φ z • (∑ i, u i z • b i) = ∑ i, F i z
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => (smul_assoc (φ z) (u i z) (b i)).symm
    _ = ∑ i, ∫ z, F i z ∂ν :=
      integral_finsetSum _ (f := F) (fun i _ => hint i)
    _ = _ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      exact integral_smul_const (fun z => φ z • u i z) (b i)

private lemma combine_direction [CompleteSpace E]
    {U : Set E4} (hUB : U ⊆ Ball) (b : ι → E)
    {u g : ι → E4 → ℝ} {j : Fin 4}
    (hu : ∀ i, MemLp (u i) 4 (volume.restrict U))
    (hg : ∀ i, MemLp (g i) 4 volume)
    (hw : ∀ i, weakSixLocalDirection U (u i) (g i) j) :
    weakSixLocalDirection U (combine b u) (combine b g) j := by
  let : IsFiniteMeasure ((volume : Measure E4).restrict U) := window_finite hUB
  intro φ hφ hφc hφU
  have hd : ContDiff ℝ ∞ (D φ j) :=
    (hφ.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)
  have hdc : HasCompactSupport (D φ j) :=
    hφc.fderiv_apply ℝ (S4StereographicMetric.basis j)
  have hgU (i : ι) : MemLp (g i) 4 (volume.restrict U) :=
    (hg i).mono_measure Measure.restrict_le_self
  calc
    (∫ z in U, φ z • combine b g z) =
        ∑ i, (∫ z in U, φ z • g i z) • b i :=
      combine_integral b hφ.continuous hφc hgU
    _ = ∑ i, -((∫ z in U, D φ j z • u i z) • b i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have htest : (∫ z in U, φ z • g i z) =
          -(∫ z in U, D φ j z • u i z) := hw i φ hφ hφc hφU
      rw [htest, neg_smul]
    _ = -(∑ i, (∫ z in U, D φ j z • u i z) • b i) :=
      by rw [Finset.sum_neg_distrib]
    _ = -(∫ z in U, D φ j z • combine b u z) :=
      congrArg Neg.neg (combine_integral b hd.continuous hdc hu).symm

private def ScalarRows (U : Set E4) (u : ℕ → E4 → ℝ) (d : ℝ) : Prop :=
  (∀ n, ContinuousOn (u n) U) ∧
  (∀ n z, z ∈ U → |u n z| ≤ d) ∧
  ∀ n, ∃ (G : Fin 4 → E4 → ℝ) (T : Fin 4 → Fin 4 → E4 → ℝ),
    (∀ j, MemLp (G j) 4 volume) ∧
    (∀ j k, MemLp (T j k) 4 volume) ∧
    (∀ j, weakSixLocalDirection U (u n) (G j) j) ∧
    (∀ j k, weakSixLocalDirection U (G j) (T j k) k) ∧
    (∀ j, (eLpNorm (G j) 4 volume).toReal ≤ d) ∧
    (∀ j k, (eLpNorm (T j k) 4 volume).toReal ≤ d)

-- Fix n first, then choose the first row and its whole second row together.
-- No representative is changed between the two weak tests.
private lemma combine_rows [CompleteSpace E]
    {U : Set E4} (hU : IsOpen U) (hUB : U ⊆ Ball) (b : ι → E)
    {u : ι → ℕ → E4 → ℝ} {d : ι → ℝ}
    (hs : ∀ i, ScalarRows U (u i) (d i)) (n : ℕ) :
    ∃ (G : Fin 4 → E4 → E) (T : Fin 4 → Fin 4 → E4 → E),
      (∀ j, MemLp (G j) 4 volume) ∧
      (∀ j k, MemLp (T j k) 4 volume) ∧
      (∀ j, weakSixLocalDirection U (combine b (fun i => u i n)) (G j) j) ∧
      (∀ j k, weakSixLocalDirection U (G j) (T j k) k) ∧
      (∀ j, (eLpNorm (G j) 4 volume).toReal ≤ ∑ i, d i * ‖b i‖) ∧
      ∀ j k, (eLpNorm (T j k) 4 volume).toReal ≤ ∑ i, d i * ‖b i‖ := by
  classical
  have pick (i : ι) := (hs i).2.2 n
  choose g t hgt using pick
  let G := fun j => combine b (fun i => g i j)
  let T := fun j k => combine b (fun i => t i j k)
  have mg (i : ι) (j : Fin 4) : MemLp (g i j) 4 volume :=
    (hgt i).1 j
  have mt (i : ι) (j k : Fin 4) : MemLp (t i j k) 4 volume :=
    (hgt i).2.1 j k
  have bg (i : ι) (j : Fin 4) :
      (eLpNorm (g i j) 4 volume).toReal ≤ d i :=
    (hgt i).2.2.2.2.1 j
  have bt (i : ι) (j k : Fin 4) :
      (eLpNorm (t i j k) 4 volume).toReal ≤ d i :=
    (hgt i).2.2.2.2.2 j k
  have estG (j : Fin 4) : MemLp (G j) 4 volume ∧
      (eLpNorm (G j) 4 volume).toReal ≤ ∑ i, d i * ‖b i‖ :=
    combine_fourth b (u := fun i => g i j) (d := d)
      (fun i => mg i j) (fun i => bg i j)
  have estT (j k : Fin 4) : MemLp (T j k) 4 volume ∧
      (eLpNorm (T j k) 4 volume).toReal ≤ ∑ i, d i * ‖b i‖ :=
    combine_fourth b (u := fun i => t i j k) (d := d)
      (fun i => mt i j k) (fun i => bt i j k)
  refine ⟨G, T, fun j => (estG j).1, fun j k => (estT j k).1,
    ?_, ?_, fun j => (estG j).2, fun j k => (estT j k).2⟩
  · intro j
    have hu (i : ι) : MemLp (u i n) 4 (volume.restrict U) :=
      local_fourth hU hUB ((hs i).1 n) ((hs i).2.1 n)
    exact combine_direction hUB b (u := fun i => u i n) (g := fun i => g i j)
      hu (fun i => mg i j) (fun i => (hgt i).2.2.1 j)
  · intro j k
    have hg (i : ι) : MemLp (g i j) 4 (volume.restrict U) :=
      (mg i j).mono_measure Measure.restrict_le_self
    exact combine_direction hUB b (u := fun i => g i j) (g := fun i => t i j k)
      hg (fun i => mt i j k) (fun i => (hgt i).2.2.2.1 j k)

private lemma common_scalar_rows {x : E4} (hx : x ∈ Ball)
    (u : ι → ℕ → E4 → ℝ)
    (hs : ∀ i, ∃ r : ℝ, 0 < r ∧ Metric.closedBall x r ⊆ Ball ∧
      ∃ d : ℝ, 0 ≤ d ∧ ∀ U : Set E4, IsOpen U → U ⊆ Metric.ball x r →
        ScalarRows U (u i) d) :
    ∃ R : ℝ, 0 < R ∧ Metric.closedBall x R ⊆ Ball ∧
      ∃ d : ι → ℝ, (∀ i, 0 ≤ d i) ∧
      ∀ U : Set E4, IsOpen U → U ⊆ Metric.ball x R →
        ∀ i, ScalarRows U (u i) (d i) := by
  classical
  choose r hr using hs
  obtain ⟨R, hR, hRB, hsmall⟩ := common_ball hx r (fun i => (hr i).1)
  have costs (i : ι) := (hr i).2.2
  choose d hd using costs
  refine ⟨R, hR, hRB, d, fun i => (hd i).1, ?_⟩
  intro U hU hUR i
  exact (hd i).2 U hU (hUR.trans (hsmall i))

-- This step only uses equality of the actual values. It does not require a
-- compatible inner product, or bounds on a linear inverse of the coordinate map.
private lemma on_one_window [CompleteSpace E]
    {U : Set E4} (hU : IsOpen U) (hUB : U ⊆ Ball)
    (v : ι → E) (u : ι → ℕ → E4 → ℝ) (d : ι → ℝ)
    (h : ∀ i, ScalarRows U (u i) (d i))
    (f : ℕ → E4 → E) (heq : ∀ n, combine v (fun i => u i n) = f n) :
    (∀ n, ContinuousOn (f n) U) ∧
    (∀ n z, z ∈ U → ‖f n z‖ ≤ ∑ i, d i * ‖v i‖) ∧
    ∀ n, ∃ (G : Fin 4 → E4 → E) (T : Fin 4 → Fin 4 → E4 → E),
      (∀ j, MemLp (G j) 4 volume) ∧
      (∀ j k, MemLp (T j k) 4 volume) ∧
      (∀ j, weakSixLocalDirection U (f n) (G j) j) ∧
      (∀ j k, weakSixLocalDirection U (G j) (T j k) k) ∧
      (∀ j, (eLpNorm (G j) 4 volume).toReal ≤ ∑ i, d i * ‖v i‖) ∧
      ∀ j k, (eLpNorm (T j k) 4 volume).toReal ≤ ∑ i, d i * ‖v i‖ := by
  refine ⟨?_, ?_, ?_⟩
  · intro n
    rw [← heq n]
    exact combine_continuous v (fun i => (h i).1 n)
  · intro n z hz
    rw [← heq n]
    exact combine_bound v (u := fun i => u i n) (d := d) z
      (fun i => (h i).2.1 n z hz)
  · intro n
    rw [← heq n]
    exact combine_rows hU hUB v h n

private lemma coordinate_expansion [FiniteDimensional ℝ E]
    (b : Module.Basis ι ℝ E) (f : E4 → E) :
    combine (fun i => b i) (fun i z => (b.coord i).toContinuousLinearMap (f z)) = f := by
  funext z
  exact b.sum_repr (f z)

private lemma coordinate_readings [FiniteDimensional ℝ E]
    (b : Module.Basis ι ℝ E) (x : E4) (f : ℕ → E4 → E)
    (hs : ∀ L : E →L[ℝ] ℝ,
      ∃ r : ℝ, 0 < r ∧ Metric.closedBall x r ⊆ Ball ∧
        ∃ d : ℝ, 0 ≤ d ∧ ∀ U : Set E4, IsOpen U → U ⊆ Metric.ball x r →
          ScalarRows U (fun n z => L (f n z)) d) :
    ∃ R : ℝ, 0 < R ∧ Metric.closedBall x R ⊆ Ball ∧
      ∃ d : ι → ℝ, (∀ i, 0 ≤ d i) ∧
      ∀ U : Set E4, IsOpen U → U ⊆ Metric.ball x R →
        ∀ i, ScalarRows U (fun n z => (b.coord i).toContinuousLinearMap (f n z)) (d i) := by
  let L : ι → E →L[ℝ] ℝ := fun i => (b.coord i).toContinuousLinearMap
  let u : ι → ℕ → E4 → ℝ := fun i n z => L i (f n z)
  have hx : x ∈ Ball := by
    obtain ⟨ρ, hρ, hb, _⟩ := hs 0
    exact hb (Metric.mem_closedBall_self hρ.le)
  have scalar (i : ι) :
      ∃ r : ℝ, 0 < r ∧ Metric.closedBall x r ⊆ Ball ∧
        ∃ d : ℝ, 0 ≤ d ∧ ∀ U : Set E4, IsOpen U → U ⊆ Metric.ball x r →
          ScalarRows U (u i) d :=
    hs (L i)
  exact common_scalar_rows hx u scalar

theorem all_finite_physical_coefficient_coordinates_use_one_common_fourth_power_budget :
∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (x : E4) (f : ℕ → E4 → E), StrongReadAt 3 x f →
  ∃ R : ℝ, 0 < R ∧ Metric.closedBall x R ⊆ Ball ∧
  ∃ D : ℝ, 0 ≤ D ∧ ∀ U : Set E4, IsOpen U → U ⊆ Metric.ball x R →
    (∀ n, ContinuousOn (f n) U) ∧ (∀ n z, z ∈ U → ‖f n z‖ ≤ D) ∧
    ∀ n, ∃ (G : Fin 4 → E4 → E) (T : Fin 4 → Fin 4 → E4 → E),
      (∀ j, MemLp (G j) 4 volume) ∧ (∀ j k, MemLp (T j k) 4 volume) ∧
      (∀ j, weakSixLocalDirection U (f n) (G j) j) ∧
      (∀ j k, weakSixLocalDirection U (G j) (T j k) k) ∧
      (∀ j, (eLpNorm (G j) 4 volume).toReal ≤ D) ∧
      ∀ j k, (eLpNorm (T j k) 4 volume).toReal ≤ D := by
  classical
  intro E _ _ _ x f hf
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let b := Module.finBasis ℝ E
  let I := Fin (Module.finrank ℝ E)
  let L : I → E →L[ℝ] ℝ := fun i => (b.coord i).toContinuousLinearMap
  let u : I → ℕ → E4 → ℝ := fun i n z => L i (f n z)
  let v : I → E := fun i => b i
  obtain ⟨R, hR, hRB, d, hd, rows⟩ := coordinate_readings b x f
    (every_actual_strong_scalar_reading_supplies_two_uniform_fourth_power_rows E x f hf)
  let budget := ∑ i, d i * ‖v i‖
  have hbudget : 0 ≤ budget :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hd i) (norm_nonneg _)
  refine ⟨R, hR, hRB, budget, hbudget, ?_⟩
  intro U hU hUR
  have hUB : U ⊆ Ball :=
    hUR.trans (Metric.ball_subset_closedBall.trans hRB)
  have hu (i : I) : ScalarRows U (u i) (d i) :=
    rows U hU hUR i
  have hvalue (n : ℕ) : combine v (fun i => u i n) = f n :=
    coordinate_expansion b (f n)
  exact on_one_window hU hUB v u d hu f hvalue

private theorem checkedExpected :
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (x : E4) (f : ℕ → E4 → E), StrongReadAt 3 x f →
  ∃ R : ℝ, 0 < R ∧ Metric.closedBall x R ⊆ Ball ∧
  ∃ D : ℝ, 0 ≤ D ∧ ∀ U : Set E4, IsOpen U → U ⊆ Metric.ball x R →
    (∀ n, ContinuousOn (f n) U) ∧ (∀ n z, z ∈ U → ‖f n z‖ ≤ D) ∧
    ∀ n, ∃ (G : Fin 4 → E4 → E) (T : Fin 4 → Fin 4 → E4 → E),
      (∀ j, MemLp (G j) 4 volume) ∧ (∀ j k, MemLp (T j k) 4 volume) ∧
      (∀ j, weakSixLocalDirection U (f n) (G j) j) ∧
      (∀ j k, weakSixLocalDirection U (G j) (T j k) k) ∧
      (∀ j, (eLpNorm (G j) 4 volume).toReal ≤ D) ∧
      ∀ j k, (eLpNorm (T j k) 4 volume).toReal ≤ D := all_finite_physical_coefficient_coordinates_use_one_common_fourth_power_budget

end KnotHolonomy.ProofExecution20261113.OriginalAllFinitePhysicalCoefficientCoordinatesUseOneCommonFourthPowerBudget
