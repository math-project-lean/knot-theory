import KnotHolonomy.ProofExecution20261113.OriginalASDActualGaugeGroupFromItsPositiveEndJets

noncomputable section
open Set Function MeasureTheory Filter ContinuousLinearMap KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff MeasureTheory ENNReal InnerProductSpace BigOperators Matrix.Norms.Elementwise Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option linter.unusedVariables false
set_option maxHeartbeats 16000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDEndOrderedMultilinearTermsHaveStrongLimits

private def OriginalOrderedMultilinearContract : Prop :=
∀ (r : ℕ),
  let E := EuclideanSpace ℝ (Fin 4);
  let A := EuclideanSpace ℝ (Fin r);
  let Word := List (Fin 4);
  let Blocks := List Word;
  let Mult := fun (bs : Blocks) => ContinuousMultilinearMap ℝ (fun _ : Fin bs.length => A) A;
  ∀ (μ : Measure E), ∀ [IsFiniteMeasure μ],
  ∀ (m : ℕ), 4 ≤ m →
  ∀ (v : Word → ℕ → E → A) (jet : Word → E → A),
  let Strong := fun (p : ℝ≥0∞) (word : Word) =>
    MemLp (jet word) p μ ∧
    (∀ n, MemLp (v word n) p μ) ∧
    Tendsto (fun n => eLpNorm (fun x => v word n x - jet word x) p μ) atTop (nhds 0);
  (∀ word, word.length ≤ m → Strong 2 word) →
  (∀ word, word.length + 1 ≤ m → Strong 4 word) →
  (∀ word, word.length + 2 ≤ m → Strong 8 word) →
  (∀ word, word.length + 4 ≤ m → Strong ∞ word) →
  ∀ (terms : List Blocks),
    (∀ bs ∈ terms, (∀ w ∈ bs, 0 < w.length) ∧ (bs.map List.length).sum ≤ m) →
    ∀ (d : (bs : Blocks) → E → Mult bs) (dn : (bs : Blocks) → ℕ → E → Mult bs),
      (∀ bs ∈ terms, AEStronglyMeasurable (d bs) μ ∧
        (∀ n, AEStronglyMeasurable (dn bs n) μ) ∧
        TendstoUniformly (dn bs) (d bs) atTop ∧
        ∃ C ≥ (0 : ℝ), (∀ x, ‖d bs x‖ ≤ C) ∧ ∀ n x, ‖dn bs n x‖ ≤ C) →
      let exact := fun x : E =>
        (terms.map (fun bs => d bs x (fun j => jet (bs.get j) x))).sum;
      let approx := fun (n : ℕ) (x : E) =>
        (terms.map (fun bs => dn bs n x (fun j => v (bs.get j) n x))).sum;
      ∃ (f : Lp A 2 μ) (fn : ℕ → Lp A 2 μ),
        ((fun x => f x) =ᵐ[μ] exact) ∧
        (∀ n, (fun x => fn n x) =ᵐ[μ] approx n) ∧
        Tendsto fn atTop (nhds f)


private abbrev Physical := EuclideanSpace ℝ (Fin 4)
private abbrev Fiber (r : ℕ) := EuclideanSpace ℝ (Fin r)
private abbrev Word := List (Fin 4)
private abbrev Blocks := List Word
private abbrev Mult (r : ℕ) (blocks : Blocks) :=
  ContinuousMultilinearMap ℝ (fun _ : Fin blocks.length => Fiber r) (Fiber r)

private abbrev StrongAt {P X : Type*} [MeasurableSpace P] [NormedAddCommGroup X]
    (μ : Measure P) (p : ℝ≥0∞) (u : ℕ → P → X) (z : P → X) : Prop :=
  MemLp z p μ ∧ (∀ n, MemLp (u n) p μ) ∧
    Tendsto (fun n => eLpNorm (fun x => u n x - z x) p μ) atTop (nhds 0)

private def slotWeight (m : ℕ) (w : Word) : NNReal :=
  if w.length + 4 ≤ m then 0
  else if w.length = m then (2 : NNReal)⁻¹
  else if w.length + 1 = m then (4 : NNReal)⁻¹
  else (8 : NNReal)⁻¹

private abbrev slotExponent (m : ℕ) (w : Word) : ℝ≥0∞ :=
  (slotWeight m w : ℝ≥0∞)⁻¹

private theorem one_le_slotExponent (m : ℕ) (w : Word) : 1 ≤ slotExponent m w := by
  simp only [slotExponent, slotWeight]
  split_ifs <;> simp [ENNReal.coe_inv]

private theorem same_slot_selected_exponent {r : ℕ} {μ : Measure Physical} (m : ℕ)
    (v : Word → ℕ → Physical → Fiber r) (jet : Word → Physical → Fiber r)
    (h₂ : ∀ w : Word, w.length ≤ m → StrongAt μ 2 (v w) (jet w))
    (h₄ : ∀ w : Word, w.length + 1 ≤ m → StrongAt μ 4 (v w) (jet w))
    (h₈ : ∀ w : Word, w.length + 2 ≤ m → StrongAt μ 8 (v w) (jet w))
    (hTopSlot : ∀ w : Word, w.length + 4 ≤ m → StrongAt μ ⊤ (v w) (jet w))
    (w : Word) (hw : w.length ≤ m) : StrongAt μ (slotExponent m w) (v w) (jet w) := by
  by_cases hLow : w.length + 4 ≤ m
  · simpa [slotExponent, slotWeight, hLow] using hTopSlot w hLow
  by_cases hTop : w.length = m
  · simpa [slotExponent, slotWeight, hLow, hTop, ENNReal.coe_inv] using h₂ w hw
  by_cases hNext : w.length + 1 = m
  · simpa [slotExponent, slotWeight, hLow, hTop, hNext, ENNReal.coe_inv] using h₄ w hNext.le
  · simpa [slotExponent, slotWeight, hLow, hTop, hNext, ENNReal.coe_inv] using h₈ w (by omega)

/-- A slot's share of the Hölder inequality is bounded by its share of the total order. -/
private theorem reciprocal_slot_budget (m : ℕ) (hm : 4 ≤ m) (w : Word) :
    slotWeight m w ≤ (w.length : NNReal) / (2 * (m : NNReal)) := by
  apply NNReal.coe_le_coe.mp
  have hmR : (4 : ℝ) ≤ m := by exact_mod_cast hm
  simp only [slotWeight]
  split_ifs with hLow hTop hNext
  · positivity
  · push_cast
    apply (le_div_iff₀ (by positivity : 0 < 2 * (m : ℝ))).mpr
    have hEq : (w.length : ℝ) = m := by exact_mod_cast hTop
    norm_num
    linarith
  · push_cast
    apply (le_div_iff₀ (by positivity : 0 < 2 * (m : ℝ))).mpr
    have hEq : (w.length : ℝ) + 1 = m := by exact_mod_cast hNext
    norm_num
    linarith
  · push_cast
    apply (le_div_iff₀ (by positivity : 0 < 2 * (m : ℝ))).mpr
    have hLen : (m : ℝ) ≤ (w.length : ℝ) + 3 := by exact_mod_cast (show m ≤ w.length + 3 by omega)
    norm_num
    linarith

private theorem sum_block_orders (blocks : Blocks) :
    (∑ j : Fin blocks.length, (blocks.get j).length) = (blocks.map List.length).sum := by
  rw [← List.sum_ofFn]
  apply congrArg List.sum
  change List.ofFn (List.length ∘ blocks.get) = _
  rw [← List.map_ofFn, List.ofFn_get]

private abbrev productExponent {ι : Type*} (s : Finset ι) (p : ι → ℝ≥0∞) :=
  (∑ i ∈ s, (p i)⁻¹)⁻¹

private theorem same_blocks_allow_l2 (m : ℕ) (hm : 4 ≤ m) (blocks : Blocks)
    (hOrder : (blocks.map List.length).sum ≤ m) :
    2 ≤ productExponent Finset.univ (fun i : Fin blocks.length => slotExponent m (blocks.get i)) := by
  have hSum : (∑ i : Fin blocks.length, slotWeight m (blocks.get i)) ≤ (2 : NNReal)⁻¹ := by
    calc
      _ ≤ ∑ i : Fin blocks.length, ((blocks.get i).length : NNReal) / (2 * (m : NNReal)) :=
        Finset.sum_le_sum fun i _ => reciprocal_slot_budget m hm (blocks.get i)
      _ = ((blocks.map List.length).sum : NNReal) / (2 * (m : NNReal)) := by
        rw [← Finset.sum_div, ← Nat.cast_sum, sum_block_orders]
      _ ≤ (m : NNReal) / (2 * (m : NNReal)) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hOrder) (by positivity)
      _ = (2 : NNReal)⁻¹ := by
        have hm0 : (m : NNReal) ≠ 0 := by positivity
        field_simp
  apply ENNReal.inv_le_inv.mp
  simp only [productExponent, slotExponent, inv_inv, ← ENNReal.ofNNReal_finsetSum]
  simpa only [ENNReal.coe_inv_two] using (ENNReal.coe_le_coe.mpr hSum)

private theorem strongAt_const {P X : Type*} [MeasurableSpace P] [NormedAddCommGroup X]
    {μ : Measure P} {p : ℝ≥0∞} {f : P → X} (hf : MemLp f p μ) :
    StrongAt μ p (fun _ => f) f := by
  refine ⟨hf, fun _ => hf, ?_⟩
  change Tendsto (fun _ : ℕ => eLpNorm (fun x => f x - f x) p μ) atTop (nhds 0)
  rw [show (fun x => f x - f x) = 0 from funext (fun x => sub_self (f x)), eLpNorm_zero]
  exact tendsto_const_nhds

private theorem strongAt_difference {P X : Type*} [MeasurableSpace P] [NormedAddCommGroup X]
    {μ : Measure P} {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : ℕ → P → X} {z : P → X}
    (h : StrongAt μ p u z) : StrongAt μ p (fun n x => u n x - z x) 0 := by
  refine ⟨MemLp.zero, fun n => (h.2.1 n).sub h.1, ?_⟩
  simpa only [Pi.zero_apply, sub_zero] using h.2.2

private theorem strongAt_seminorm {P X : Type*} [MeasurableSpace P] [NormedAddCommGroup X]
    {μ : Measure P} {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : ℕ → P → X} {z : P → X}
    (h : StrongAt μ p u z) :
    Tendsto (fun n => eLpNorm (u n) p μ) atTop (nhds (eLpNorm z p μ)) := by
  have hLp := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' u h.2.1 z h.1).mpr h.2.2
  exact (ENNReal.tendsto_toReal_iff (fun n => (h.2.1 n).eLpNorm_ne_top) h.1.eLpNorm_ne_top).mp
    (by simpa only [Lp.norm_toLp] using hLp.norm)

private theorem strongAt_lower_exponent {P X : Type*} [MeasurableSpace P] [NormedAddCommGroup X]
    {μ : Measure P} [IsFiniteMeasure μ] {p q : ℝ≥0∞} (hp : 0 < p) (hpq : p ≤ q) {u : ℕ → P → X} {z : P → X}
    (h : StrongAt μ q u z) : StrongAt μ p u z := by
  refine ⟨h.1.mono_exponent hpq, fun n => (h.2.1 n).mono_exponent hpq, ?_⟩
  let c := μ Set.univ ^ (1 / p.toReal - 1 / q.toReal)
  have hc : c ≠ ⊤ := by
    apply ne_of_lt
    apply ENNReal.rpow_lt_top_of_nonneg
    · rw [sub_nonneg, one_div, one_div]
      by_cases hq : q = ⊤
      · simp [hq, ENNReal.toReal_nonneg]
      exact inv_anti₀ (ENNReal.toReal_pos hp.ne' (ne_top_of_le_ne_top hq hpq))
        (ENNReal.toReal_mono hq hpq)
    · exact measure_ne_top _ _
  have hLim : Tendsto (fun n => eLpNorm (fun x => u n x - z x) q μ * c) atTop (nhds 0) := by
    simpa only [zero_mul] using ENNReal.Tendsto.mul h.2.2 (Or.inr hc) tendsto_const_nhds (Or.inr ENNReal.zero_ne_top)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLim (fun _ => bot_le)
    (fun n => eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq ((h.2.1 n).aestronglyMeasurable.sub h.1.aestronglyMeasurable))

private theorem bounded_memLp_top {P X : Type*} [MeasurableSpace P] [NormedAddCommGroup X]
    {μ : Measure P} {f : P → X} (hf : AEStronglyMeasurable f μ) {C : ℝ} (hC : 0 ≤ C)
    (hBound : ∀ x, ‖f x‖ ≤ C) : MemLp f ⊤ μ :=
  memLp_top_of_bound hf C (Eventually.of_forall hBound)

private theorem bounded_uniform_is_strong_top {P X : Type*} [MeasurableSpace P] [NormedAddCommGroup X]
    {μ : Measure P} {u : ℕ → P → X} {z : P → X}
    (hz : AEStronglyMeasurable z μ) (hu : ∀ n, AEStronglyMeasurable (u n) μ)
    (hUni : TendstoUniformly u z atTop) {C : ℝ} (hC : 0 ≤ C)
    (hZ : ∀ x, ‖z x‖ ≤ C) (hU : ∀ n x, ‖u n x‖ ≤ C) : StrongAt μ ⊤ u z := by
  refine ⟨bounded_memLp_top hz hC hZ, fun n => bounded_memLp_top (hu n) hC (hU n), ?_⟩
  apply tendsto_order.mpr
  refine ⟨fun b hb => (not_lt_of_ge (bot_le) hb).elim, fun b hb => ?_⟩
  obtain ⟨ε, hε, hεb⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hb
  have hεR : 0 < (ε : ℝ) := by exact_mod_cast hε
  filter_upwards [Metric.tendstoUniformly_iff.mp hUni ε hεR] with n hn
  apply lt_of_le_of_lt _ hεb
  change eLpNorm (u n - z) ⊤ μ ≤ _
  rw [eLpNorm_exponent_top ((hu n).sub hz), ← ENNReal.ofReal_coe_nnreal]
  apply eLpNormEssSup_le_of_ae_bound
  exact Eventually.of_forall fun x => by
    rw [Pi.sub_apply, ← dist_eq_norm, dist_comm]
    exact (hn x).le


private theorem scalar_holder_seminorm {P : Type*} [MeasurableSpace P] {μ : Measure P}
    {p q t : ℝ≥0∞} [ENNReal.HolderTriple p q t] {f g : P → ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    eLpNorm (fun x => f x * g x) t μ ≤ eLpNorm f p μ * eLpNorm g q μ := by
  simpa only [ENNReal.coe_one, one_mul] using
    eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := p) (q := q) (r := t)
      (· * ·) (1 : NNReal) (by fun_prop) hf hg
      (Eventually.of_forall fun x => by simp [norm_mul])

/-- Hölder applied to every position, with the exact reciprocal sum as its exponent. -/
private theorem product_seminorm_bound {P X ι : Type*} [MeasurableSpace P] [NormedAddCommGroup X]
    {μ : Measure P} (s : Finset ι) (p : ι → ℝ≥0∞) (u : ι → P → X)
    (hu : ∀ i ∈ s, MemLp (u i) (p i) μ) :
    eLpNorm (fun x => ∏ i ∈ s, ‖u i x‖) (productExponent s p) μ ≤
      ∏ i ∈ s, eLpNorm (u i) (p i) μ := by
  classical
  induction s using Finset.cons_induction with
  | empty =>
    simp only [productExponent, Finset.sum_empty, ENNReal.inv_zero, Finset.prod_empty]
    rw [eLpNorm_exponent_top aestronglyMeasurable_const]
    exact eLpNormEssSup_le_of_ae_enorm_bound (Eventually.of_forall fun _ => by simp)
  | cons i s hi ih =>
    have hui := hu i (Finset.mem_cons_self i s)
    have hus (j : ι) (hj : j ∈ s) := hu j (Finset.mem_cons_of_mem hj)
    let q := productExponent s p
    let t := productExponent (s.cons i hi) p
    let : ENNReal.HolderTriple (p i) q t := ⟨by
      simp only [q, t, productExponent, inv_inv, Finset.sum_cons]⟩
    have hs := MemLp.fun_prod (μ := μ) (s := s) (p := p) (fun j hj => (hus j hj).norm)
    rw [Finset.prod_cons]
    simp only [Finset.prod_cons]
    calc
      _ ≤ eLpNorm (fun x => ‖u i x‖) (p i) μ *
          eLpNorm (fun x => ∏ j ∈ s, ‖u j x‖) q μ :=
        scalar_holder_seminorm hui.aestronglyMeasurable.norm hs.aestronglyMeasurable
      _ ≤ _ := by
        rw [eLpNorm_norm _ hui.aestronglyMeasurable]
        gcongr
        exact ih hus

private theorem finite_ennreal_product_tendsto {ι : Type*} (s : Finset ι)
    (f : ℕ → ι → ℝ≥0∞) (a : ι → ℝ≥0∞)
    (h : ∀ i ∈ s, Tendsto (fun n => f n i) atTop (nhds (a i)))
    (ha : ∀ i ∈ s, a i ≠ ⊤) :
    Tendsto (fun n => ∏ i ∈ s, f n i) atTop (nhds (∏ i ∈ s, a i)) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simpa only [Finset.prod_empty] using tendsto_const_nhds
  | cons i s hi ih =>
    have his : i ∈ s.cons i hi := Finset.mem_cons_self i s
    have hst : (∏ j ∈ s, a j) ≠ ⊤ := ENNReal.prod_ne_top (fun j hj => ha j (Finset.mem_cons_of_mem hj))
    have hMul := ENNReal.Tendsto.mul (h i his) (Or.inr hst)
      (ih (fun j hj => h j (Finset.mem_cons_of_mem hj)) (fun j hj => ha j (Finset.mem_cons_of_mem hj)))
      (Or.inr (ha i his))
    simpa only [Finset.prod_cons] using hMul

private abbrev Ops (r : ℕ) (ι : Type*) :=
  ContinuousMultilinearMap ℝ (fun _ : ι => Fiber r) (Fiber r)

private theorem eval_has_holder_bound {r : ℕ} {ι : Type*} [Fintype ι] {μ : Measure Physical}
    (p : ι → ℝ≥0∞) (D : Physical → Ops r ι) (f : ι → Physical → Fiber r)
    (hD : MemLp D ⊤ μ) (hf : ∀ i, MemLp (f i) (p i) μ) :
    MemLp (fun x => D x (fun i => f i x)) (productExponent Finset.univ p) μ ∧
    eLpNorm (fun x => D x (fun i => f i x)) (productExponent Finset.univ p) μ ≤
      eLpNorm D ⊤ μ * ∏ i, eLpNorm (f i) (p i) μ := by
  let q := productExponent Finset.univ p
  let G (x : Physical) := ∏ i, ‖f i x‖
  have hG : MemLp G q μ := MemLp.fun_prod (fun i _ => (hf i).norm)
  have hfA : AEStronglyMeasurable (fun x i => f i x) μ :=
    (AEMeasurable.of_eval fun i => (hf i).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hEval : Continuous (fun w : Ops r ι × (ι → Fiber r) => w.1 w.2) := by fun_prop
  have hA : AEStronglyMeasurable (fun x => D x (fun i => f i x)) μ :=
    hEval.comp_aestronglyMeasurable (hD.aestronglyMeasurable.prodMk hfA)
  let : ENNReal.HolderTriple (⊤ : ℝ≥0∞) q q := ⟨by simp⟩
  have hGa : MemLp (fun x => ‖D x‖ * G x) q μ := hD.norm.fun_mul hG
  have hDom : eLpNorm (fun x => D x (fun i => f i x)) q μ ≤
      eLpNorm (fun x => ‖D x‖ * G x) q μ :=
    eLpNorm_mono_real hA (fun x => (D x).le_opNorm (fun i => f i x))
  refine ⟨hDom.trans_lt hGa.eLpNorm_lt_top, hDom.trans ?_⟩
  calc
    _ ≤ eLpNorm (fun x => ‖D x‖) ⊤ μ * eLpNorm G q μ :=
      scalar_holder_seminorm hD.aestronglyMeasurable.norm hG.aestronglyMeasurable
    _ ≤ _ := by
      rw [eLpNorm_norm _ hD.aestronglyMeasurable]
      gcongr
      exact product_seminorm_bound Finset.univ p f (fun i _ => hf i)

/-- If one factor vanishes in its limiting norm, the evaluated sequence tends to zero. -/
private theorem eval_with_vanishing_factor {r : ℕ} {ι : Type*} [Fintype ι] {μ : Measure Physical}
    (p : ι → ℝ≥0∞) (hp : ∀ i, 1 ≤ p i)
    (D : ℕ → Physical → Ops r ι) (D₀ : Physical → Ops r ι) (hD : StrongAt μ ⊤ D D₀)
    (f : ι → ℕ → Physical → Fiber r) (f₀ : ι → Physical → Fiber r)
    (hf : ∀ i, StrongAt μ (p i) (f i) (f₀ i))
    (hZero : D₀ = 0 ∨ ∃ i, f₀ i = 0) :
    StrongAt μ (productExponent Finset.univ p) (fun n x => D n x (fun i => f i n x)) 0 := by
  let q := productExponent Finset.univ p
  let e (n : ℕ) := eval_has_holder_bound p (D n) (fun i => f i n) (hD.2.1 n) (fun i => (hf i).2.1 n)
  refine ⟨MemLp.zero, fun n => (e n).1, ?_⟩
  let : Fact (1 ≤ (⊤ : ℝ≥0∞)) := ⟨le_top⟩
  have hDC := strongAt_seminorm hD
  have hFc (i : ι) : Tendsto (fun n => eLpNorm (f i n) (p i) μ) atTop
      (nhds (eLpNorm (f₀ i) (p i) μ)) := by
    let : Fact (1 ≤ p i) := ⟨hp i⟩
    exact strongAt_seminorm (hf i)
  have hFc' := finite_ennreal_product_tendsto Finset.univ _ _
    (fun i _ => hFc i) (fun i _ => (hf i).1.eLpNorm_ne_top)
  have hFT : (∏ i, eLpNorm (f₀ i) (p i) μ) ≠ ⊤ :=
    ENNReal.prod_ne_top (fun i _ => (hf i).1.eLpNorm_ne_top)
  have hMul := ENNReal.Tendsto.mul hDC (Or.inr hFT) hFc' (Or.inr hD.1.eLpNorm_ne_top)
  have hEnd : eLpNorm D₀ ⊤ μ * (∏ i, eLpNorm (f₀ i) (p i) μ) = 0 := by
    rcases hZero with h | ⟨i, hi⟩
    · subst D₀
      have hDZero : eLpNorm (0 : Physical → Ops r ι) (⊤ : ℝ≥0∞) μ = 0 := by
        change eLpNorm (fun _ : Physical => (0 : Ops r ι)) (⊤ : ℝ≥0∞) μ = 0
        rw [eLpNorm_exponent_top aestronglyMeasurable_const]
        have hNorm : ‖(0 : Ops r ι)‖ ≤ (0 : ℝ) :=
          (ContinuousMultilinearMap.opNorm_zero (𝕜 := ℝ) (E := fun _ : ι => Fiber r) (G := Fiber r)).le
        have hBound := eLpNormEssSup_le_of_ae_bound (μ := μ) (f := fun _ : Physical => (0 : Ops r ι))
          (Eventually.of_forall fun _ => hNorm)
        rw [ENNReal.ofReal_zero] at hBound
        exact hBound.antisymm bot_le
      rw [hDZero, zero_mul]
    · rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, eLpNorm_zero]), mul_zero]
  rw [hEnd] at hMul
  simp only [Pi.zero_apply, sub_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hMul (fun _ => bot_le)
    (fun n => (e n).2)

private theorem eLpNorm_zero_sum_tendsto {P X ι : Type*} [MeasurableSpace P] [NormedAddCommGroup X]
    {μ : Measure P} {q : ℝ≥0∞} (hq : 1 ≤ q) (s : Finset ι)
    (u : ι → ℕ → P → X) (hu : ∀ i ∈ s, StrongAt μ q (u i) 0) :
    StrongAt μ q (fun n x => ∑ i ∈ s, u i n x) 0 := by
  let : Fact (1 ≤ q) := ⟨hq⟩
  refine ⟨MemLp.zero, fun n => ?_, ?_⟩
  · simpa only [Finset.sum_apply] using memLp_finsetSum s (fun i hi => (hu i hi).2.1 n)
  · simp only [Pi.zero_apply, sub_zero]
    have ht : Tendsto (fun n => ∑ i ∈ s, eLpNorm (u i n) q μ) atTop (nhds 0) := by
      have h (i : ι) (hi : i ∈ s) : Tendsto (fun n => eLpNorm (u i n) q μ) atTop (nhds 0) := by
        simpa only [Pi.zero_apply, sub_zero] using (hu i hi).2.2
      simpa only [Finset.sum_const_zero] using tendsto_finsetSum s h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le) ?_
    intro n
    have hEval : (fun x => ∑ i ∈ s, u i n x) = ∑ i ∈ s, u i n := by
      funext x
      simp only [Finset.sum_apply]
    change eLpNorm (fun x => ∑ i ∈ s, u i n x) q μ ≤ ∑ i ∈ s, eLpNorm (u i n) q μ
    rw [hEval]
    exact eLpNorm_sum_le hq

private theorem add_zero_strong {P X : Type*} [MeasurableSpace P] [NormedAddCommGroup X]
    {μ : Measure P} {q : ℝ≥0∞} (hq : 1 ≤ q) {u v : ℕ → P → X}
    (hu : StrongAt μ q u 0) (hv : StrongAt μ q v 0) :
    StrongAt μ q (fun n x => u n x + v n x) 0 := by
  let : Fact (1 ≤ q) := ⟨hq⟩
  refine ⟨MemLp.zero, fun n => (hu.2.1 n).add (hv.2.1 n), ?_⟩
  have ht : Tendsto (fun n => eLpNorm (u n) q μ + eLpNorm (v n) q μ) atTop (nhds 0) := by
    simpa only [Pi.zero_apply, sub_zero, add_zero] using hu.2.2.add hv.2.2
  simp only [Pi.zero_apply, sub_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le)
    (fun n => eLpNorm_add_le hq)


private abbrev changedSlot {r : ℕ} {ι : Type*} [LinearOrder ι]
    (f : ι → ℕ → Physical → Fiber r) (z : ι → Physical → Fiber r)
    (i j : ι) (n : ℕ) (x : Physical) :=
  if j < i then f j n x else if j = i then f j n x - z j x else z j x

private theorem changed_slot_is_strong {r : ℕ} {ι : Type*} [LinearOrder ι] {μ : Measure Physical}
    (p : ι → ℝ≥0∞) (hp : ∀ i, 1 ≤ p i)
    {f : ι → ℕ → Physical → Fiber r} {z : ι → Physical → Fiber r}
    (hf : ∀ j, StrongAt μ (p j) (f j) (z j)) (i j : ι) :
    StrongAt μ (p j) (changedSlot f z i j) (if j = i then 0 else z j) := by
  let : Fact (1 ≤ p j) := ⟨hp j⟩
  change StrongAt μ (p j) (fun n x =>
    if j < i then f j n x else if j = i then f j n x - z j x else z j x) _
  by_cases hij : j < i
  · simpa only [changedSlot, ite_eq_left hij, ite_eq_right hij.ne] using hf j
  by_cases hEq : j = i
  · simpa only [changedSlot, ite_eq_right hij, ite_eq_left hEq] using strongAt_difference (hf j)
  · simpa only [changedSlot, ite_eq_right hij, ite_eq_right hEq] using strongAt_const (hf j).1

private theorem ordered_eval_strong {r : ℕ} {ι : Type*} [Fintype ι] [LinearOrder ι] {μ : Measure Physical}
    (p : ι → ℝ≥0∞) (hp : ∀ i, 1 ≤ p i) (hq : 1 ≤ productExponent Finset.univ p)
    {dn : ℕ → Physical → Ops r ι} {d : Physical → Ops r ι} (hD : StrongAt μ ⊤ dn d)
    {f : ι → ℕ → Physical → Fiber r} {z : ι → Physical → Fiber r}
    (hf : ∀ j, StrongAt μ (p j) (f j) (z j)) :
    StrongAt μ (productExponent Finset.univ p)
      (fun n x => dn n x (fun i => f i n x)) (fun x => d x (fun i => z i x)) := by
  let q := productExponent Finset.univ p
  let : Fact (1 ≤ (⊤ : ℝ≥0∞)) := ⟨le_top⟩
  let left (n : ℕ) (x : Physical) := (dn n x - d x) (fun i => f i n x)
  have hLeft : StrongAt μ q left 0 :=
    eval_with_vanishing_factor p hp _ 0 (strongAt_difference hD) f z hf (Or.inl rfl)
  let right (i : ι) (n : ℕ) (x : Physical) := d x (fun j => changedSlot f z i j n x)
  have hRight (i : ι) : StrongAt μ q (right i) 0 :=
    eval_with_vanishing_factor p hp (fun _ => d) d (strongAt_const hD.1)
      (changedSlot f z i) (fun j => if j = i then 0 else z j)
      (changed_slot_is_strong p hp hf i) (Or.inr ⟨i, ite_eq_left rfl⟩)
  have hSum := eLpNorm_zero_sum_tendsto hq Finset.univ right (fun i _ => hRight i)
  have hDiff : (fun n x => dn n x (fun i => f i n x) - d x (fun i => z i x)) =
      fun n x => left n x + ∑ i, right i n x := by
    funext n x
    have hTel : d x (fun i => f i n x) - d x (fun i => z i x) = ∑ i, right i n x := by
      simpa only [Finset.piecewise_univ, Finset.mem_univ, ite_true, right, changedSlot,
        ContinuousMultilinearMap.coe_coe] using
        (d x).toMultilinearMap.map_piecewise_sub_map_piecewise (fun i => f i n x)
          (fun i => z i x) (fun i => z i x) Finset.univ
    rw [← hTel]
    change _ = (dn n x (fun i => f i n x) - d x (fun i => f i n x)) + _
    abel
  refine ⟨(eval_has_holder_bound p d z hD.1 (fun i => (hf i).1)).1,
    fun n => (eval_has_holder_bound p (dn n) (fun i => f i n) (hD.2.1 n) (fun i => (hf i).2.1 n)).1, ?_⟩
  have h := (add_zero_strong hq hLeft hSum).2.2
  have hDiff' (n : ℕ) := congrFun hDiff n
  simp_rw [hDiff']
  simpa only [Pi.zero_apply, sub_zero] using h

open private finite_list_lp_sum_ae finite_list_lp_sum_tendsto
  from KnotHolonomy.ProofExecution20261113.OriginalASDActualGaugeGroupFromItsPositiveEndJets

private theorem list_map_eval_congr {P X ι : Type*} [MeasurableSpace P] [AddMonoid X]
    {μ : Measure P} (terms : List ι) (f g : ι → P → X)
    (h : ∀ a ∈ terms, f a =ᵐ[μ] g a) :
    (fun x => (terms.map (fun a => f a x)).sum) =ᵐ[μ]
      fun x => (terms.map (fun a => g a x)).sum := by
  induction terms with
  | nil => simp
  | cons a terms ih =>
    have ha := h a List.mem_cons_self
    have ht := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
    filter_upwards [ha, ht] with x hx hy
    simp only [List.map_cons, List.sum_cons, hx, hy]

private theorem same_list_strong_representatives {r : ℕ} {μ : Measure Physical} (terms : List Blocks)
    (D : Blocks → Physical → Fiber r) (Dn : Blocks → ℕ → Physical → Fiber r)
    (h : ∀ bs ∈ terms, StrongAt μ 2 (Dn bs) (D bs)) :
    ∃ f : Lp (Fiber r) 2 μ, ∃ fn : ℕ → Lp (Fiber r) 2 μ,
      ((fun x => f x) =ᵐ[μ] fun x => (terms.map (fun bs => D bs x)).sum) ∧
      (∀ n, (fun x => fn n x) =ᵐ[μ] fun x => (terms.map (fun bs => Dn bs n x)).sum) ∧
      Tendsto fn atTop (nhds f) := by
  classical
  have hAll (bs : Blocks) : ∃ (F : Lp (Fiber r) 2 μ) (Fn : ℕ → Lp (Fiber r) 2 μ),
      (bs ∈ terms → (fun x => F x) =ᵐ[μ] D bs) ∧
      (bs ∈ terms → ∀ n, (fun x => Fn n x) =ᵐ[μ] Dn bs n) ∧ Tendsto Fn atTop (nhds F) := by
    by_cases hb : bs ∈ terms
    · have hs := h bs hb
      exact ⟨hs.1.toLp (D bs), fun n => (hs.2.1 n).toLp (Dn bs n), fun _ => hs.1.coeFn_toLp,
        fun _ n => (hs.2.1 n).coeFn_toLp,
        (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (Dn bs) hs.2.1 (D bs) hs.1).mpr hs.2.2⟩
    · exact ⟨0, fun _ => 0, fun ht => (hb ht).elim, fun ht => (hb ht).elim, tendsto_const_nhds⟩
  choose F Fn hF hFn hT using hAll
  refine ⟨(terms.map F).sum, fun n => (terms.map (fun bs => Fn bs n)).sum, ?_, ?_, ?_⟩
  · exact (finite_list_lp_sum_ae μ terms F).trans
      (list_map_eval_congr terms (fun bs x => F bs x) D hF)
  · intro n
    exact (finite_list_lp_sum_ae μ terms (fun bs => Fn bs n)).trans
      (list_map_eval_congr terms (fun bs x => Fn bs n x) (fun bs => Dn bs n) (fun bs hb => hFn bs hb n))
  · exact finite_list_lp_sum_tendsto μ terms Fn F hT

theorem the_same_original_end_ordered_multilinear_terms_converge_strongly_in_physical_l2 :
    OriginalOrderedMultilinearContract := by
  intro r
  dsimp only
  intro μ hμ m hm v jet h₂ h₄ h₈ hTopSlot terms hBounds d dn hOperators
  apply same_list_strong_representatives terms
    (fun bs x => d bs x (fun j => jet (bs.get j) x))
    (fun bs n x => dn bs n x (fun j => v (bs.get j) n x))
  intro bs hb
  have hOrder := (hBounds bs hb).2
  let p (i : Fin bs.length) := slotExponent m (bs.get i)
  have hp (i : Fin bs.length) : 1 ≤ p i := one_le_slotExponent m (bs.get i)
  have hq : 2 ≤ productExponent Finset.univ p := same_blocks_allow_l2 m hm bs hOrder
  obtain ⟨hD, hDn, hUni, C, hC, hBd, hBdn⟩ := hOperators bs hb
  have hOp : StrongAt μ ⊤ (dn bs) (d bs) :=
    bounded_uniform_is_strong_top hD hDn hUni hC hBd hBdn
  apply strongAt_lower_exponent (by norm_num : (0 : ℝ≥0∞) < 2) hq
  apply ordered_eval_strong p hp ((by norm_num : (1 : ℝ≥0∞) ≤ 2).trans hq) hOp
  intro i
  apply same_slot_selected_exponent m v jet h₂ h₄ h₈ hTopSlot
  exact (List.le_sum_of_mem (List.mem_map_of_mem (f := List.length) (show bs.get i ∈ bs from List.getElem_mem i.isLt))).trans hOrder

end KnotHolonomy.ProofExecution20261113.OriginalASDEndOrderedMultilinearTermsHaveStrongLimits
