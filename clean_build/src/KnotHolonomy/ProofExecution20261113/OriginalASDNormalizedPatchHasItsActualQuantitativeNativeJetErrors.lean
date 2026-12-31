import KnotHolonomy.ProofExecution20261113.OriginalASDEndGaugeHasItsSmoothGlobalNormalization
import KnotHolonomy.ProofExecution20261113.OriginalASDEndOrderedMultilinearTermsHaveStrongLimits
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndHasItsNormalizedLocalGaugeJetCore

noncomputable section
open Set Function MeasureTheory Filter ContinuousLinearMap
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open KnotHolonomy.FullContracts20261013.ASDSectors
open scoped _root_.Topology ContDiff MeasureTheory ENNReal InnerProductSpace BigOperators
  Matrix.Norms.Elementwise Pointwise

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedPatchHasItsActualQuantitativeNativeJetErrors

private abbrev V := SU2Model
private abbrev X := ASDWeightedGauge.EndModel
private abbrev E := EuclideanSpace ℝ (Fin 4)
private abbrev op := ASDAdjoint.FrobeniusEnd.toEnd V
private abbrev ofOp := (ASDAdjoint.FrobeniusEnd.operatorEquiv V).symm
private abbrev twoDet (v w : V) : ℂ := v 0 * w 1 - v 1 * w 0
private abbrev OriginalSU2 (a : X) : Prop :=
  (∀ v w : V, inner ℂ (op a v) (op a w) = inner ℂ v w) ∧
    ∀ v w : V, twoDet (op a v) (op a w) = twoDet v w
private abbrev dir (i : Fin 4) : E := EuclideanSpace.single i (1 : ℝ)
private abbrev δ {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (i : Fin 4) (v : E → Y) (x : E) : Y :=
  fderiv ℝ v x (dir i)
private abbrev δword (word : List (Fin 4)) (v : E → X) : E → X := word.foldr δ v
private abbrev insertDir (i : Fin 4) (bs : List (List (Fin 4))) : List (List (List (Fin 4))) :=
  ([i] :: bs) :: List.ofFn (fun j : Fin bs.length => bs.modify j.val (List.cons i))
private abbrev partitions (word : List (Fin 4)) : List (List (List (Fin 4))) :=
  word.foldr (fun i terms => terms.flatMap (insertDir i)) [[]]
private abbrev W (k : ℕ) := Fin k → Fin 4
private abbrev emptyW : W 0 := fun i => Fin.elim0 i
private abbrev Conn := Fin 4 → E → X →L[ℝ] X
private abbrev Tang := E → Fin 4 → Fin 4 → Fin 4 → ℝ

/-! ### Part 1: Ordered partitions and mixed 2/4/8/∞ reciprocal budgets -/

private theorem δword_smooth (v : E → X) (hv : ContDiff ℝ ∞ v) (word : List (Fin 4)) :
    ContDiff ℝ ∞ (δword word v) := by
  induction word with
  | nil => exact hv
  | cons i word ih =>
    change ContDiff ℝ ∞ (fun x => fderiv ℝ (δword word v) x (dir i))
    exact (ih.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω))).clm_apply contDiff_const

private theorem modify_block (i : Fin 4) (bs : List (List (Fin 4))) (j : ℕ) (hj : j < bs.length)
    (hpos : ∀ u ∈ bs, 0 < u.length) :
    (∀ u ∈ bs.modify j (List.cons i), 0 < u.length) ∧
    ((bs.modify j (List.cons i)).map List.length).sum = (bs.map List.length).sum + 1 := by
  induction bs generalizing j with
  | nil => simp at hj
  | cons u bs ih =>
    cases j with
    | zero =>
      constructor
      · intro w hw
        simp only [List.modify_zero_cons, List.mem_cons] at hw
        rcases hw with rfl | hw
        · simp
        · exact hpos w (List.mem_cons_of_mem _ hw)
      · simp only [List.modify_zero_cons, List.map_cons, List.sum_cons, List.length_cons]
        omega
    | succ j =>
      obtain ⟨h₁, h₂⟩ := ih j (by simpa using hj) (fun w hw => hpos w (List.mem_cons_of_mem _ hw))
      constructor
      · intro w hw
        simp only [List.modify_succ_cons, List.mem_cons] at hw
        rcases hw with rfl | hw
        · exact hpos _ List.mem_cons_self
        · exact h₁ _ hw
      · simp only [List.modify_succ_cons, List.map_cons, List.sum_cons, h₂]
        omega

private theorem lengths_of_partition (word : List (Fin 4)) :
    ∀ bs ∈ partitions word,
      (∀ u ∈ bs, 0 < u.length) ∧ (bs.map List.length).sum = word.length := by
  induction word with
  | nil => simp [partitions]
  | cons i word ih =>
    intro bs hbs
    change bs ∈ (partitions word).flatMap (insertDir i) at hbs
    obtain ⟨prior, hprior, hb⟩ := List.mem_flatMap.mp hbs
    obtain ⟨hp, hl⟩ := ih prior hprior
    simp only [insertDir, List.mem_cons] at hb
    rcases hb with rfl | hb
    · constructor
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · simp
        · exact hp u hu
      · simp [hl, Nat.add_comm]
    · obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).mp hb
      obtain ⟨hpos, he⟩ := modify_block i prior j.val j.isLt hp
      exact ⟨hpos, by simp only [he, hl, List.length_cons]⟩

private theorem blocks_length_le_sum (bs : List (List (Fin 4)))
    (hpos : ∀ u ∈ bs, 0 < u.length) : bs.length ≤ (bs.map List.length).sum := by
  induction bs with
  | nil => simp
  | cons u bs ih =>
    have hu : 0 < u.length := hpos u List.mem_cons_self
    have htl := ih (fun w hw => hpos w (List.mem_cons_of_mem _ hw))
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

private theorem partitions_length_le_factorial (word : List (Fin 4)) :
    (partitions word).length ≤ word.length.factorial := by
  induction word with
  | nil => simp [partitions]
  | cons i word ih =>
    change ((partitions word).flatMap (insertDir i)).length ≤ (word.length + 1).factorial
    rw [List.length_flatMap]
    have hBound : ∀ bs ∈ partitions word, (insertDir i bs).length ≤ word.length + 1 := by
      intro bs hbs
      obtain ⟨hpos, hsum⟩ := lengths_of_partition word bs hbs
      have hbl : bs.length ≤ word.length := hsum ▸ blocks_length_le_sum bs hpos
      simp only [insertDir, List.length_cons, List.length_ofFn]
      omega
    have hSum : ((partitions word).map (fun bs => (insertDir i bs).length)).sum ≤
        (partitions word).length * (word.length + 1) := by
      clear ih
      generalize hL : partitions word = L at hBound ⊢
      clear hL
      induction L with
      | nil => simp
      | cons bs L ihL =>
        have h1 : (insertDir i bs).length ≤ word.length + 1 := hBound bs List.mem_cons_self
        have h2 : (L.map (fun b => (insertDir i b).length)).sum ≤ L.length * (word.length + 1) :=
          ihL (fun b hb => hBound b (List.mem_cons_of_mem _ hb))
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        calc
          (insertDir i bs).length + (L.map (fun b => (insertDir i b).length)).sum
              ≤ (word.length + 1) + L.length * (word.length + 1) := Nat.add_le_add h1 h2
          _ = (L.length + 1) * (word.length + 1) := by ring
    calc
      ((partitions word).map (fun bs => (insertDir i bs).length)).sum
          ≤ (partitions word).length * (word.length + 1) := hSum
      _ ≤ word.length.factorial * (word.length + 1) := Nat.mul_le_mul_right _ ih
      _ = (word.length + 1).factorial := by
        rw [Nat.factorial_succ, Nat.mul_comm]

private abbrev expn (m : ℕ) (w : List (Fin 4)) : ℝ≥0∞ :=
  if w.length + 4 ≤ m then ∞ else if w.length + 2 ≤ m then 8 else
    if w.length + 1 ≤ m then 4 else 2

private def expnWeight (m : ℕ) (w : List (Fin 4)) : NNReal :=
  if w.length + 4 ≤ m then 0 else if w.length + 2 ≤ m then (8 : NNReal)⁻¹ else
    if w.length + 1 ≤ m then (4 : NNReal)⁻¹ else (2 : NNReal)⁻¹

private theorem expn_inv (m : ℕ) (w : List (Fin 4)) :
    (expn m w)⁻¹ = (expnWeight m w : ℝ≥0∞) := by
  simp only [expn, expnWeight]
  split_ifs <;> simp [ENNReal.coe_inv]

private theorem reciprocal_expn_budget (m : ℕ) (hm : 4 ≤ m) (w : List (Fin 4)) (hw : w.length ≤ m) :
    expnWeight m w ≤ (w.length : NNReal) / (2 * (m : NNReal)) := by
  apply NNReal.coe_le_coe.mp
  have hmR : (4 : ℝ) ≤ m := by exact_mod_cast hm
  simp only [expnWeight]
  split_ifs with h4 h2 h1
  · positivity
  · push_cast
    apply (le_div_iff₀ (by positivity : 0 < 2 * (m : ℝ))).mpr
    have hLen : (m : ℝ) ≤ (w.length : ℝ) + 3 := by
      exact_mod_cast (show m ≤ w.length + 3 by omega)
    norm_num
    linarith
  · push_cast
    apply (le_div_iff₀ (by positivity : 0 < 2 * (m : ℝ))).mpr
    have hLen : (m : ℝ) ≤ (w.length : ℝ) + 1 := by
      exact_mod_cast (show m ≤ w.length + 1 by omega)
    norm_num
    linarith
  · push_cast
    apply (le_div_iff₀ (by positivity : 0 < 2 * (m : ℝ))).mpr
    have hEq : (w.length : ℝ) = m := by exact_mod_cast (show w.length = m by omega)
    norm_num
    linarith

private theorem sum_block_orders (bs : List (List (Fin 4))) :
    (∑ j : Fin bs.length, (bs.get j).length) = (bs.map List.length).sum := by
  rw [← List.sum_ofFn]
  apply congrArg List.sum
  change List.ofFn (List.length ∘ bs.get) = _
  rw [← List.map_ofFn, List.ofFn_get]

private abbrev productExponent {ι : Type*} (s : Finset ι) (p : ι → ℝ≥0∞) : ℝ≥0∞ :=
  (∑ i ∈ s, (p i)⁻¹)⁻¹

private theorem blocks_allow_l2 (m : ℕ) (hm : 4 ≤ m) (bs : List (List (Fin 4)))
    (hOrder : (bs.map List.length).sum ≤ m) :
    2 ≤ productExponent Finset.univ (fun j : Fin bs.length => expn m (bs.get j)) := by
  have hSum : (∑ j : Fin bs.length, expnWeight m (bs.get j)) ≤ (2 : NNReal)⁻¹ := by
    calc
      _ ≤ ∑ j : Fin bs.length, ((bs.get j).length : NNReal) / (2 * (m : NNReal)) :=
        Finset.sum_le_sum fun j _ =>
          reciprocal_expn_budget m hm (bs.get j)
            ((List.le_sum_of_mem (List.mem_map_of_mem (f := List.length)
              (List.getElem_mem j.isLt))).trans hOrder)
      _ = ((bs.map List.length).sum : NNReal) / (2 * (m : NNReal)) := by
        rw [← Finset.sum_div, ← Nat.cast_sum, sum_block_orders]
      _ ≤ (m : NNReal) / (2 * (m : NNReal)) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hOrder) (by positivity)
      _ = (2 : NNReal)⁻¹ := by
        have hm0 : (m : NNReal) ≠ 0 := by positivity
        field_simp
  apply ENNReal.inv_le_inv.mp
  simp only [productExponent, inv_inv, expn_inv, ← ENNReal.ofNNReal_finsetSum]
  simpa only [ENNReal.coe_inv_two] using ENNReal.coe_le_coe.mpr hSum

/-! ### Part 2: Quantitative Hölder, iterated derivative Lipschitz, and block differences -/

private theorem scalar_holder_seminorm {ν : Measure E}
    {p q t : ℝ≥0∞} [ENNReal.HolderTriple p q t] {f g : E → ℝ}
    (hf : AEStronglyMeasurable f ν) (hg : AEStronglyMeasurable g ν) :
    eLpNorm (fun x => f x * g x) t ν ≤ eLpNorm f p ν * eLpNorm g q ν := by
  simpa only [ENNReal.coe_one, one_mul] using
    eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := p) (q := q) (r := t)
      (· * ·) (1 : NNReal) (by fun_prop) hf hg
      (Eventually.of_forall fun x => by simp [norm_mul])

private theorem product_seminorm_bound {ι : Type*} {ν : Measure E}
    (s : Finset ι) (p : ι → ℝ≥0∞) (u : ι → E → X)
    (hu : ∀ i ∈ s, MemLp (u i) (p i) ν) :
    eLpNorm (fun x => ∏ i ∈ s, ‖u i x‖) (productExponent s p) ν ≤
      ∏ i ∈ s, eLpNorm (u i) (p i) ν := by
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
    have hs := MemLp.fun_prod (μ := ν) (s := s) (p := p) (fun j hj => (hus j hj).norm)
    rw [Finset.prod_cons]
    simp only [Finset.prod_cons]
    calc
      _ ≤ eLpNorm (fun x => ‖u i x‖) (p i) ν *
          eLpNorm (fun x => ∏ j ∈ s, ‖u j x‖) q ν :=
        scalar_holder_seminorm hui.aestronglyMeasurable.norm hs.aestronglyMeasurable
      _ ≤ _ := by
        rw [eLpNorm_norm _ hui.aestronglyMeasurable]
        gcongr
        exact ih hus

private theorem continuous_multilinear_comp {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {ι : Type*} [Fintype ι] {D : E → ContinuousMultilinearMap ℝ (fun _ : ι => Y) Y}
    {f : ι → E → Y} (hD : Continuous D) (hf : ∀ i, Continuous (f i)) :
    Continuous (fun x => D x (fun i => f i x)) := by
  have hEval : Continuous (fun w : ContinuousMultilinearMap ℝ (fun _ : ι => Y) Y × (ι → Y) =>
      w.1 w.2) := by fun_prop
  exact hEval.comp (hD.prodMk (continuous_pi hf))

private theorem ae_mul_prod_bound {ι : Type*} [Fintype ι] {ν : Measure E}
    (p : ι → ℝ≥0∞) {F : E → X} (hFA : AEStronglyMeasurable F ν)
    (f : ι → E → X) (hf : ∀ i, MemLp (f i) (p i) ν)
    {c : ℝ} (hAE : ∀ᵐ x ∂ν, ‖F x‖ ≤ c * ∏ i, ‖f i x‖) :
    MemLp F (productExponent Finset.univ p) ν ∧
    eLpNorm F (productExponent Finset.univ p) ν ≤
      ENNReal.ofReal c * ∏ i, eLpNorm (f i) (p i) ν := by
  let q := productExponent Finset.univ p
  let G (x : E) := ∏ i, ‖f i x‖
  have hG : MemLp G q ν := MemLp.fun_prod (fun i _ => (hf i).norm)
  have hGnn (x : E) : 0 ≤ G x := Finset.prod_nonneg fun i _ => norm_nonneg _
  have hAEnorm : ∀ᵐ x ∂ν, ‖F x‖ ≤ c * ‖G x‖ :=
    hAE.mono fun x hx => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hGnn x)] using hx
  refine ⟨hG.of_le_mul hFA hAEnorm, ?_⟩
  calc
    eLpNorm F q ν ≤ ENNReal.ofReal c * eLpNorm G q ν :=
      eLpNorm_le_mul_eLpNorm_of_ae_le_mul hFA hAEnorm q
    _ ≤ ENNReal.ofReal c * ∏ i, eLpNorm (f i) (p i) ν := by
      gcongr
      exact product_seminorm_bound Finset.univ p f (fun i _ => hf i)

private theorem eLpNorm_two_le_of_ge {ν : Measure E} [IsFiniteMeasure ν]
    {q : ℝ≥0∞} (hq : 2 ≤ q) {f : E → X} (hf : AEStronglyMeasurable f ν) :
    eLpNorm f 2 ν ≤ eLpNorm f q ν * ENNReal.ofReal (max 1 (ν Set.univ).toReal) := by
  have hStep := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq hf
  let r : ℝ := 1 / (2 : ℝ≥0∞).toReal - 1 / q.toReal
  have hr0 : 0 ≤ r := by
    dsimp only [r]
    rw [sub_nonneg]
    by_cases hqt : q = ⊤
    · simp [hqt]
    · have h2q : (2 : ℝ) ≤ q.toReal := by
        simpa using ENNReal.toReal_mono hqt hq
      have hqpos : (0 : ℝ) < q.toReal := by linarith
      rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num]
      exact one_div_le_one_div_of_le (by norm_num) h2q
  have hr1 : r ≤ 1 := by
    dsimp only [r]
    have hnn : 0 ≤ 1 / q.toReal := by positivity
    rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num]
    linarith
  have hFin : ν Set.univ ≠ ⊤ := measure_ne_top ν Set.univ
  have hPow : ν Set.univ ^ r ≤ ENNReal.ofReal (max 1 (ν Set.univ).toReal) := by
    have hMaxEq : ENNReal.ofReal (max 1 (ν Set.univ).toReal) = max 1 (ν Set.univ) := by
      rw [ENNReal.ofReal_max, ENNReal.ofReal_one, ENNReal.ofReal_toReal hFin]
    rw [hMaxEq]
    rcases le_total (ν Set.univ) 1 with ha | ha
    · calc
        ν Set.univ ^ r ≤ (1 : ℝ≥0∞) ^ r := ENNReal.rpow_le_rpow ha hr0
        _ = 1 := ENNReal.one_rpow r
        _ ≤ max 1 (ν Set.univ) := le_max_left _ _
    · calc
        ν Set.univ ^ r ≤ ν Set.univ ^ (1 : ℝ) := ENNReal.rpow_le_rpow_of_exponent_le ha hr1
        _ = ν Set.univ := ENNReal.rpow_one _
        _ ≤ max 1 (ν Set.univ) := le_max_right _ _
  exact hStep.trans (by gcongr)

private theorem iteratedFDeriv_ball_bounds {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] (R : Y → Y) (hR : ContDiff ℝ ∞ R) (m : ℕ) (B : ℝ) :
    ∃ K_R : ℝ, 1 ≤ K_R ∧ ∀ n : ℕ, n ≤ m →
      (∀ a : Y, ‖a‖ ≤ B → ‖iteratedFDeriv ℝ n R a‖ ≤ K_R) ∧
      (∀ a b : Y, ‖a‖ ≤ B → ‖b‖ ≤ B →
        ‖iteratedFDeriv ℝ n R a - iteratedFDeriv ℝ n R b‖ ≤ K_R * ‖a - b‖) := by
  let S : Set Y := Metric.closedBall (0 : Y) B
  have hCompact : IsCompact S := isCompact_closedBall (0 : Y) B
  have hConvex : Convex ℝ S := convex_closedBall (0 : Y) B
  have hOne (n : ℕ) : ∃ K : ℝ, 1 ≤ K ∧
      (∀ a ∈ S, ‖iteratedFDeriv ℝ n R a‖ ≤ K) ∧
      (∀ a ∈ S, ∀ b ∈ S,
        ‖iteratedFDeriv ℝ n R a - iteratedFDeriv ℝ n R b‖ ≤ K * ‖a - b‖) := by
    have hCont : Continuous (iteratedFDeriv ℝ n R) :=
      hR.continuous_iteratedFDeriv (by simp)
    have hContSucc : Continuous (iteratedFDeriv ℝ (n + 1) R) :=
      hR.continuous_iteratedFDeriv (by simp)
    have hDiff : Differentiable ℝ (iteratedFDeriv ℝ n R) :=
      hR.differentiable_iteratedFDeriv
        (ENat.natCast_lt_of_coe_top_le_withTop (N := (∞ : ℕ∞ω)) le_rfl n)
    have hNormFderiv (x : Y) :
        ‖fderiv ℝ (iteratedFDeriv ℝ n R) x‖ ≤ ‖iteratedFDeriv ℝ (n + 1) R x‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
      refine ContinuousMultilinearMap.opNorm_le_bound
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun u => ?_
      let args : Fin (n + 1) → Y := Fin.cons v u
      have hEq : (fderiv ℝ (iteratedFDeriv ℝ n R) x v) u =
          iteratedFDeriv ℝ (n + 1) R x args := by
        simpa only [args, Fin.cons_zero, Fin.tail_cons] using
          (iteratedFDeriv_succ_apply_left (𝕜 := ℝ) (f := R) (x := x) (n := n) args).symm
      rw [hEq]
      calc
        ‖iteratedFDeriv ℝ (n + 1) R x args‖
            ≤ ‖iteratedFDeriv ℝ (n + 1) R x‖ * ∏ i : Fin (n + 1), ‖args i‖ :=
          (iteratedFDeriv ℝ (n + 1) R x).le_opNorm args
        _ = ‖iteratedFDeriv ℝ (n + 1) R x‖ * (‖v‖ * ∏ i : Fin n, ‖u i‖) := by
          rw [Fin.prod_univ_succ]
          simp only [args, Fin.cons_zero, Fin.cons_succ]
        _ = ‖iteratedFDeriv ℝ (n + 1) R x‖ * ‖v‖ * ∏ i : Fin n, ‖u i‖ := by ring
    obtain ⟨M, hM⟩ := hCompact.bddAbove_image hCont.norm.continuousOn
    obtain ⟨L, hL⟩ := hCompact.bddAbove_image hContSucc.norm.continuousOn
    let K := max 1 (max M L)
    refine ⟨K, le_max_left _ _,
      fun a ha => (hM (mem_image_of_mem _ ha)).trans ((le_max_left M L).trans (le_max_right 1 _)),
      fun a ha b hb => ?_⟩
    exact hConvex.norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => hDiff.differentiableAt)
      (fun x hx => (hNormFderiv x).trans
        ((hL (mem_image_of_mem _ hx)).trans ((le_max_right M L).trans (le_max_right 1 _))))
      hb ha
  choose K hK1 hKM hKL using hOne
  let K_R : ℝ := 1 + ∑ n ∈ Finset.range (m + 1), K n
  have hKnn (n : ℕ) : 0 ≤ K n := by linarith [hK1 n]
  have hSum_nn : 0 ≤ ∑ n ∈ Finset.range (m + 1), K n :=
    Finset.sum_nonneg fun n _ => hKnn n
  have hLe (n : ℕ) (hn : n ≤ m) : K n ≤ K_R := by
    have hSingle : K n ≤ ∑ j ∈ Finset.range (m + 1), K j :=
      Finset.single_le_sum (fun j _ => hKnn j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
    dsimp only [K_R]
    linarith
  refine ⟨K_R, by dsimp only [K_R]; linarith, fun n hn => ⟨fun a ha => ?_, fun a b ha hb => ?_⟩⟩
  · have haS : a ∈ S := by simpa [S, Metric.mem_closedBall, dist_zero_right] using ha
    exact (hKM n a haS).trans (hLe n hn)
  · have haS : a ∈ S := by simpa [S, Metric.mem_closedBall, dist_zero_right] using ha
    have hbS : b ∈ S := by simpa [S, Metric.mem_closedBall, dist_zero_right] using hb
    exact (hKL n a haS b hbS).trans (mul_le_mul_of_nonneg_right (hLe n hn) (norm_nonneg _))

private theorem list_sum_memLp {α : Type*} {ν : Measure E}
    (L : List α) (g : α → E → X) (hg : ∀ a ∈ L, MemLp (g a) 2 ν) :
    MemLp (fun x => (L.map (fun a => g a x)).sum) 2 ν := by
  induction L with
  | nil => exact MemLp.zero
  | cons a L ih =>
    exact (hg a List.mem_cons_self).add (ih fun b hb => hg b (List.mem_cons_of_mem _ hb))

private theorem list_sum_memLp_and_eLpNorm {α : Type*} {ν : Measure E}
    (L : List α) (g : α → E → X) {c : ℝ} (hc : 0 ≤ c)
    (hg : ∀ a ∈ L, MemLp (g a) 2 ν ∧ eLpNorm (g a) 2 ν ≤ ENNReal.ofReal c) :
    MemLp (fun x => (L.map (fun a => g a x)).sum) 2 ν ∧
    eLpNorm (fun x => (L.map (fun a => g a x)).sum) 2 ν ≤
      ENNReal.ofReal ((L.length : ℝ) * c) := by
  induction L with
  | nil =>
    simp only [List.map_nil, List.sum_nil, List.length_nil, Nat.cast_zero, zero_mul,
      ENNReal.ofReal_zero]
    exact ⟨MemLp.zero, by rw [show (fun _ : E => (0 : X)) = 0 from rfl, eLpNorm_zero]⟩
  | cons a L ih =>
    have ha := hg a List.mem_cons_self
    have htl := ih (fun b hb => hg b (List.mem_cons_of_mem _ hb))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
    refine ⟨ha.1.add htl.1, ?_⟩
    calc
      eLpNorm (fun x => g a x + (L.map (fun b => g b x)).sum) 2 ν
          ≤ eLpNorm (g a) 2 ν + eLpNorm (fun x => (L.map (fun b => g b x)).sum) 2 ν :=
        eLpNorm_add_le (by norm_num)
      _ ≤ ENNReal.ofReal c + ENNReal.ofReal ((L.length : ℝ) * c) :=
        add_le_add ha.2 htl.2
      _ = ENNReal.ofReal (((L.length : ℝ) + 1) * c) := by
        rw [← ENNReal.ofReal_add hc (mul_nonneg (Nat.cast_nonneg _) hc)]
        congr 1
        ring

private theorem block_term_quantitative_error {Q : Set E} {μ : Measure E} [IsFiniteMeasure μ]
    (hQ : IsCompact Q) {R : X → X} (hR : ContDiff ℝ ∞ R)
    {m : ℕ} (hm : 4 ≤ m) {B : ℝ} (hB : 1 ≤ B)
    {K_R : ℝ} (hK1 : 1 ≤ K_R)
    (hK : ∀ n : ℕ, n ≤ m →
      (∀ a : X, ‖a‖ ≤ B → ‖iteratedFDeriv ℝ n R a‖ ≤ K_R) ∧
      (∀ a b : X, ‖a‖ ≤ B → ‖b‖ ≤ B →
        ‖iteratedFDeriv ℝ n R a - iteratedFDeriv ℝ n R b‖ ≤ K_R * ‖a - b‖))
    {v w : E → X} {ε : ℝ} (hε : 0 ≤ ε)
    (hvS : ContDiff ℝ ∞ v) (hvQ : ∀ x ∈ Q, ‖v x‖ ≤ B)
    (hvLp : ∀ u : List (Fin 4), u.length ≤ m →
      MemLp (δword u v) (expn m u) (μ.restrict Q) ∧
      eLpNorm (δword u v) (expn m u) (μ.restrict Q) ≤ ENNReal.ofReal B)
    (hwS : ContDiff ℝ ∞ w) (hwQ : ∀ x ∈ Q, ‖w x‖ ≤ B)
    (hwLp : ∀ u : List (Fin 4), u.length ≤ m →
      MemLp (δword u w) (expn m u) (μ.restrict Q) ∧
      eLpNorm (δword u w) (expn m u) (μ.restrict Q) ≤ ENNReal.ofReal B)
    (hCloseQ : ∀ x ∈ Q, ‖v x - w x‖ ≤ ε)
    (hCloseLp : ∀ u : List (Fin 4), u.length ≤ m →
      eLpNorm (fun x => δword u v x - δword u w x) (expn m u) (μ.restrict Q) ≤ ENNReal.ofReal ε)
    (bs : List (List (Fin 4))) (hpos : ∀ u ∈ bs, 0 < u.length)
    (hOrder : (bs.map List.length).sum ≤ m) :
    let ν := μ.restrict Q
    let M_ν := max 1 (ν Set.univ).toReal
    let bv := fun x : E => iteratedFDeriv ℝ bs.length R (v x) (fun j => δword (bs.get j) v x)
    let bw := fun x : E => iteratedFDeriv ℝ bs.length R (w x) (fun j => δword (bs.get j) w x)
    MemLp bv 2 ν ∧ MemLp bw 2 ν ∧
    eLpNorm (fun x => bv x - bw x) 2 ν ≤
      ENNReal.ofReal ((((m : ℝ) + 1) * K_R * B ^ m * M_ν) * ε) := by
  intro ν M_ν bv bw
  have hbl : bs.length ≤ m := (blocks_length_le_sum bs hpos).trans hOrder
  have hlen (j : Fin bs.length) : (bs.get j).length ≤ m :=
    (List.le_sum_of_mem (List.mem_map_of_mem (f := List.length) (List.getElem_mem j.isLt))).trans hOrder
  let p : Fin bs.length → ℝ≥0∞ := fun j => expn m (bs.get j)
  let q := productExponent Finset.univ p
  have hq2 : 2 ≤ q := blocks_allow_l2 m hm bs hOrder
  have hq1 : 1 ≤ q := (by norm_num : (1 : ℝ≥0∞) ≤ 2).trans hq2
  have hKnn : 0 ≤ K_R := by linarith
  have hBnn : 0 ≤ B := by linarith
  have hMnn : 0 ≤ M_ν := by positivity
  let dv : E → ContinuousMultilinearMap ℝ (fun _ : Fin bs.length => X) X :=
    fun x => iteratedFDeriv ℝ bs.length R (v x)
  let dw : E → ContinuousMultilinearMap ℝ (fun _ : Fin bs.length => X) X :=
    fun x => iteratedFDeriv ℝ bs.length R (w x)
  have hContR : Continuous (iteratedFDeriv ℝ bs.length R) :=
    hR.continuous_iteratedFDeriv (by simp)
  have hdvC : Continuous dv := hContR.comp hvS.continuous
  have hdwC : Continuous dw := hContR.comp hwS.continuous
  have hQae : ∀ᵐ x ∂ν, x ∈ Q := ae_restrict_mem hQ.measurableSet
  let fv : Fin bs.length → E → X := fun j => δword (bs.get j) v
  let fw : Fin bs.length → E → X := fun j => δword (bs.get j) w
  have hfvC (j : Fin bs.length) : Continuous (fv j) :=
    (δword_smooth v hvS (bs.get j)).continuous
  have hfwC (j : Fin bs.length) : Continuous (fw j) :=
    (δword_smooth w hwS (bs.get j)).continuous
  have hbvC : Continuous bv := continuous_multilinear_comp hdvC hfvC
  have hbwC : Continuous bw := continuous_multilinear_comp hdwC hfwC
  have hbvQ := ae_mul_prod_bound p hbvC.aestronglyMeasurable fv
    (fun j => (hvLp (bs.get j) (hlen j)).1) (c := K_R)
    (hQae.mono fun x hx =>
      ((dv x).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right ((hK bs.length hbl).1 (v x) (hvQ x hx))
          (Finset.prod_nonneg fun _ _ => norm_nonneg _)))
  have hbwQ := ae_mul_prod_bound p hbwC.aestronglyMeasurable fw
    (fun j => (hwLp (bs.get j) (hlen j)).1) (c := K_R)
    (hQae.mono fun x hx =>
      ((dw x).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right ((hK bs.length hbl).1 (w x) (hwQ x hx))
          (Finset.prod_nonneg fun _ _ => norm_nonneg _)))
  have hbv2 : MemLp bv 2 ν := hbvQ.1.mono_exponent hq2
  have hbw2 : MemLp bw 2 ν := hbwQ.1.mono_exponent hq2
  refine ⟨hbv2, hbw2, ?_⟩
  let left : E → X := fun x => (dv x - dw x) (fun j => fv j x)
  have hLeftC : Continuous left := continuous_multilinear_comp (hdvC.sub hdwC) hfvC
  have hLeftEval := ae_mul_prod_bound p hLeftC.aestronglyMeasurable fv
    (fun j => (hvLp (bs.get j) (hlen j)).1) (c := K_R * ε)
    (hQae.mono fun x hx =>
      ((dv x - dw x).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right
          (((hK bs.length hbl).2 (v x) (w x) (hvQ x hx) (hwQ x hx)).trans
            (mul_le_mul_of_nonneg_left (hCloseQ x hx) hKnn))
          (Finset.prod_nonneg fun _ _ => norm_nonneg _)))
  have hBpow : (∏ _j : Fin bs.length, ENNReal.ofReal B) ≤ ENNReal.ofReal (B ^ m) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow hBnn]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ hB hbl)
  have hLeftNorm : eLpNorm left q ν ≤ ENNReal.ofReal (K_R * B ^ m * ε) := by
    calc
      eLpNorm left q ν ≤ ENNReal.ofReal (K_R * ε) * ∏ j, eLpNorm (fv j) (p j) ν :=
        hLeftEval.2
      _ ≤ ENNReal.ofReal (K_R * ε) * ∏ _j : Fin bs.length, ENNReal.ofReal B := by
        gcongr with j _
        exact (hvLp (bs.get j) (hlen j)).2
      _ ≤ ENNReal.ofReal (K_R * ε) * ENNReal.ofReal (B ^ m) := by gcongr
      _ = ENNReal.ofReal (K_R * B ^ m * ε) := by
        rw [← ENNReal.ofReal_mul (mul_nonneg hKnn hε)]
        congr 1
        ring
  let slot (i j : Fin bs.length) (x : E) : X :=
    if j < i then fv j x else if j = i then fv j x - fw j x else fw j x
  have hSlotC (i j : Fin bs.length) : Continuous (slot i j) := by
    dsimp only [slot]
    split_ifs
    · exact hfvC j
    · exact (hfvC j).sub (hfwC j)
    · exact hfwC j
  have hSlotMem (i j : Fin bs.length) : MemLp (slot i j) (p j) ν := by
    dsimp only [slot]
    split_ifs
    · exact (hvLp (bs.get j) (hlen j)).1
    · exact (hvLp (bs.get j) (hlen j)).1.sub (hwLp (bs.get j) (hlen j)).1
    · exact (hwLp (bs.get j) (hlen j)).1
  have hSlotNorm (i j : Fin bs.length) :
      eLpNorm (slot i j) (p j) ν ≤ if j = i then ENNReal.ofReal ε else ENNReal.ofReal B := by
    dsimp only [slot]
    by_cases hlt : j < i
    · simp only [hlt, ite_true, hlt.ne, ite_false]
      exact (hvLp (bs.get j) (hlen j)).2
    · by_cases heq : j = i
      · subst heq
        simp only [lt_irrefl, ite_false, ite_true]
        exact hCloseLp (bs.get j) (hlen j)
      · simp only [hlt, ite_false, heq]
        exact (hwLp (bs.get j) (hlen j)).2
  let right (i : Fin bs.length) (x : E) : X := dw x (fun j => slot i j x)
  have hRightC (i : Fin bs.length) : Continuous (right i) :=
    continuous_multilinear_comp hdwC (hSlotC i)
  have hRightEval (i : Fin bs.length) :=
    ae_mul_prod_bound p (hRightC i).aestronglyMeasurable (slot i) (hSlotMem i) (c := K_R)
      (hQae.mono fun x hx =>
        ((dw x).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right ((hK bs.length hbl).1 (w x) (hwQ x hx))
            (Finset.prod_nonneg fun _ _ => norm_nonneg _)))
  have hRightNorm (i : Fin bs.length) :
      eLpNorm (right i) q ν ≤ ENNReal.ofReal (K_R * B ^ m * ε) := by
    have hProd : (∏ j : Fin bs.length,
        (if j = i then ENNReal.ofReal ε else ENNReal.ofReal B)) ≤
        ENNReal.ofReal (B ^ m * ε) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [ite_true]
      have hErase : (∏ j ∈ Finset.univ.erase i,
          if j = i then ENNReal.ofReal ε else ENNReal.ofReal B) =
          ENNReal.ofReal (B ^ (bs.length - 1)) := by
        calc
          (∏ j ∈ Finset.univ.erase i,
              if j = i then ENNReal.ofReal ε else ENNReal.ofReal B)
              = ∏ _j ∈ Finset.univ.erase i, ENNReal.ofReal B :=
            Finset.prod_congr rfl fun j hj => by simp only [(Finset.mem_erase.mp hj).1, ite_false]
          _ = ENNReal.ofReal (B ^ (bs.length - 1)) := by
            rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
              Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow hBnn]
      rw [hErase, ← ENNReal.ofReal_mul hε, mul_comm ε]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB ((Nat.sub_le _ _).trans hbl)) hε)
    calc
      eLpNorm (right i) q ν ≤ ENNReal.ofReal K_R * ∏ j, eLpNorm (slot i j) (p j) ν :=
        (hRightEval i).2
      _ ≤ ENNReal.ofReal K_R * ∏ j : Fin bs.length,
            (if j = i then ENNReal.ofReal ε else ENNReal.ofReal B) := by
        gcongr with j _
        exact hSlotNorm i j
      _ ≤ ENNReal.ofReal K_R * ENNReal.ofReal (B ^ m * ε) := by gcongr
      _ = ENNReal.ofReal (K_R * B ^ m * ε) := by
        rw [← ENNReal.ofReal_mul hKnn]
        congr 1
        ring
  have hDiffEq : (fun x => bv x - bw x) = fun x => left x + ∑ i : Fin bs.length, right i x := by
    funext x
    have hTel : dw x (fun j => fv j x) - dw x (fun j => fw j x) =
        ∑ i : Fin bs.length, right i x := by
      simpa only [Finset.piecewise_univ, Finset.mem_univ, ite_true, right, slot,
        ContinuousMultilinearMap.coe_coe] using
        (dw x).toMultilinearMap.map_piecewise_sub_map_piecewise
          (fun j => fv j x) (fun j => fw j x) (fun j => fw j x) Finset.univ
    rw [← hTel]
    change dv x (fun j => fv j x) - dw x (fun j => fw j x) =
      (dv x (fun j => fv j x) - dw x (fun j => fv j x)) +
        (dw x (fun j => fv j x) - dw x (fun j => fw j x))
    abel
  have hSumNorm : eLpNorm (fun x => ∑ i : Fin bs.length, right i x) q ν ≤
      ENNReal.ofReal ((bs.length : ℝ) * (K_R * B ^ m * ε)) := by
    have hEval : (fun x => ∑ i : Fin bs.length, right i x) = ∑ i : Fin bs.length, right i := by
      funext x
      simp only [Finset.sum_apply]
    rw [hEval]
    calc
      eLpNorm (∑ i : Fin bs.length, right i) q ν ≤ ∑ i : Fin bs.length, eLpNorm (right i) q ν :=
        eLpNorm_sum_le hq1
      _ ≤ ∑ _i : Fin bs.length, ENNReal.ofReal (K_R * B ^ m * ε) :=
        Finset.sum_le_sum fun i _ => hRightNorm i
      _ = ENNReal.ofReal ((bs.length : ℝ) * (K_R * B ^ m * ε)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hQNorm : eLpNorm (fun x => bv x - bw x) q ν ≤
      ENNReal.ofReal (((m : ℝ) + 1) * K_R * B ^ m * ε) := by
    rw [hDiffEq]
    calc
      eLpNorm (fun x => left x + ∑ i : Fin bs.length, right i x) q ν
          ≤ eLpNorm left q ν + eLpNorm (fun x => ∑ i : Fin bs.length, right i x) q ν :=
        eLpNorm_add_le hq1
      _ ≤ ENNReal.ofReal (K_R * B ^ m * ε) +
            ENNReal.ofReal ((bs.length : ℝ) * (K_R * B ^ m * ε)) :=
        add_le_add hLeftNorm hSumNorm
      _ = ENNReal.ofReal (((bs.length : ℝ) + 1) * (K_R * B ^ m * ε)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
      _ ≤ ENNReal.ofReal (((m : ℝ) + 1) * K_R * B ^ m * ε) := by
        apply ENNReal.ofReal_le_ofReal
        have hblR : (bs.length : ℝ) ≤ (m : ℝ) := by exact_mod_cast hbl
        have hfac : 0 ≤ K_R * B ^ m * ε := by positivity
        nlinarith
  calc
    eLpNorm (fun x => bv x - bw x) 2 ν
        ≤ eLpNorm (fun x => bv x - bw x) q ν * ENNReal.ofReal M_ν :=
      eLpNorm_two_le_of_ge hq2 (hbv2.aestronglyMeasurable.sub hbw2.aestronglyMeasurable)
    _ ≤ ENNReal.ofReal (((m : ℝ) + 1) * K_R * B ^ m * ε) * ENNReal.ofReal M_ν := by gcongr
    _ = ENNReal.ofReal ((((m : ℝ) + 1) * K_R * B ^ m * M_ν) * ε) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

private theorem ordered_jet_quantitative_error {Q : Set E} {μ : Measure E} [IsFiniteMeasure μ]
    (hQ : IsCompact Q) {R : X → X} (hR : ContDiff ℝ ∞ R)
    (hChain : ∀ (v : E → X), ContDiff ℝ ∞ v →
      ∀ (word : List (Fin 4)) (x : E),
        δword word (R ∘ v) x =
          ((partitions word).map (fun bs =>
            iteratedFDeriv ℝ bs.length R (v x) (fun j => δword (bs.get j) v x))).sum)
    {m : ℕ} (hm : 4 ≤ m) {B : ℝ} (hB : 1 ≤ B) :
    let ν := μ.restrict Q
    ∃ C_ord : ℝ, 0 < C_ord ∧
      ∀ (v w : E → X) (ε : ℝ), 0 ≤ ε →
        ContDiff ℝ ∞ v → (∀ x ∈ Q, ‖v x‖ ≤ B) →
        (∀ u : List (Fin 4), u.length ≤ m →
          MemLp (δword u v) (expn m u) ν ∧ eLpNorm (δword u v) (expn m u) ν ≤ ENNReal.ofReal B) →
        ContDiff ℝ ∞ w → (∀ x ∈ Q, ‖w x‖ ≤ B) →
        (∀ u : List (Fin 4), u.length ≤ m →
          MemLp (δword u w) (expn m u) ν ∧ eLpNorm (δword u w) (expn m u) ν ≤ ENNReal.ofReal B) →
        (∀ x ∈ Q, ‖v x - w x‖ ≤ ε) →
        (∀ u : List (Fin 4), u.length ≤ m →
          eLpNorm (fun x => δword u v x - δword u w x) (expn m u) ν ≤ ENNReal.ofReal ε) →
        ∀ (word : List (Fin 4)), word.length ≤ m →
          MemLp (δword word (R ∘ v)) 2 ν ∧ MemLp (δword word (R ∘ w)) 2 ν ∧
          eLpNorm (fun x => δword word (R ∘ v) x - δword word (R ∘ w) x) 2 ν ≤
            ENNReal.ofReal (C_ord * ε) := by
  intro ν
  obtain ⟨K_R, hK1, hK⟩ := iteratedFDeriv_ball_bounds R hR m B
  let M_ν : ℝ := max 1 (ν Set.univ).toReal
  let C_blk : ℝ := ((m : ℝ) + 1) * K_R * B ^ m * M_ν
  let C_ord : ℝ := (m.factorial : ℝ) * C_blk
  have hMpos : 0 < M_ν := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hKpos : 0 < K_R := by linarith
  have hBpos : 0 < B := by linarith
  have hCblk_pos : 0 < C_blk := by positivity
  have hCord_pos : 0 < C_ord := mul_pos (by exact_mod_cast Nat.factorial_pos m) hCblk_pos
  refine ⟨C_ord, hCord_pos, fun v w ε hε hvS hvQ hvLp hwS hwQ hwLp hCloseQ hCloseLp word hword => ?_⟩
  let bv (bs : List (List (Fin 4))) (x : E) : X :=
    iteratedFDeriv ℝ bs.length R (v x) (fun j => δword (bs.get j) v x)
  let bw (bs : List (List (Fin 4))) (x : E) : X :=
    iteratedFDeriv ℝ bs.length R (w x) (fun j => δword (bs.get j) w x)
  have hEach (bs : List (List (Fin 4))) (hbs : bs ∈ partitions word) :
      MemLp (bv bs) 2 ν ∧ MemLp (bw bs) 2 ν ∧
      eLpNorm (fun x => bv bs x - bw bs x) 2 ν ≤ ENNReal.ofReal (C_blk * ε) := by
    obtain ⟨hpos, hsum⟩ := lengths_of_partition word bs hbs
    exact block_term_quantitative_error hQ hR hm hB hK1 hK hε
      hvS hvQ hvLp hwS hwQ hwLp hCloseQ hCloseLp bs hpos (hsum.le.trans hword)
  have hEvV : δword word (R ∘ v) = fun x => ((partitions word).map (fun bs => bv bs x)).sum :=
    funext (hChain v hvS word)
  have hEvW : δword word (R ∘ w) = fun x => ((partitions word).map (fun bs => bw bs x)).sum :=
    funext (hChain w hwS word)
  have hMemV : MemLp (δword word (R ∘ v)) 2 ν := by
    rw [hEvV]
    exact list_sum_memLp (partitions word) bv (fun bs hbs => (hEach bs hbs).1)
  have hMemW : MemLp (δword word (R ∘ w)) 2 ν := by
    rw [hEvW]
    exact list_sum_memLp (partitions word) bw (fun bs hbs => (hEach bs hbs).2.1)
  have hDiffSum : (fun x => δword word (R ∘ v) x - δword word (R ∘ w) x) =
      fun x => ((partitions word).map (fun bs => bv bs x - bw bs x)).sum := by
    funext x
    rw [hEvV, hEvW]
    generalize partitions word = L
    induction L with
    | nil => simp
    | cons a L ih =>
      simp only [List.map_cons, List.sum_cons, ← ih]
      abel
  have hListBound := list_sum_memLp_and_eLpNorm (partitions word) (fun bs x => bv bs x - bw bs x)
    (mul_nonneg hCblk_pos.le hε)
    (fun bs hbs => ⟨(hEach bs hbs).1.sub (hEach bs hbs).2.1, (hEach bs hbs).2.2⟩)
  refine ⟨hMemV, hMemW, ?_⟩
  rw [hDiffSum]
  refine hListBound.2.trans (ENNReal.ofReal_le_ofReal ?_)
  have hLenLe : ((partitions word).length : ℝ) ≤ (m.factorial : ℝ) := by
    exact_mod_cast (partitions_length_le_factorial word).trans (Nat.factorial_le hword)
  have hnn : 0 ≤ C_blk * ε := mul_nonneg hCblk_pos.le hε
  calc
    ((partitions word).length : ℝ) * (C_blk * ε)
        ≤ (m.factorial : ℝ) * (C_blk * ε) := mul_le_mul_of_nonneg_right hLenLe hnn
    _ = C_ord * ε := by dsimp only [C_ord]; ring

/-! ### Part 3: Native covariant derivative and finite triangular formula on `(Q, O, ν)` -/

private def covD (A : Conn) (Γ : Tang) : (k : ℕ) → (E → X) → W k → E → X
  | 0, f, _ => f
  | k + 1, f, w => fun x =>
      δ (w 0) (covD A Γ k f (Fin.tail w)) x + A (w 0) x (covD A Γ k f (Fin.tail w) x) -
        ∑ l : Fin k, ∑ i : Fin 4,
          Γ x (w 0) (Fin.tail w l) i • covD A Γ k f (Function.update (Fin.tail w) l i) x

private inductive JetFormula where
  | slot (k : ℕ) (w : W k)
  | add (p q : JetFormula)
  | smul (c : E → ℝ) (p : JetFormula)
  | apply (a : E → X →L[ℝ] X) (p : JetFormula)
  | sum (n : ℕ) (p : Fin n → JetFormula)

private def JetFormula.eval : JetFormula → (∀ k, W k → E → X) → E → X
  | .slot k w, T => T k w
  | .add p q, T => fun x => p.eval T x + q.eval T x
  | .smul c p, T => fun x => c x • p.eval T x
  | .apply a p, T => fun x => a x (p.eval T x)
  | .sum n p, T => fun x => ∑ j : Fin n, (p j).eval T x

private theorem JetFormula.eval_sub (p : JetFormula) (T S : ∀ k, W k → E → X) (x : E) :
    p.eval T x - p.eval S x = p.eval (fun k w y => T k w y - S k w y) x := by
  induction p with
  | slot k w => rfl
  | add p q ihp ihq =>
    simp only [JetFormula.eval]
    rw [← ihp, ← ihq]
    abel
  | smul c p ih =>
    simp only [JetFormula.eval, ← ih, smul_sub]
  | apply a p ih =>
    simp only [JetFormula.eval, ← ih, map_sub]
  | sum n p ih =>
    simp only [JetFormula.eval, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => ih j

private inductive JetLegal (O : Set E) (n : ℕ) : JetFormula → Prop where
  | slot (k : ℕ) (w : W k) (hk : k ≤ n) : JetLegal O n (.slot k w)
  | add {p q} : JetLegal O n p → JetLegal O n q → JetLegal O n (.add p q)
  | smul {c p} : ContDiffOn ℝ ∞ c O → JetLegal O n p → JetLegal O n (.smul c p)
  | apply {a p} : ContDiffOn ℝ ∞ a O → JetLegal O n p → JetLegal O n (.apply a p)
  | sum {s : ℕ} {p : Fin s → JetFormula} :
      (∀ j, JetLegal O n (p j)) → JetLegal O n (.sum s p)

private theorem derivative_smooth_on {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {O : Set E} (hO : IsOpen O) {f : E → F} (hf : ContDiffOn ℝ ∞ f O) (i : Fin 4) :
    ContDiffOn ℝ ∞ (δ i f) O :=
  (hf.fderiv_of_isOpen hO (by simp : (∞ : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω))).clm_apply contDiffOn_const

private def JetFormula.deriv (step : Fin 4 → (k : ℕ) → W k → JetFormula) (i : Fin 4) :
    JetFormula → JetFormula
  | .slot k w => step i k w
  | .add p q => .add (p.deriv step i) (q.deriv step i)
  | .smul c p => .add (.smul c (p.deriv step i)) (.smul (δ i c) p)
  | .apply a p => .add (.apply a (p.deriv step i)) (.apply (δ i a) p)
  | .sum n p => .sum n (fun j => (p j).deriv step i)

private theorem JetLegal.raise {O : Set E} {n m : ℕ} {p : JetFormula}
    (hp : JetLegal O n p) (hnm : n ≤ m) : JetLegal O m p := by
  induction hp with
  | slot k w hk => exact .slot k w (hk.trans hnm)
  | add _ _ ih ih' => exact .add ih ih'
  | smul hc _ ih => exact .smul hc ih
  | apply ha _ ih => exact .apply ha ih
  | sum _ ih => exact .sum ih

private theorem JetLegal.derive {O : Set E} {n : ℕ} {p : JetFormula} (hp : JetLegal O n p)
    (hO : IsOpen O) {step : Fin 4 → (k : ℕ) → W k → JetFormula} {i : Fin 4}
    (hs : ∀ k, k ≤ n → ∀ w, JetLegal O (n + 1) (step i k w)) :
    JetLegal O (n + 1) (p.deriv step i) := by
  induction hp with
  | slot k w hk => exact hs k hk w
  | add _ _ ih ih' => exact .add ih ih'
  | smul hc hp ih =>
    exact .add (.smul hc ih) (.smul (derivative_smooth_on hO hc i) (hp.raise (Nat.le_succ n)))
  | apply ha hp ih =>
    exact .add (.apply ha ih) (.apply (derivative_smooth_on hO ha i) (hp.raise (Nat.le_succ n)))
  | sum _ ih => exact .sum ih

private theorem JetLegal.eval_smooth {O : Set E} {n : ℕ} {p : JetFormula} (hp : JetLegal O n p)
    {T : ∀ k, W k → E → X} (hT : ∀ k, k ≤ n → ∀ w, ContDiffOn ℝ ∞ (T k w) O) :
    ContDiffOn ℝ ∞ (p.eval T) O := by
  induction hp with
  | slot k w hk => exact hT k hk w
  | add _ _ ih ih' => exact ih.add ih'
  | smul hc _ ih => exact hc.smul ih
  | apply ha _ ih => exact ha.clm_apply ih
  | sum _ ih => exact ContDiffOn.sum fun j _ => ih j

private theorem JetLegal.eval_deriv {O : Set E} {n : ℕ} {p : JetFormula} (hp : JetLegal O n p)
    (hO : IsOpen O) {T : ∀ k, W k → E → X} (hT : ∀ k, k ≤ n → ∀ w, ContDiffOn ℝ ∞ (T k w) O)
    {i : Fin 4} {step : Fin 4 → (k : ℕ) → W k → JetFormula}
    (hs : ∀ k, k ≤ n → ∀ w x, x ∈ O → δ i (T k w) x = (step i k w).eval T x)
    {x : E} (hx : x ∈ O) :
    δ i (p.eval T) x = (p.deriv step i).eval T x := by
  have diffAt {f : E → X} (hf : ContDiffOn ℝ ∞ f O) : DifferentiableAt ℝ f x :=
    ((hf x hx).contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
  induction hp with
  | slot k w hk => exact hs k hk w x hx
  | @add p q hp hq ih ih' =>
    change fderiv ℝ (fun y => p.eval T y + q.eval T y) x (dir i) = _
    rw [fderiv_fun_add (diffAt (hp.eval_smooth hT)) (diffAt (hq.eval_smooth hT)), add_apply]
    change δ i (p.eval T) x + δ i (q.eval T) x = _
    rw [ih, ih']
    rfl
  | @smul c p hc hp ih =>
    have hcd : DifferentiableAt ℝ c x :=
      ((hc x hx).contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
    change fderiv ℝ (fun y => c y • p.eval T y) x (dir i) = _
    rw [fderiv_fun_smul hcd (diffAt (hp.eval_smooth hT)), add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply]
    change c x • δ i (p.eval T) x + δ i c x • p.eval T x = _
    rw [ih]
    rfl
  | @apply a p ha hp ih =>
    have hAd : DifferentiableAt ℝ a x :=
      ((ha x hx).contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
    change fderiv ℝ (fun y => a y (p.eval T y)) x (dir i) = _
    rw [fderiv_clm_apply hAd (diffAt (hp.eval_smooth hT)), add_apply]
    change a x (δ i (p.eval T) x) + δ i a x (p.eval T x) = _
    rw [ih]
    rfl
  | @sum s p hp ih =>
    change fderiv ℝ (fun y => ∑ j : Fin s, (p j).eval T y) x (dir i) = _
    rw [fderiv_fun_sum (fun j _ => diffAt ((hp j).eval_smooth hT)), sum_apply]
    exact Finset.sum_congr rfl fun j _ => ih j

private def corrFormula (A : Conn) (Γ : Tang) (k : ℕ) (j : Fin 4) (w : W k)
    (base : W k → JetFormula) : JetFormula :=
  .add (.apply (A j) (base w))
    (.smul (fun _ => (-1 : ℝ)) (.sum k (fun l => .sum 4 (fun i =>
      .smul (fun x => Γ x j (w l) i) (base (Function.update w l i))))))

private theorem corrFormula_eval (A : Conn) (Γ : Tang) (k : ℕ) (j : Fin 4) (w : W k)
    (base : W k → JetFormula) (T : ∀ s, W s → E → X) (x : E) :
    (corrFormula A Γ k j w base).eval T x =
      A j x ((base w).eval T x) -
        ∑ l : Fin k, ∑ i : Fin 4, Γ x j (w l) i • (base (Function.update w l i)).eval T x := by
  simp only [corrFormula, JetFormula.eval, neg_one_smul, sub_eq_add_neg]

private theorem corrFormula_legal {O : Set E} {n : ℕ} {A : Conn} {Γ : Tang}
    (hA : ∀ j, ContDiffOn ℝ ∞ (A j) O) (hΓ : ContDiffOn ℝ ∞ Γ O)
    (k : ℕ) (j : Fin 4) (w : W k) {base : W k → JetFormula}
    (hb : ∀ a, JetLegal O n (base a)) : JetLegal O n (corrFormula A Γ k j w base) := by
  refine .add (.apply (hA j) (hb w)) (.smul contDiffOn_const (.sum fun l =>
    .sum fun i => .smul ?_ (hb (Function.update w l i))))
  exact contDiffOn_pi.mp (contDiffOn_pi.mp (contDiffOn_pi.mp hΓ j) (w l)) i

private abbrev plainStep (j : Fin 4) (k : ℕ) (w : W k) : JetFormula :=
  .slot (k + 1) (Fin.cons j w)

private def reverseFormula (A : Conn) (Γ : Tang) : (k : ℕ) → W k → JetFormula
  | 0, w => .slot 0 w
  | k + 1, w =>
      .add ((reverseFormula A Γ k (Fin.tail w)).deriv plainStep (w 0))
        (corrFormula A Γ k (w 0) (Fin.tail w) (reverseFormula A Γ k))

private theorem reverseFormula_legal {O : Set E} (hO : IsOpen O) {A : Conn} {Γ : Tang}
    (hA : ∀ j, ContDiffOn ℝ ∞ (A j) O) (hΓ : ContDiffOn ℝ ∞ Γ O) :
    ∀ (k : ℕ) (w : W k), JetLegal O k (reverseFormula A Γ k w) := by
  intro k
  induction k with
  | zero => intro w; exact .slot 0 w le_rfl
  | succ k ih =>
    intro w
    exact .add ((ih (Fin.tail w)).derive hO (fun s hs a =>
      .slot (s + 1) (Fin.cons (w 0) a) (Nat.succ_le_succ hs)))
      ((corrFormula_legal hA hΓ k (w 0) (Fin.tail w) ih).raise (Nat.le_succ k))

private theorem reverseFormula_smooth_value {O : Set E} (hO : IsOpen O) {A : Conn} {Γ : Tang}
    (hA : ∀ j, ContDiffOn ℝ ∞ (A j) O) (hΓ : ContDiffOn ℝ ∞ Γ O)
    (f : E → X) (hf : ContDiff ℝ ∞ f) :
    ∀ (k : ℕ) (w : W k) (x : E), x ∈ O →
      (reverseFormula A Γ k w).eval (fun _ a => δword (List.ofFn a) f) x = covD A Γ k f w x := by
  let F : ∀ s, W s → E → X := fun _ a => δword (List.ofFn a) f
  have hSmooth (s : ℕ) (a : W s) : ContDiffOn ℝ ∞ (F s a) O :=
    (δword_smooth f hf (List.ofFn a)).contDiffOn
  have hPlain (j : Fin 4) (s : ℕ) (a : W s) (x : E) :
      δ j (F s a) x = (plainStep j s a).eval F x := by
    change δ j (δword (List.ofFn a) f) x = δword (List.ofFn (Fin.cons j a)) f x
    have hOfFn : List.ofFn (Fin.cons (α := fun _ : Fin (s + 1) => Fin 4) j a) = j :: List.ofFn a := by
      rw [List.ofFn_succ, Fin.cons_zero]
      congr 1
    rw [hOfFn]
    rfl
  intro k
  induction k with
  | zero =>
    intro w x _
    change δword (List.ofFn w) f x = f x
    simp [δword]
  | succ k ih =>
    intro w x hx
    let p := reverseFormula A Γ k (Fin.tail w)
    have hLeg : JetLegal O k p := reverseFormula_legal hO hA hΓ k (Fin.tail w)
    have hEqOn : p.eval F =ᶠ[𝓝 x] covD A Γ k f (Fin.tail w) := by
      filter_upwards [hO.mem_nhds hx] with y hy
      exact ih (Fin.tail w) y hy
    have hDeriv : δ (w 0) (covD A Γ k f (Fin.tail w)) x = (p.deriv plainStep (w 0)).eval F x := by
      have hfd : fderiv ℝ (covD A Γ k f (Fin.tail w)) x = fderiv ℝ (p.eval F) x :=
        hEqOn.symm.fderiv_eq
      change fderiv ℝ (covD A Γ k f (Fin.tail w)) x (dir (w 0)) = _
      rw [hfd]
      exact hLeg.eval_deriv hO (fun s _ a => hSmooth s a) (fun s _ a y _ => hPlain (w 0) s a y) hx
    change (p.deriv plainStep (w 0)).eval F x +
      (corrFormula A Γ k (w 0) (Fin.tail w) (reverseFormula A Γ k)).eval F x =
      covD A Γ (k + 1) f w x
    rw [← hDeriv, corrFormula_eval]
    have hih (a : W k) : (reverseFormula A Γ k a).eval F x = covD A Γ k f a x := ih a x hx
    simp only [hih, covD]
    abel

private theorem compact_bound_of_contDiffOn {D F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Q O : Set D} (hQ : IsCompact Q) (hQO : Q ⊆ O)
    {a : D → F} (ha : ContDiffOn ℝ ∞ a O) :
    ∃ c : ℝ, ∀ x ∈ Q, ‖a x‖ ≤ c :=
  hQ.exists_bound_of_continuousOn (ha.continuousOn.mono hQO)

private theorem JetLegal.l2_bound {Q O : Set E} {μ : Measure E}
    (hQ : IsCompact Q) (hQO : Q ⊆ O) {n : ℕ} {p : JetFormula} (hp : JetLegal O n p) :
    let ν := μ.restrict Q
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (T : ∀ k, W k → E → X),
      (∀ k, k ≤ n → ∀ w : W k, MemLp (T k w) 2 ν) →
      MemLp (p.eval T) 2 ν ∧
      ∀ (M : ℝ), 0 ≤ M →
        (∀ k, k ≤ n → ∀ w : W k, eLpNorm (T k w) 2 ν ≤ ENNReal.ofReal M) →
        eLpNorm (p.eval T) 2 ν ≤ ENNReal.ofReal (K * M) := by
  intro ν
  induction hp with
  | slot k w hk =>
    refine ⟨1, zero_le_one, fun T hT => ⟨hT k hk w, fun M _ hM => ?_⟩⟩
    simpa only [JetFormula.eval, one_mul] using hM k hk w
  | add hp hq ihp ihq =>
    obtain ⟨K₁, hK₁, hB₁⟩ := ihp
    obtain ⟨K₂, hK₂, hB₂⟩ := ihq
    refine ⟨K₁ + K₂, add_nonneg hK₁ hK₂, fun T hT => ?_⟩
    obtain ⟨hm₁, hn₁⟩ := hB₁ T hT
    obtain ⟨hm₂, hn₂⟩ := hB₂ T hT
    refine ⟨hm₁.add hm₂, fun M hM hTM => ?_⟩
    calc
      eLpNorm (fun x => _ + _) 2 ν ≤ eLpNorm _ 2 ν + eLpNorm _ 2 ν :=
        eLpNorm_add_le (by norm_num)
      _ ≤ ENNReal.ofReal (K₁ * M) + ENNReal.ofReal (K₂ * M) :=
        add_le_add (hn₁ M hM hTM) (hn₂ M hM hTM)
      _ = ENNReal.ofReal ((K₁ + K₂) * M) := by
        rw [← ENNReal.ofReal_add (mul_nonneg hK₁ hM) (mul_nonneg hK₂ hM)]
        congr 1
        ring
  | @smul c p hc hp ih =>
    obtain ⟨K₁, hK₁, hB₁⟩ := ih
    obtain ⟨Kc0, hKc0⟩ := compact_bound_of_contDiffOn hQ hQO hc
    let Kc : ℝ := max 0 Kc0
    have hKc : 0 ≤ Kc := le_max_left 0 Kc0
    have hcm : AEStronglyMeasurable c ν :=
      (hc.continuousOn.mono hQO).aestronglyMeasurable hQ.measurableSet
    refine ⟨Kc * K₁, mul_nonneg hKc hK₁, fun T hT => ?_⟩
    obtain ⟨hm₁, hn₁⟩ := hB₁ T hT
    have hAE : ∀ᵐ x ∂ν, ‖c x • p.eval T x‖ ≤ Kc * ‖p.eval T x‖ := by
      filter_upwards [ae_restrict_mem hQ.measurableSet] with x hx
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right ((hKc0 x hx).trans (le_max_right 0 Kc0)) (norm_nonneg _)
    have hA : AEStronglyMeasurable (fun x => c x • p.eval T x) ν :=
      hcm.smul hm₁.aestronglyMeasurable
    refine ⟨hm₁.of_le_mul hA hAE, fun M hM hTM => ?_⟩
    calc
      eLpNorm (fun x => c x • p.eval T x) 2 ν ≤ ENNReal.ofReal Kc * eLpNorm (p.eval T) 2 ν :=
        eLpNorm_le_mul_eLpNorm_of_ae_le_mul hA hAE 2
      _ ≤ ENNReal.ofReal Kc * ENNReal.ofReal (K₁ * M) := by
        gcongr
        exact hn₁ M hM hTM
      _ = ENNReal.ofReal ((Kc * K₁) * M) := by
        rw [← ENNReal.ofReal_mul hKc]
        congr 1
        ring
  | @apply a p ha hp ih =>
    obtain ⟨K₁, hK₁, hB₁⟩ := ih
    obtain ⟨c, hc⟩ := compact_bound_of_contDiffOn hQ hQO ha
    let Ka : ℝ := max 0 c
    have hKa : 0 ≤ Ka := le_max_left 0 c
    have ham : AEStronglyMeasurable a ν :=
      (ha.continuousOn.mono hQO).aestronglyMeasurable hQ.measurableSet
    have hEvalC : Continuous (fun q : (X →L[ℝ] X) × X => q.1 q.2) :=
      continuous_fst.clm_apply continuous_snd
    refine ⟨Ka * K₁, mul_nonneg hKa hK₁, fun T hT => ?_⟩
    obtain ⟨hm₁, hn₁⟩ := hB₁ T hT
    have hAE : ∀ᵐ x ∂ν, ‖a x (p.eval T x)‖ ≤ Ka * ‖p.eval T x‖ := by
      filter_upwards [ae_restrict_mem hQ.measurableSet] with x hx
      exact ((a x).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right ((hc x hx).trans (le_max_right 0 c))
          (norm_nonneg _))
    have hA : AEStronglyMeasurable (fun x => a x (p.eval T x)) ν :=
      hEvalC.comp_aestronglyMeasurable (ham.prodMk hm₁.aestronglyMeasurable)
    refine ⟨hm₁.of_le_mul hA hAE, fun M hM hTM => ?_⟩
    calc
      eLpNorm (fun x => a x (p.eval T x)) 2 ν ≤ ENNReal.ofReal Ka * eLpNorm (p.eval T) 2 ν :=
        eLpNorm_le_mul_eLpNorm_of_ae_le_mul hA hAE 2
      _ ≤ ENNReal.ofReal Ka * ENNReal.ofReal (K₁ * M) := by
        gcongr
        exact hn₁ M hM hTM
      _ = ENNReal.ofReal ((Ka * K₁) * M) := by
        rw [← ENNReal.ofReal_mul hKa]
        congr 1
        ring
  | @sum s p hp ih =>
    choose Kj hKj hBj using ih
    refine ⟨∑ j : Fin s, Kj j, Finset.sum_nonneg fun j _ => hKj j, fun T hT => ?_⟩
    have hm (j : Fin s) : MemLp ((p j).eval T) 2 ν := (hBj j T hT).1
    refine ⟨memLp_finsetSum Finset.univ fun j _ => hm j, fun M hM hTM => ?_⟩
    have hEval : (fun x => ∑ j : Fin s, (p j).eval T x) = ∑ j : Fin s, (p j).eval T := by
      funext x
      simp only [Finset.sum_apply]
    change eLpNorm (fun x => ∑ j : Fin s, (p j).eval T x) 2 ν ≤ _
    rw [hEval]
    calc
      eLpNorm (∑ j : Fin s, (p j).eval T) 2 ν
          ≤ ∑ j : Fin s, eLpNorm ((p j).eval T) 2 ν :=
        eLpNorm_sum_le (by norm_num)
      _ ≤ ∑ j : Fin s, ENNReal.ofReal (Kj j * M) :=
        Finset.sum_le_sum fun j _ => (hBj j T hT).2 M hM hTM
      _ = ENNReal.ofReal ((∑ j : Fin s, Kj j) * M) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (hKj j) hM), Finset.sum_mul]

/-! ### Part 4: Cauchy completeness and exact zeroth-order SU(2) limit identification -/

private theorem uniform_limit_l2_identification {Q : Set E} {μ : Measure E} [IsFiniteMeasure μ]
    (hQ : IsCompact Q) {f : ℕ → E → X} {u : E → X}
    (hfC : ∀ n, Continuous (f n)) (hUnif : TendstoUniformlyOn f u atTop Q)
    {a : ℕ → Lp X 2 (μ.restrict Q)} {b : Lp X 2 (μ.restrict Q)}
    (ha : ∀ n, (fun x : E => a n x) =ᵐ[μ.restrict Q] f n)
    (hTend : Tendsto a atTop (nhds b)) :
    (fun x : E => b x) =ᵐ[μ.restrict Q] u := by
  let ν := μ.restrict Q
  have hContU : ContinuousOn u Q :=
    hUnif.continuousOn (Eventually.of_forall fun n => (hfC n).continuousOn).frequently
  obtain ⟨Mu, hMu⟩ := hQ.exists_bound_of_continuousOn hContU
  have hUaesm : AEStronglyMeasurable u ν := hContU.aestronglyMeasurable hQ.measurableSet
  have hMemU : MemLp u 2 ν :=
    (memLp_top_of_bound hUaesm Mu ((ae_restrict_mem hQ.measurableSet).mono hMu)).mono_exponent le_top
  let uLp : Lp X 2 ν := hMemU.toLp u
  have hTendU : Tendsto a atTop (nhds uLp) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    let S : ℝ := (ν Set.univ ^ (1 / (2 : ℝ))).toReal
    have hSnn : 0 ≤ S := ENNReal.toReal_nonneg
    have hSpos : 0 < S + 1 := by linarith
    let η : ℝ := δ / (S + 1)
    have hη : 0 < η := div_pos hδ hSpos
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hUnif η hη)
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm, Lp.norm_def]
    have hDiffAE : (fun x : E => (a n - uLp) x) =ᵐ[ν] fun x => f n x - u x := by
      filter_upwards [Lp.coeFn_sub (a n) uLp, ha n, hMemU.coeFn_toLp] with x hsub han hu
      rw [hsub, Pi.sub_apply, han, hu]
    have hBoundAE : ∀ᵐ x ∂ν, ‖f n x - u x‖ ≤ η := by
      filter_upwards [ae_restrict_mem hQ.measurableSet] with x hx
      have hlt : dist (u x) (f n x) < η := hN n hn x hx
      rw [dist_comm, dist_eq_norm] at hlt
      exact hlt.le
    have hEst : eLpNorm (a n - uLp) 2 ν ≤ ν Set.univ ^ (1 / (2 : ℝ)) * ENNReal.ofReal η := by
      rw [eLpNorm_congr_ae hDiffAE]
      change eLpNorm (f n - u) 2 ν ≤ _
      simpa only [ENNReal.toReal_ofNat, one_div] using
        eLpNorm_le_of_ae_bound (μ := ν) (p := 2)
          ((hfC n).aestronglyMeasurable.sub hUaesm) hBoundAE
    have hPowFin : ν Set.univ ^ (1 / (2 : ℝ)) ≠ ⊤ :=
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) (measure_ne_top ν Set.univ)).ne
    have hProdFin : ν Set.univ ^ (1 / (2 : ℝ)) * ENNReal.ofReal η ≠ ⊤ :=
      ENNReal.mul_ne_top hPowFin ENNReal.ofReal_ne_top
    calc
      (eLpNorm (a n - uLp) 2 ν).toReal
          ≤ (ν Set.univ ^ (1 / (2 : ℝ)) * ENNReal.ofReal η).toReal :=
        ENNReal.toReal_mono hProdFin hEst
      _ = S * η := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hη.le]
      _ < (S + 1) * η := by nlinarith
      _ = δ := mul_div_cancel₀ δ hSpos.ne'
  have hbEq : b = uLp := tendsto_nhds_unique hTend hTendU
  rw [hbEq]
  exact hMemU.coeFn_toLp

/-! ### Part 5: Exact contract assembly -/

set_option linter.unusedVariables false in
private def QuantitativeJetContract : Prop :=
let V := SU2Model;
  let X := ASDWeightedGauge.EndModel;
  let op := ASDAdjoint.FrobeniusEnd.toEnd V;
  let ofOp := (ASDAdjoint.FrobeniusEnd.operatorEquiv V).symm;
  let I : X := ofOp (ContinuousLinearMap.id ℂ V);
  let adj := fun a : X => ofOp (op a).adjoint;
  let trace := ASDAdjoint.FrobeniusEnd.trace V;
  let mat := fun (a : X) (i j : Fin 2) => op a (EuclideanSpace.basisFun (Fin 2) ℂ j) i;
  let twoDet := fun (v w : V) => v 0 * w 1 - v 1 * w 0;
  let OriginalSU2 := fun a : X =>
    (∀ v w : V, inner ℂ (op a v) (op a w) = inner ℂ v w) ∧
    ∀ v w : V, twoDet (op a v) (op a w) = twoDet v w;
  let conj := fun (U : V ≃L[ℂ] V) (a : X) =>
    ofOp (U.toContinuousLinearMap.comp ((op a).comp U.symm.toContinuousLinearMap));
  let E := EuclideanSpace ℝ (Fin 4);
  let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let δ := fun (i : Fin 4) (v : E → X) x => fderiv ℝ v x (dir i);
  let δword := fun (word : List (Fin 4)) (v : E → X) => word.foldr δ v;
  let partitions := fun (word : List (Fin 4)) =>
    word.foldr (fun i terms => terms.flatMap fun (bs : List (List (Fin 4))) =>
      ([i] :: bs) :: List.ofFn (fun j : Fin bs.length => bs.modify j.val (List.cons i))) [[]];
  let skew := fun a : X => (1/2 : ℝ) • (a - adj a);
  let removeTrace := fun a : X => a - (((trace a) / 2 : ℂ) • I);
  ∃ (P : X →L[ℝ] X) (retract R : X → X) (χ : ℝ → ℝ) (C : ℝ),
    (∀ a, P a = ((trace a).re / 2) • I + removeTrace (skew a)) ∧
    (∀ a, retract a = (‖P a‖)⁻¹ • P a) ∧
    ContDiff ℝ ∞ χ ∧
    (∀ s, 0 ≤ χ s) ∧
    (∀ s, |s| ≤ 1/64 → χ s = 1) ∧
    (∀ s, 1/16 ≤ s → χ s = 0) ∧
    (∀ a, R a = (Real.sqrt (‖P a‖ ^ 2 + χ (‖P a‖ ^ 2)))⁻¹ • P a) ∧
    ContDiff ℝ ∞ R ∧
    0 < C ∧
    (∀ a b, ‖R a - R b‖ ≤ C * ‖a - b‖) ∧
    (∀ a, ‖R a‖ ≤ 1) ∧
    (∀ a, (1/4 : ℝ) ≤ ‖P a‖ → R a = retract a ∧ OriginalSU2 (R a)) ∧
    (∀ a, OriginalSU2 a → R a = a) ∧
    (∀ (U : V ≃L[ℂ] V), OriginalSU2 (ofOp U.toContinuousLinearMap) →
      ∀ a, R (conj U a) = conj U (R a)) ∧
    (∀ (v : E → X), ContDiff ℝ ∞ v →
      ∀ (word : List (Fin 4)) (x : E),
        δword word (R ∘ v) x =
          ((partitions word).map (fun bs =>
            iteratedFDeriv ℝ bs.length R (v x) (fun j => δword (bs.get j) v x))).sum) ∧
    ∀ (Q O : Set E) (μ : Measure E), ∀ [IsFiniteMeasure μ],
      IsCompact Q → IsOpen O → Q ⊆ O →
      let ν := μ.restrict Q;
      let W := fun k : ℕ => Fin k → Fin 4;
      let empty : W 0 := fun i => Fin.elim0 i;
      ∀ (A : Fin 4 → E → X →L[ℝ] X) (Γ : E → Fin 4 → Fin 4 → Fin 4 → ℝ),
        (∀ j, ContDiffOn ℝ ∞ (A j) O) → ContDiffOn ℝ ∞ Γ O →
      ∃ (D : ∀ k : ℕ, (E → X) → W k → E → X),
        (∀ f, D 0 f empty = f) ∧
        (∀ k f j (w : W k) x, D (k+1) f (Fin.cons j w) x =
          δ j (D k f w) x + A j x (D k f w x) -
            ∑ l : Fin k, ∑ i : Fin 4, Γ x j (w l) i • D k f (Function.update w l i) x) ∧
        ∀ (m : ℕ), 4 ≤ m → ∀ (B : ℝ), 1 ≤ B →
          let expn : List (Fin 4) → ℝ≥0∞ := fun w =>
            if w.length+4 ≤ m then ∞ else if w.length+2 ≤ m then 8 else
              if w.length+1 ≤ m then 4 else 2;
          let Bounded := fun (v : E → X) => ContDiff ℝ ∞ v ∧
            (∀ x ∈ Q, ‖v x‖ ≤ B) ∧
            ∀ w : List (Fin 4), w.length ≤ m →
              MemLp (δword w v) (expn w) ν ∧
              eLpNorm (δword w v) (expn w) ν ≤ ENNReal.ofReal B;
          let Close := fun (ε : ℝ) (v w : E → X) =>
            (∀ x ∈ Q, ‖v x - w x‖ ≤ ε) ∧
            ∀ word : List (Fin 4), word.length ≤ m →
              eLpNorm (fun x => δword word v x - δword word w x) (expn word) ν ≤ ENNReal.ofReal ε;
          ∃ C_Q > (0 : ℝ),
            (∀ (v w : E → X) (ε : ℝ), 0 ≤ ε → Bounded v → Bounded w → Close ε v w →
              ∀ (k : ℕ), k ≤ m → ∀ z : W k,
                MemLp (D k (R ∘ v) z) 2 ν ∧ MemLp (D k (R ∘ w) z) 2 ν ∧
                eLpNorm (fun x => D k (R ∘ v) z x - D k (R ∘ w) z x) 2 ν ≤
                  ENNReal.ofReal (C_Q * ε)) ∧
            ∀ (v : ℕ → E → X) (u : E → X) (ε : ℕ → ℝ),
              (∀ n, Bounded (v n)) →
              (∀ x ∈ Q, OriginalSU2 (u x)) → TendstoUniformlyOn v u atTop Q →
              (∀ N, 0 ≤ ε N) → Tendsto ε atTop (nhds 0) →
              (∀ N n n', N ≤ n → N ≤ n' → Close (ε N) (v n) (v n')) →
              ∃ (a : ∀ k : ℕ, W k → ℕ → Lp X 2 ν) (b : ∀ k : ℕ, W k → Lp X 2 ν) (n₀ : ℕ),
                (∀ n ≥ n₀, ∀ x ∈ Q, R (v n x) = retract (v n x) ∧ OriginalSU2 (R (v n x))) ∧
                ((fun x : E => b 0 empty x) =ᵐ[ν] u) ∧
                ∀ k, k ≤ m → ∀ z : W k,
                  (∀ n, (fun x : E => a k z n x) =ᵐ[ν] D k (R ∘ v n) z) ∧
                  Tendsto (a k z) atTop (nhds (b k z)) ∧
                  ∀ N n, N ≤ n → ‖a k z n - b k z‖ ≤ C_Q * ε N

/-- Quantitative control of every actual native covariant jet error under the original
smooth End normalization on a compact physical chart. -/
theorem the_same_end_normalization_controls_every_actual_native_jet_error :
    QuantitativeJetContract := by
  classical
  obtain ⟨P, retract, R, χ, C, hP, hRet, hχ, hχ0, hχ1, hχ2, hRFormula, hRsmooth,
    hCpos, hRLip, hRLe1, hLarge, hFix, hConj, hChain, hNormalize⟩ :=
    OriginalASDEndGaugeHasItsSmoothGlobalNormalization.the_same_original_end_gauge_has_its_global_smooth_normalization_and_ordered_chain
  refine ⟨P, retract, R, χ, C, hP, hRet, hχ, hχ0, hχ1, hχ2, hRFormula, hRsmooth,
    hCpos, hRLip, hRLe1, hLarge, hFix, hConj, hChain, ?_⟩
  intro Q O μ hμ hQ hO hQO
  dsimp only
  intro A Γ hA hΓ
  let ν := μ.restrict Q
  refine ⟨covD A Γ, fun _ => rfl, fun k f j w x => by
    simp only [covD, Fin.cons_zero, Fin.tail_cons], ?_⟩
  intro m hm B hB
  obtain ⟨C_ord, hCord_pos, hOrdErr⟩ := ordered_jet_quantitative_error (μ := μ) hQ hRsmooth hChain hm hB
  have hTri (k : Fin (m + 1)) (z : W k.val) :=
    (reverseFormula_legal hO hA hΓ k.val z).l2_bound (μ := μ) hQ hQO
  choose K_tri hKtri_nn hKtri_bound using hTri
  let K_max : ℝ := 1 + ∑ k : Fin (m + 1), ∑ z : W k.val, K_tri k z
  have hKmax_pos : 0 < K_max := by
    have hSum_nn : 0 ≤ ∑ k : Fin (m + 1), ∑ z : W k.val, K_tri k z :=
      Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun z _ => hKtri_nn k z
    dsimp only [K_max]
    linarith
  have hKtri_le (k : ℕ) (hk : k ≤ m) (z : W k) :
      K_tri ⟨k, Nat.lt_succ_of_le hk⟩ z ≤ K_max := by
    have hInner : K_tri ⟨k, Nat.lt_succ_of_le hk⟩ z ≤
        ∑ z' : W k, K_tri ⟨k, Nat.lt_succ_of_le hk⟩ z' :=
      Finset.single_le_sum (fun z' _ => hKtri_nn ⟨k, Nat.lt_succ_of_le hk⟩ z') (Finset.mem_univ z)
    have hOuter : (∑ z' : W k, K_tri ⟨k, Nat.lt_succ_of_le hk⟩ z') ≤
        ∑ k' : Fin (m + 1), ∑ z' : W k'.val, K_tri k' z' :=
      Finset.single_le_sum (f := fun k' : Fin (m + 1) => ∑ z' : W k'.val, K_tri k' z')
        (fun k' _ => Finset.sum_nonneg fun z' _ => hKtri_nn k' z')
        (Finset.mem_univ (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (m + 1)))
    dsimp only [K_max]
    linarith
  let C_Q : ℝ := K_max * C_ord
  have hCQ_pos : 0 < C_Q := mul_pos hKmax_pos hCord_pos
  have hPairwise : ∀ (v w : E → X) (ε : ℝ), 0 ≤ ε →
      (ContDiff ℝ ∞ v ∧ (∀ x ∈ Q, ‖v x‖ ≤ B) ∧
        ∀ u : List (Fin 4), u.length ≤ m →
          MemLp (δword u v) (expn m u) ν ∧ eLpNorm (δword u v) (expn m u) ν ≤ ENNReal.ofReal B) →
      (ContDiff ℝ ∞ w ∧ (∀ x ∈ Q, ‖w x‖ ≤ B) ∧
        ∀ u : List (Fin 4), u.length ≤ m →
          MemLp (δword u w) (expn m u) ν ∧ eLpNorm (δword u w) (expn m u) ν ≤ ENNReal.ofReal B) →
      ((∀ x ∈ Q, ‖v x - w x‖ ≤ ε) ∧
        ∀ word : List (Fin 4), word.length ≤ m →
          eLpNorm (fun x => δword word v x - δword word w x) (expn m word) ν ≤ ENNReal.ofReal ε) →
      ∀ (k : ℕ), k ≤ m → ∀ z : W k,
        MemLp (covD A Γ k (R ∘ v) z) 2 ν ∧ MemLp (covD A Γ k (R ∘ w) z) 2 ν ∧
        eLpNorm (fun x => covD A Γ k (R ∘ v) z x - covD A Γ k (R ∘ w) z x) 2 ν ≤
          ENNReal.ofReal (C_Q * ε) := by
    intro v w ε hε ⟨hvS, hvQ, hvLp⟩ ⟨hwS, hwQ, hwLp⟩ ⟨hCloseQ, hCloseLp⟩ k hk z
    have hOrd := hOrdErr v w ε hε hvS hvQ hvLp hwS hwQ hwLp hCloseQ hCloseLp
    let Tv : ∀ s, W s → E → X := fun _ a => δword (List.ofFn a) (R ∘ v)
    let Tw : ∀ s, W s → E → X := fun _ a => δword (List.ofFn a) (R ∘ w)
    let Td : ∀ s, W s → E → X := fun _ a x => Tv _ a x - Tw _ a x
    have hTvMem (s : ℕ) (hs : s ≤ k) (a : W s) : MemLp (Tv s a) 2 ν :=
      (hOrd (List.ofFn a) (by simpa only [List.length_ofFn] using hs.trans hk)).1
    have hTwMem (s : ℕ) (hs : s ≤ k) (a : W s) : MemLp (Tw s a) 2 ν :=
      (hOrd (List.ofFn a) (by simpa only [List.length_ofFn] using hs.trans hk)).2.1
    have hTdMem (s : ℕ) (hs : s ≤ k) (a : W s) : MemLp (Td s a) 2 ν :=
      (hTvMem s hs a).sub (hTwMem s hs a)
    have hTdNorm (s : ℕ) (hs : s ≤ k) (a : W s) :
        eLpNorm (Td s a) 2 ν ≤ ENNReal.ofReal (C_ord * ε) :=
      (hOrd (List.ofFn a) (by simpa only [List.length_ofFn] using hs.trans hk)).2.2
    have hAE_v : (reverseFormula A Γ k z).eval Tv =ᵐ[ν] covD A Γ k (R ∘ v) z := by
      filter_upwards [ae_restrict_mem hQ.measurableSet] with x hx
      exact reverseFormula_smooth_value hO hA hΓ (R ∘ v) (hRsmooth.comp hvS) k z x (hQO hx)
    have hAE_w : (reverseFormula A Γ k z).eval Tw =ᵐ[ν] covD A Γ k (R ∘ w) z := by
      filter_upwards [ae_restrict_mem hQ.measurableSet] with x hx
      exact reverseFormula_smooth_value hO hA hΓ (R ∘ w) (hRsmooth.comp hwS) k z x (hQO hx)
    have hAE_d : (fun x => covD A Γ k (R ∘ v) z x - covD A Γ k (R ∘ w) z x) =ᵐ[ν]
        (reverseFormula A Γ k z).eval Td := by
      filter_upwards [hAE_v, hAE_w] with x hxv hxw
      rw [← hxv, ← hxw]
      exact (reverseFormula A Γ k z).eval_sub Tv Tw x
    have hBv := hKtri_bound ⟨k, Nat.lt_succ_of_le hk⟩ z Tv hTvMem
    have hBw := hKtri_bound ⟨k, Nat.lt_succ_of_le hk⟩ z Tw hTwMem
    have hBd := hKtri_bound ⟨k, Nat.lt_succ_of_le hk⟩ z Td hTdMem
    refine ⟨hBv.1.ae_eq hAE_v, hBw.1.ae_eq hAE_w, ?_⟩
    rw [eLpNorm_congr_ae hAE_d]
    refine (hBd.2 (C_ord * ε) (mul_nonneg hCord_pos.le hε) hTdNorm).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hLe := hKtri_le k hk z
    have hnn : 0 ≤ C_ord * ε := mul_nonneg hCord_pos.le hε
    calc
      K_tri ⟨k, Nat.lt_succ_of_le hk⟩ z * (C_ord * ε)
          ≤ K_max * (C_ord * ε) := mul_le_mul_of_nonneg_right hLe hnn
      _ = C_Q * ε := by dsimp only [C_Q]; ring
  refine ⟨C_Q, hCQ_pos, hPairwise, ?_⟩
  intro v u ε hBounded huSU hUnif hε0 hεTend hClose
  obtain ⟨n₀, hRnSmooth, hEventuallySU, hUnifR, _⟩ :=
    hNormalize Q μ u v huSU (fun n => (hBounded n).1) hUnif
  have hMemSeq (k : ℕ) (hk : k ≤ m) (z : W k) (n : ℕ) : MemLp (covD A Γ k (R ∘ v n) z) 2 ν :=
    (hPairwise (v n) (v n) (ε n) (hε0 n) (hBounded n) (hBounded n) (hClose n n n le_rfl le_rfl)
      k hk z).1
  let a : ∀ k : ℕ, W k → ℕ → Lp X 2 ν :=
    fun k z n => if hk : k ≤ m then (hMemSeq k hk z n).toLp (covD A Γ k (R ∘ v n) z) else 0
  have haAE (k : ℕ) (hk : k ≤ m) (z : W k) (n : ℕ) :
      (fun x : E => a k z n x) =ᵐ[ν] covD A Γ k (R ∘ v n) z := by
    simp only [a, dite_eq_left hk]
    exact (hMemSeq k hk z n).coeFn_toLp
  have haPair (k : ℕ) (hk : k ≤ m) (z : W k) (N n n' : ℕ) (hn : N ≤ n) (hn' : N ≤ n') :
      ‖a k z n - a k z n'‖ ≤ C_Q * ε N := by
    have hEst := (hPairwise (v n) (v n') (ε N) (hε0 N) (hBounded n) (hBounded n')
      (hClose N n n' hn hn') k hk z).2.2
    have hSubAE : (fun x : E => (a k z n - a k z n') x) =ᵐ[ν]
        fun x => covD A Γ k (R ∘ v n) z x - covD A Γ k (R ∘ v n') z x := by
      filter_upwards [Lp.coeFn_sub (a k z n) (a k z n'), haAE k hk z n, haAE k hk z n'] with
        x hsub h1 h2
      rw [hsub, Pi.sub_apply, h1, h2]
    rw [Lp.norm_def, eLpNorm_congr_ae hSubAE]
    calc
      (eLpNorm (fun x => covD A Γ k (R ∘ v n) z x - covD A Γ k (R ∘ v n') z x) 2 ν).toReal
          ≤ (ENNReal.ofReal (C_Q * ε N)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hEst
      _ = C_Q * ε N := ENNReal.toReal_ofReal (mul_nonneg hCQ_pos.le (hε0 N))
  have hCauchy (k : ℕ) (hk : k ≤ m) (z : W k) : CauchySeq (a k z) := by
    rw [Metric.cauchySeq_iff]
    intro δ hδ
    have hLim : Tendsto (fun N => C_Q * ε N) atTop (nhds 0) := by
      simpa only [mul_zero] using hεTend.const_mul C_Q
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hLim δ hδ
    refine ⟨N, fun n hn n' hn' => ?_⟩
    rw [dist_eq_norm]
    have hSmall : C_Q * ε N < δ := by
      have hlt := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hCQ_pos.le (hε0 N))] at hlt
      exact hlt
    exact (haPair k hk z N n n' hn hn').trans_lt hSmall
  have hExistsLim (k : ℕ) (z : W k) :
      ∃ L : Lp X 2 ν, k ≤ m → Tendsto (a k z) atTop (nhds L) := by
    by_cases hk : k ≤ m
    · obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (hCauchy k hk z)
      exact ⟨L, fun _ => hL⟩
    · exact ⟨0, fun h => (hk h).elim⟩
  choose b hb using hExistsLim
  have hbZero : (fun x : E => b 0 emptyW x) =ᵐ[ν] u :=
    uniform_limit_l2_identification hQ (fun n => (hRnSmooth n).continuous) hUnifR
      (fun n => haAE 0 (Nat.zero_le m) emptyW n) (hb 0 emptyW (Nat.zero_le m))
  refine ⟨a, b, n₀, hEventuallySU, hbZero, fun k hk z => ⟨haAE k hk z, hb k z hk, ?_⟩⟩
  intro N n hn
  have hTendNorm : Tendsto (fun n' => ‖a k z n - a k z n'‖) atTop (nhds ‖a k z n - b k z‖) :=
    (tendsto_const_nhds.sub (hb k z hk)).norm
  refine le_of_tendsto hTendNorm ?_
  filter_upwards [eventually_ge_atTop N] with n' hn'
  exact haPair k hk z N n n' hn hn'

end KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedPatchHasItsActualQuantitativeNativeJetErrors
