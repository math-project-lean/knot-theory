import KnotHolonomy.ProofExecution20261113.FourCoordinateSmoothSobolevNoncompact
import Mathlib.Analysis.Matrix.Normed
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.LinearAlgebra.UnitaryGroup

noncomputable section
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric MeasureTheory Set Filter
open scoped _root_.Topology MeasureTheory ContDiff ENNReal BigOperators Matrix Matrix.Norms.Operator
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace KnotHolonomy.ProofExecution20261113.OriginalSobolevGaugeActionAndOrbit
universe u v

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"AGY09:{stage}:NOT_PASS {stamp}"
  IO.FS.withFile "AGY09_BOUNDARIES.log" .append fun out => do
    out.putStrLn message
    out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

private theorem dominated_l2_zero {μ : Measure E4} {f : ℕ → E4 → Mat} {b : E4 → ℝ}
    (hb : MemLp b 2 μ) (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (hbound : ∀ n, ∀ᵐ x ∂μ, ‖f n x‖ ≤ ‖b x‖)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n) 2 μ) atTop (𝓝 0) := by
  have hfin : (∫⁻ x, ‖b x‖ₑ ^ (2 : ℝ) ∂μ) ≠ ⊤ := by
    simpa using (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num) hb.eLpNorm_lt_top).ne
  have hi : Tendsto (fun n => ∫⁻ x, ‖f n x‖ₑ ^ (2 : ℝ) ∂μ) atTop (𝓝 0) := by
    have hi := tendsto_lintegral_of_dominated_convergence' (f := fun _ => 0)
      (fun x => ‖b x‖ₑ ^ (2 : ℝ)) (fun n => (by simpa only [ofReal_norm] using (ENNReal.continuous_ofReal.comp_aestronglyMeasurable (hf n).norm).aemeasurable.pow_const (2 : ℝ)))
      (fun n => (hbound n).mono fun x hx => ENNReal.rpow_le_rpow
        (by simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal hx) (by norm_num)) hfin
      (hlim.mono fun x hx => by
        have ht : Tendsto (fun n => ‖f n x‖ₑ) atTop (𝓝 0) := by
          simpa only [Function.comp_def, ofReal_norm, norm_zero, ENNReal.ofReal_zero] using
            ENNReal.continuous_ofReal.continuousAt.tendsto.comp hx.norm
        have ht2 := ENNReal.Tendsto.mul ht (Or.inr ENNReal.zero_ne_top) ht (Or.inr ENNReal.zero_ne_top)
        simpa only [ENNReal.rpow_two, pow_two, zero_mul] using ht2)
    simpa using hi
  have ho := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).continuousAt.tendsto.comp hi
  simpa only [Function.comp_def, eLpNorm_eq_lintegral_rpow_enorm_toReal
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num) (hf _), ENNReal.toReal_ofNat,
    ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using ho

private theorem bounded_factor_product_strong
    (op : Mat → Mat → Mat) (hop : Continuous op.uncurry)
    (hopnorm : ∀ x y, ‖op x y‖ ≤ ‖x‖ * ‖y‖)
    (hopsub : ∀ x y z w, op x y - op z w = op x (y - w) + op (x - z) w)
    {μ : Measure E4} {L : ℝ} (hL : 0 ≤ L)
    {g a : E4 → Mat} {gn an : ℕ → E4 → Mat}
    (hg : AEStronglyMeasurable g μ) (hgn : ∀ n, AEStronglyMeasurable (gn n) μ)
    (hgb : ∀ᵐ x ∂μ, ‖g x‖ ≤ L ∧ ∀ n, ‖gn n x‖ ≤ L)
    (hgc : ∀ᵐ x ∂μ, Tendsto (fun n => gn n x) atTop (𝓝 (g x)))
    (ha : MemLp a 2 μ) (han : ∀ n, MemLp (an n) 2 μ)
    (hac : Tendsto (fun n => eLpNorm (fun x => an n x - a x) 2 μ) atTop (𝓝 0)) :
    MemLp (fun x => op (g x) (a x)) 2 μ ∧
    (∀ n, MemLp (fun x => op (gn n x) (an n x)) 2 μ) ∧
    Tendsto (fun n => eLpNorm (fun x => op (gn n x) (an n x) - op (g x) (a x)) 2 μ) atTop (𝓝 0) := by
  have hm (f k : E4 → Mat) (hf : AEStronglyMeasurable f μ) (hk : AEStronglyMeasurable k μ) :
      AEStronglyMeasurable (fun x => op (f x) (k x)) μ := hop.comp_aestronglyMeasurable (hf.prodMk hk)
  have hbase : MemLp (fun x => op (g x) (a x)) 2 μ :=
    ha.of_le_mul (hm g a hg ha.aestronglyMeasurable) (hgb.mono fun x hx =>
      (hopnorm _ _).trans (mul_le_mul_of_nonneg_right hx.1 (norm_nonneg _)))
  have hseq (n : ℕ) : MemLp (fun x => op (gn n x) (an n x)) 2 μ :=
    (han n).of_le_mul (hm _ _ (hgn n) (han n).aestronglyMeasurable) (hgb.mono fun x hx =>
      (hopnorm _ _).trans (mul_le_mul_of_nonneg_right (hx.2 n) (norm_nonneg _)))
  refine ⟨hbase, hseq, ?_⟩
  let err₁ (n : ℕ) (x : E4) := op (gn n x) (an n x - a x)
  let err₂ (n : ℕ) (x : E4) := op (gn n x - g x) (a x)
  have he1 (n : ℕ) : eLpNorm (err₁ n) 2 μ ≤ ENNReal.ofReal L * eLpNorm (fun x => an n x - a x) 2 μ :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (hm _ _ (hgn n) ((han n).sub ha).aestronglyMeasurable)
      (hgb.mono fun x hx => (hopnorm _ _).trans
        (mul_le_mul_of_nonneg_right (hx.2 n) (norm_nonneg _))) 2
  have he1c : Tendsto (fun n => eLpNorm (err₁ n) 2 μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by
      simpa only [Function.comp_def, mul_zero] using (ENNReal.continuous_const_mul (a := ENNReal.ofReal L) ENNReal.ofReal_ne_top).tendsto 0 |>.comp hac) (fun _ => bot_le) he1
  have he2c : Tendsto (fun n => eLpNorm (err₂ n) 2 μ) atTop (𝓝 0) := by
    apply dominated_l2_zero (b := fun x => (2 * L) * ‖a x‖) (ha.norm.const_mul (2 * L))
      (fun n => hm _ _ ((hgn n).sub hg) ha.aestronglyMeasurable)
    · intro n
      filter_upwards [hgb] with x hx
      calc
        ‖err₂ n x‖ ≤ ‖gn n x - g x‖ * ‖a x‖ := hopnorm _ _
        _ ≤ (L + L) * ‖a x‖ := mul_le_mul_of_nonneg_right
          ((norm_sub_le _ _).trans (add_le_add (hx.2 n) hx.1)) (norm_nonneg _)
        _ = ‖(2 * L) * ‖a x‖‖ := by rw [Real.norm_of_nonneg (by positivity)]; ring
    · filter_upwards [hgc] with x hx
      have ht := hop.continuousAt.tendsto.comp ((hx.sub_const (g x)).prodMk_nhds (tendsto_const_nhds (x := a x)))
      have hz : op 0 (a x) = 0 := norm_eq_zero.mp (le_antisymm (by simpa using hopnorm 0 (a x)) (norm_nonneg _))
      simpa [err₂, sub_self, hz, Function.comp_def, Function.uncurry_apply_pair] using ht
  have herr (n : ℕ) :
      (fun x => op (gn n x) (an n x) - op (g x) (a x)) = err₁ n + err₂ n :=
    funext fun x => hopsub _ _ _ _
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using he1c.add he2c) (fun _ => bot_le) (fun n => ?_)
  rw [herr]
  exact eLpNorm_add_le (p := 2) (by norm_num)


run_cmd recordBoundary "AGY09_DECL_0_BEGIN"

 theorem four_coordinate_matrix_l4_bound_from_original_scalar_sobolev :
let M := Matrix (Fin 2) (Fin 2) ℂ;
let μ : Measure E4 := volume;
let component := fun (q : Bool) (i j : Fin 2) (h : E4 → M) (x : E4) =>
  if q then (h x i j).im else (h x i j).re;
let D := fun (f : E4 → ℝ) (k : Fin 4) (x : E4) => fderiv ℝ f x (basis k);
∃ C : ℝ≥0∞, C < (⊤ : ℝ≥0∞) ∧
  ∀ h : E4 → M, ContDiff ℝ ∞ h →
    (∀ q i j, MemLp (component q i j h) 2 μ) →
    (∀ q i j k, MemLp (D (component q i j h) k) 2 μ) →
    MemLp h 4 μ ∧
    eLpNorm h 4 μ ≤ C *
      ∑ q : Bool, ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 4,
        eLpNorm (D (component q i j h) k) 2 μ := by
  intro M μ component D
  classical
  let C : ℝ≥0∞ := eLpNormLESNormFDerivOfEqInnerConst μ (2 : ℝ)
  refine ⟨C, ENNReal.coe_lt_top, ?_⟩
  intro h hh h0 h1
  have hc (q : Bool) (i j : Fin 2) : ContDiff ℝ ∞ (component q i j h) := by
    let E : M →L[ℝ] ℂ := (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap
    have he : ContDiff ℝ ∞ (fun x => h x i j) := E.contDiff.comp hh
    cases q
    · exact Complex.reCLM.contDiff.comp he
    · exact Complex.imCLM.contDiff.comp he
  have hs (q : Bool) (i j : Fin 2) :
      MemLp (component q i j h) 4 μ ∧
      eLpNorm (component q i j h) 4 μ ≤ C * ∑ k : Fin 4, eLpNorm (D (component q i j h) k) 2 μ := by
    exact FourCoordinateSmoothSobolevNoncompact.original_four_coordinate_smooth_homogeneous_sobolev
      2 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (component q i j h) (hc q i j) (h0 q i j) (h1 q i j)
  have hnorm (A : M) : ‖A‖ ≤ ∑ q : Bool, ∑ i : Fin 2, ∑ j : Fin 2,
      ‖if q then (A i j).im else (A i j).re‖ := by
    have hentry : ‖A‖ ≤ ∑ i : Fin 2, ∑ j : Fin 2, ‖A i j‖ := by
      rw [Matrix.linfty_opNorm_def]
      have he : Finset.univ.sup (fun i : Fin 2 => ∑ j : Fin 2, ‖A i j‖₊) ≤
          ∑ i : Fin 2, ∑ j : Fin 2, ‖A i j‖₊ :=
        Finset.sup_le fun i hi => Finset.single_le_sum (f := fun i : Fin 2 => ∑ j : Fin 2, ‖A i j‖₊) (fun _ _ => by positivity) hi
      exact_mod_cast he
    calc
      _ ≤ ∑ i : Fin 2, ∑ j : Fin 2, ‖A i j‖ := hentry
      _ ≤ ∑ i : Fin 2, ∑ j : Fin 2, (|(A i j).re| + |(A i j).im|) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Complex.norm_le_abs_re_add_abs_im _
      _ = _ := by simp only [Fintype.sum_bool, Finset.sum_add_distrib, Real.norm_eq_abs, Bool.false_eq_true, reduceIte]; abel
  let S : E4 → ℝ := ∑ q : Bool, ∑ i : Fin 2, ∑ j : Fin 2, fun x => ‖component q i j h x‖
  have hsum : eLpNorm S 4 μ ≤ ∑ q : Bool, ∑ i : Fin 2, ∑ j : Fin 2,
      eLpNorm (component q i j h) 4 μ := by
    calc
      _ ≤ ∑ q : Bool, eLpNorm (∑ i : Fin 2, ∑ j : Fin 2, fun x => ‖component q i j h x‖) 4 μ := eLpNorm_sum_le (by norm_num)
      _ ≤ _ := Finset.sum_le_sum fun q _ => (eLpNorm_sum_le (by norm_num)).trans
        (Finset.sum_le_sum fun i _ => (eLpNorm_sum_le (by norm_num)).trans
          (by simp only [eLpNorm_norm _ (hs q i _).1.aestronglyMeasurable]; exact le_rfl))
  have hbound : eLpNorm h 4 μ ≤ C * ∑ q : Bool, ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 4,
      eLpNorm (D (component q i j h) k) 2 μ := by
    calc
      _ ≤ eLpNorm S 4 μ := eLpNorm_mono_real hh.continuous.aestronglyMeasurable
        (fun x => by simpa only [S, Finset.sum_apply, component] using hnorm (h x))
      _ ≤ _ := hsum
      _ ≤ ∑ q : Bool, ∑ i : Fin 2, ∑ j : Fin 2, C * ∑ k : Fin 4,
          eLpNorm (D (component q i j h) k) 2 μ :=
        Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hs q i j).2
      _ = _ := by simp only [Finset.mul_sum]
  refine ⟨memLp_iff.mpr (hbound.trans_lt ?_), hbound⟩
  apply ENNReal.mul_lt_top ENNReal.coe_lt_top
  exact ENNReal.sum_lt_top.mpr fun q _ => ENNReal.sum_lt_top.mpr fun i _ =>
    ENNReal.sum_lt_top.mpr fun j _ => ENNReal.sum_lt_top.mpr fun k _ => (h1 q i j k).eLpNorm_lt_top


run_cmd recordBoundary "AGY09_DECL_1_BEGIN"

 theorem same_two_positive_gauge_factors_have_strong_l2_product :
let M := Matrix (Fin 2) (Fin 2) ℂ;
∀ (μ : Measure E4) (u v : E4 → M) (un vn : ℕ → E4 → M),
  MemLp u 4 μ → MemLp v 4 μ →
  (∀ n, MemLp (un n) 4 μ ∧ MemLp (vn n) 4 μ) →
  Tendsto (fun n : ℕ => eLpNorm (fun x => un n x - u x) 4 μ) atTop (𝓝 0) →
  Tendsto (fun n : ℕ => eLpNorm (fun x => vn n x - v x) 4 μ) atTop (𝓝 0) →
  MemLp (fun x => u x * v x) 2 μ ∧
  eLpNorm (fun x => u x * v x) 2 μ ≤ eLpNorm u 4 μ * eLpNorm v 4 μ ∧
  (∀ n, MemLp (fun x => un n x * vn n x) 2 μ) ∧
  Tendsto (fun n : ℕ => eLpNorm (fun x => un n x * vn n x - u x * v x) 2 μ) atTop (𝓝 0) := by
  intro M μ u v un vn hu hv hn huc hvc
  letI : ENNReal.HolderTriple (4 : ℝ≥0∞) 4 2 := ⟨by
    change ((4 : NNReal) : ℝ≥0∞)⁻¹ + ((4 : NNReal) : ℝ≥0∞)⁻¹ = ((2 : NNReal) : ℝ≥0∞)⁻¹
    rw [← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_add]
    norm_num⟩
  have hp (f g : E4 → M) (hf : MemLp f 4 μ) (hg : MemLp g 4 μ) :
      eLpNorm (fun x => f x * g x) 2 μ ≤ eLpNorm f 4 μ * eLpNorm g 4 μ :=
    eLpNorm_smul_le_mul_eLpNorm (p := 4) (q := 4) (r := 2) hf.aestronglyMeasurable hg.aestronglyMeasurable
  refine ⟨hu.mul hv, hp u v hu hv, fun n => (hn n).1.mul (hn n).2, ?_⟩
  have hc₁ := ENNReal.Tendsto.mul huc (Or.inr ENNReal.zero_ne_top) hvc (Or.inr ENNReal.zero_ne_top)
  have hc₂ := ENNReal.Tendsto.mul huc (Or.inr hv.eLpNorm_ne_top) (tendsto_const_nhds (x := eLpNorm v 4 μ)) (Or.inr ENNReal.zero_ne_top)
  have hc₃ := ENNReal.Tendsto.mul (tendsto_const_nhds (x := eLpNorm u 4 μ)) (Or.inr ENNReal.zero_ne_top) hvc (Or.inr hu.eLpNorm_ne_top)
  have hbound (n : ℕ) : eLpNorm (fun x => un n x * vn n x - u x * v x) 2 μ ≤
      eLpNorm (fun x => un n x - u x) 4 μ * eLpNorm (fun x => vn n x - v x) 4 μ +
      eLpNorm (fun x => un n x - u x) 4 μ * eLpNorm v 4 μ +
      eLpNorm u 4 μ * eLpNorm (fun x => vn n x - v x) 4 μ := by
    have he : (fun x => un n x * vn n x - u x * v x) =
        ((fun x => (un n x - u x) * (vn n x - v x)) +
        (fun x => (un n x - u x) * v x)) + (fun x => u x * (vn n x - v x)) := by
      funext x
      simp only [Pi.add_apply, mul_sub, sub_mul]
      abel
    rw [he]
    exact (eLpNorm_add_le (by norm_num)).trans
      (add_le_add ((eLpNorm_add_le (by norm_num)).trans
        (add_le_add (hp _ _ ((hn n).1.sub hu) ((hn n).2.sub hv))
          (hp _ _ ((hn n).1.sub hu) hv))) (hp _ _ hu ((hn n).2.sub hv)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (hc₁.add hc₂).add hc₃) (fun _ => bot_le) hbound


run_cmd recordBoundary "AGY09_DECL_2_BEGIN"

 theorem same_affine_gauge_values_are_strongly_continuous_in_l2 :
let M := Matrix (Fin 2) (Fin 2) ℂ;
letI : MeasurableSpace M := borel M;
letI : BorelSpace M := ⟨rfl⟩;
∀ (μ : Measure E4) (L : ℝ), 0 ≤ L →
  ∀ (g h : E4 → M) (gn hn : ℕ → E4 → M),
    Measurable g → Measurable h → (∀ n, Measurable (gn n) ∧ Measurable (hn n)) →
    (∀ᵐ x ∂μ, ‖g x‖ ≤ L ∧ ‖h x‖ ≤ L ∧ ∀ n, ‖gn n x‖ ≤ L ∧ ‖hn n x‖ ≤ L) →
    (∀ᵐ x ∂μ, Tendsto (fun n : ℕ => gn n x) atTop (𝓝 (g x)) ∧
      Tendsto (fun n : ℕ => hn n x) atTop (𝓝 (h x))) →
    ∀ (a k : Fin 4 → E4 → M) (an kn : ℕ → Fin 4 → E4 → M),
      (∀ i, MemLp (a i) 2 μ ∧ MemLp (k i) 2 μ) →
      (∀ n i, MemLp (an n i) 2 μ ∧ MemLp (kn n i) 2 μ) →
      (∀ i, Tendsto (fun n : ℕ => eLpNorm (fun x => an n i x - a i x) 2 μ) atTop (𝓝 0) ∧
        Tendsto (fun n : ℕ => eLpNorm (fun x => kn n i x - k i x) 2 μ) atTop (𝓝 0)) →
      let act := fun (g h : E4 → M) (a k : Fin 4 → E4 → M) (i : Fin 4) (x : E4) =>
        g x * a i x * h x - k i x * h x;
      ∀ i,
        MemLp (act g h a k i) 2 μ ∧
        (∀ n, MemLp (act (gn n) (hn n) (an n) (kn n) i) 2 μ) ∧
        Tendsto (fun n : ℕ => eLpNorm
          (fun x => act (gn n) (hn n) (an n) (kn n) i x - act g h a k i x) 2 μ) atTop (𝓝 0) := by
  intro M
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  letI : TopologicalSpace.PseudoMetrizableSpace M :=
    @PseudoEMetricSpace.pseudoMetrizableSpace M (inferInstance : PseudoEMetricSpace M)
  intro μ L hL g h gn hn hg hh hmn hb hc a k an kn ha han hac act i
  have hl := bounded_factor_product_strong (fun x y => x * y) continuous_mul norm_mul_le
    (fun x y z w => by noncomm_ring) hL hg.aestronglyMeasurable
    (fun n => (hmn n).1.aestronglyMeasurable)
    (hb.mono fun x hx => ⟨hx.1, fun n => (hx.2.2 n).1⟩)
    (hc.mono fun x hx => hx.1) (ha i).1 (fun n => (han n i).1) (hac i).1
  have hr := bounded_factor_product_strong (fun x y => y * x) (continuous_snd.mul continuous_fst)
    (fun x y => by simpa [mul_comm ‖x‖ ‖y‖] using norm_mul_le y x)
    (fun x y z w => by noncomm_ring) hL hh.aestronglyMeasurable
    (fun n => (hmn n).2.aestronglyMeasurable)
    (hb.mono fun x hx => ⟨hx.2.1, fun n => (hx.2.2 n).2⟩)
    (hc.mono fun x hx => hx.2) hl.1 hl.2.1 hl.2.2
  have hk := bounded_factor_product_strong (fun x y => y * x) (continuous_snd.mul continuous_fst)
    (fun x y => by simpa [mul_comm ‖x‖ ‖y‖] using norm_mul_le y x)
    (fun x y z w => by noncomm_ring) hL hh.aestronglyMeasurable
    (fun n => (hmn n).2.aestronglyMeasurable)
    (hb.mono fun x hx => ⟨hx.2.1, fun n => (hx.2.2 n).2⟩)
    (hc.mono fun x hx => hx.2) (ha i).2 (fun n => (han n i).2) (hac i).2
  refine ⟨hr.1.sub hk.1, fun n => (hr.2.1 n).sub (hk.2.1 n), ?_⟩
  have hlim := hr.2.2.add hk.2.2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using hlim) (fun _ => bot_le) (fun n => ?_)
  have he : (fun x => act (gn n) (hn n) (an n) (kn n) i x - act g h a k i x) =
      (fun x => gn n x * an n i x * hn n x - g x * a i x * h x) -
      (fun x => kn n i x * hn n x - k i x * h x) := by
    funext x
    dsimp [act]
    abel
  rw [he]
  exact eLpNorm_sub_le (p := 2) (by norm_num)


run_cmd recordBoundary "AGY09_DECL_3_BEGIN"

 theorem ordered_native_gauge_jets_have_exact_noncommutative_leibniz_words :
let M := Matrix (Fin 2) (Fin 2) ℂ;
let Field := E4 → M;
let W := List (Fin 4);
let splits := fun w : W =>
  w.foldr (fun i (p : List (W × W)) =>
    p.map (fun uv => (i :: uv.1, uv.2)) ++ p.map (fun uv => (uv.1, i :: uv.2))) [([], [])];
∀ (D : Fin 4 → Field →ₗ[ℝ] Field),
  (∀ i f g, D i (f * g) = D i f * g + f * D i g) →
  let jet := fun (w : W) (f : Field) => w.foldr (fun i y => D i y) f;
  (∀ (w : W) (f g : Field),
    jet w (f * g) = ((splits w).map (fun pq => jet pq.1 f * jet pq.2 g)).sum) ∧
  (∀ (w : W) (g gi : Field) (a : Fin 4 → Field) (i : Fin 4),
    jet w (g * a i * gi - D i g * gi) =
      ((splits w).map (fun pq =>
        (((splits pq.1).map (fun jk => jet jk.1 g * jet jk.2 (a i))).sum) *
          jet pq.2 gi)).sum -
      ((splits w).map (fun pq => jet (pq.1 ++ [i]) g * jet pq.2 gi)).sum) := by
  intro M Field W splits D hD jet
  classical
  let J : W → Field →ₗ[ℝ] Field := fun w =>
    w.foldr (fun i y => (D i).comp y) (LinearMap.id : Field →ₗ[ℝ] Field)
  have hJ (w : W) (f : Field) : J w f = jet w f := by
    induction w with
    | nil => rfl
    | cons i w ih => exact congrArg (D i) ih
  have jsum (w : W) (l : List Field) :
      jet w l.sum = (l.map (jet w)).sum := by
    calc
      _ = J w l.sum := (hJ w l.sum).symm
      _ = (l.map (J w)).sum := map_list_sum (J w) l
      _ = _ := congrArg List.sum (List.map_congr_left (fun f _ => hJ w f))
  have jsub (w : W) (f g : Field) : jet w (f - g) = jet w f - jet w g := by
    calc
      _ = J w (f - g) := (hJ _ _).symm
      _ = J w f - J w g := map_sub (J w) f g
      _ = _ := by rw [hJ, hJ]
  have jappend (w : W) (i : Fin 4) (f : Field) :
      jet w (D i f) = jet (w ++ [i]) f := by
    induction w with
    | nil => rfl
    | cons j w ih => exact congrArg (D j) ih
  have hp (w : W) (f g : Field) :
      jet w (f * g) = ((splits w).map (fun pq => jet pq.1 f * jet pq.2 g)).sum := by
    induction w with
    | nil => simp [jet, splits]
    | cons i w ih =>
      change D i (jet w (f * g)) = _
      rw [ih, map_list_sum]
      simp only [splits, List.foldr_cons, List.map_append, List.map_map, List.sum_append,
        Function.comp_def]
      simp only [hD]
      rw [List.sum_map_add]
      rfl
  refine ⟨hp, ?_⟩
  intro w g gi a i
  rw [jsub, hp w (g * a i) gi, hp w (D i g) gi]
  congr 1
  · apply congrArg List.sum
    apply List.map_congr_left
    intro pq hpq
    rw [hp pq.1 g (a i)]
  · apply congrArg List.sum
    apply List.map_congr_left
    intro pq hpq
    rw [jappend]


run_cmd recordBoundary "AGY09_DECL_4_BEGIN"

 theorem same_native_gauge_intertwining_is_the_actual_direct_orbit :
let M := Matrix (Fin 2) (Fin 2) ℂ;
let Field := E4 → M;
∀ (G : Type u) [Group G] (X : Type v)
  (ρ : G →* (E4 → Mˣ)) (D : Fin 4 → Field →ₗ[ℝ] Field)
  (read : X → Fin 4 → Field),
  Function.Injective read →
  (∀ g x, ((ρ g x : Mˣ) : M) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
  (∀ i, D i (1 : Field) = 0) →
  (∀ i f g, D i (f * g) = D i f * g + f * D i g) →
  let val := fun (g : G) (x : E4) => ((ρ g x : Mˣ) : M);
  let inv := fun (g : G) (x : E4) => (((ρ g x)⁻¹ : Mˣ) : M);
  let act := fun (g : G) (a : X) (i : Fin 4) (x : E4) =>
    val g x * read a i x * inv g x - (D i (val g)) x * inv g x;
  let R := fun (a b : X) => ∃ g : G, ∀ (i : Fin 4) (x : E4),
    read b i x * val g x = val g x * read a i x - (D i (val g)) x;
  (∀ (g : G) (a : X), ∃ b : X, read b = act g a) →
  ∃ σ : MulAction G X,
    letI : MulAction G X := σ;
    (∀ (g : G) (a : X), read (g • a) = act g a) ∧
    (∀ (a b : X), R a b ↔ ∃ g : G, g • a = b) ∧
    Equivalence R ∧
    (∀ (a b : X), Relation.EqvGen R a b ↔ R a b) := by
  intro M Field G instG X ρ D read hinj _hsu hD1 hD
  intro val inv act R hc
  classical
  let A (g : G) (a : Fin 4 → Field) : Fin 4 → Field :=
    fun i => val g * a i * inv g - D i (val g) * inv g
  have hv1 : val 1 = (1 : Field) := by funext x; change ((ρ 1 x : Mˣ) : M) = (1 : M); simp
  have hv (g h : G) : val (g * h) = val g * val h := by
    ext x; simp [val, map_mul]
  have hi1 : inv 1 = (1 : Field) := by funext x; change (((ρ 1 x)⁻¹ : Mˣ) : M) = (1 : M); simp
  have hi (g h : G) : inv (g * h) = inv h * inv g := by
    ext x; simp [inv, map_mul, mul_inv_rev]
  have hvi (g : G) : val g * inv g = (1 : Field) := by
    funext x
    change ((ρ g x : Mˣ) : M) * (((ρ g x)⁻¹ : Mˣ) : M) = (1 : M)
    exact Units.mul_inv _
  have hiv (g : G) : inv g * val g = (1 : Field) := by
    funext x
    change (((ρ g x)⁻¹ : Mˣ) : M) * ((ρ g x : Mˣ) : M) = (1 : M)
    exact Units.inv_mul _
  have hA1 (a : Fin 4 → Field) : A 1 a = a := by
    funext i
    simp [A, hv1, hi1, hD1]
  have hAmul (g h : G) (a : Fin 4 → Field) : A (g * h) a = A g (A h a) := by
    funext i
    simp only [A, hv, hi, hD, mul_sub, sub_mul, add_mul, mul_add, mul_assoc]
    rw [← mul_assoc (val h) (inv h) (inv g), hvi h, one_mul]
    abel
  change ∀ g a, ∃ b, read b = A g (read a) at hc
  let sm (g : G) (a : X) : X := Classical.choose (hc g a)
  have hs (g : G) (a : X) : read (sm g a) = A g (read a) := Classical.choose_spec (hc g a)
  let σ : MulAction G X := {
    smul := sm
    one_smul := fun a => hinj (by change read (sm 1 a) = read a; rw [hs, hA1])
    mul_smul := fun g h a => hinj (by change read (sm (g * h) a) = read (sm g (sm h a)); rw [hs, hs, hs, hAmul]) }
  refine ⟨σ, ?_⟩
  letI : MulAction G X := σ
  have hs' (g : G) (a : X) : read (g • a) = act g a := hs g a
  have hr (a b : X) : R a b ↔ ∃ g : G, g • a = b := by
    constructor
    · rintro ⟨g, hg⟩
      refine ⟨g, hinj ?_⟩
      rw [hs']
      change A g (read a) = read b
      funext i
      have he : read b i * val g = val g * read a i - D i (val g) := funext (hg i)
      have he' := congrArg (fun f : Field => f * inv g) he
      simpa only [A, sub_mul, mul_assoc, hvi, mul_one] using he'.symm
    · rintro ⟨g, rfl⟩
      refine ⟨g, ?_⟩
      have he (i : Fin 4) : read (g • a) i * val g = val g * read a i - D i (val g) := by
        rw [hs']
        change (val g * read a i * inv g - D i (val g) * inv g) * val g = _
        simp only [sub_mul, mul_assoc, hiv, mul_one]
      exact fun i x => congrFun (he i) x
  have heq : Equivalence R := {
    refl := fun a => (hr a a).mpr ⟨1, one_smul G a⟩
    symm := by
      intro a b hab
      obtain ⟨g, rfl⟩ := (hr a b).mp hab
      exact (hr (g • a) a).mpr ⟨g⁻¹, inv_smul_smul g a⟩
    trans := by
      intro a b c hab hbc
      obtain ⟨g, rfl⟩ := (hr a b).mp hab
      obtain ⟨h, rfl⟩ := (hr (g • a) c).mp hbc
      exact (hr a (h • g • a)).mpr ⟨h * g, mul_smul h g a⟩ }
  exact ⟨hs', hr, heq, fun _ _ => heq.eqvGen_iff⟩




run_cmd recordBoundary "AGY09_SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalSobolevGaugeActionAndOrbit
