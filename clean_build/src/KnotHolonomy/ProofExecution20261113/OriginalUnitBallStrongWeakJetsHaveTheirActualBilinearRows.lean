import KnotHolonomy.ProofExecution20261113.OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallQuadraticCurvatureHasItsActualCriticalProducts

noncomputable section
open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal ContDiff
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallStrongWeakJetsHaveTheirActualBilinearRows

universe u v w

abbrev E4 := S4StereographicMetric.E4
abbrev Ball := Metric.ball (0 : E4) 1
abbrev μ : Measure E4 := (volume : Measure E4).restrict Ball

abbrev D {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (F : E4 → W) (i : Fin 4) (x : E4) :=
  fderiv ℝ F x (S4StereographicMetric.basis i)

def smoothCore {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : Lp W 3 μ) (g : Fin 4 → Lp W 3 μ) (F : ℕ → E4 → W) : Prop :=
  (∀ n, ContDiff ℝ ∞ (F n)) ∧
  Tendsto (fun n => eLpNorm (fun x => F n x - f x) 3 μ) atTop (𝓝 0) ∧
  ∀ i, Tendsto (fun n => eLpNorm (fun x => D (F n) i x - g i x) 3 μ) atTop (𝓝 0)

def ExpectedActualBilinearFirstWeakRows : Prop :=
  ∀ (U : Type u) [NormedAddCommGroup U] [NormedSpace ℝ U]
    (V : Type v) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (W : Type w) [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (b : U →L[ℝ] V →L[ℝ] W)
    (f : Lp U 3 μ) (f' : Fin 4 → Lp U 3 μ)
    (g : Lp V 3 μ) (g' : Fin 4 → Lp V 3 μ)
    (F : ℕ → E4 → U) (G : ℕ → E4 → V),
    smoothCore f f' F → smoothCore g g' G →
    ∃ (p : Lp W (3 / 2) μ) (p' : Fin 4 → Lp W (3 / 2) μ),
      (fun x : E4 => p x) =ᵐ[μ] (fun x => b (f x) (g x)) ∧
      (∀ i, (fun x : E4 => p' i x) =ᵐ[μ]
        fun x => b (f' i x) (g x) + b (f x) (g' i x)) ∧
      ∀ i (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ball →
        (∫ x : E4, ψ x • p' i x ∂μ) = -(∫ x : E4, D ψ i x • p x ∂μ)


local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

local instance : Fact (1 ≤ (3 / 2 : ℝ≥0∞)) := ⟨by
  rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]
  norm_num⟩

local instance : ENNReal.HolderTriple (3 : ℝ≥0∞) 3 (3 / 2) where
  inv_add_inv_eq_inv := by
    rw [← two_mul, ENNReal.inv_div (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      div_eq_mul_inv]

local instance : ENNReal.HolderConjugate (3 : ℝ≥0∞) (3 / 2) where
  inv_add_inv_eq_inv := by
    rw [← ENNReal.HolderTriple.inv_add_inv_eq_inv 3 3 (3 / 2), ← add_assoc,
      ← two_mul,
      show (2 : ℝ≥0∞) * 3⁻¹ + 3⁻¹ = (2 + 1) * 3⁻¹ by rw [add_mul, one_mul],
      show (2 : ℝ≥0∞) + 1 = 3 by norm_num,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), inv_one]

private instance : IsFiniteMeasure μ := by
  constructor
  rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
  exact measure_ball_lt_top

private theorem memLp_three_of_continuous {W : Type*} [NormedAddCommGroup W]
    {F : E4 → W} (hF : Continuous F) : MemLp F 3 μ := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E4) 1).exists_bound_of_continuousOn hF.continuousOn
  refine (memLp_top_of_bound hF.aestronglyMeasurable C ?_).mono_exponent le_top
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
  exact hC x (Metric.ball_subset_closedBall hx)

private theorem directional_continuous {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : E4 → W} (hF : ContDiff ℝ ∞ F) (i : Fin 4) : Continuous (D F i) :=
  (hF.continuous_fderiv (by simp)).clm_apply continuous_const

private theorem tendsto_ball_toLp_three {W : Type*} [NormedAddCommGroup W]
    {F : ℕ → E4 → W} {f : Lp W 3 μ} (hF : ∀ n, MemLp (F n) 3 μ)
    (h : Tendsto (fun n => eLpNorm (fun x => F n x - f x) 3 μ) atTop (𝓝 0)) :
    Tendsto (fun n => (hF n).toLp (F n)) atTop (𝓝 f) := by
  have hco : (Lp.memLp f).toLp (fun x => f x) = f :=
    Lp.ext ((Lp.memLp f).coeFn_toLp)
  rw [← hco]
  exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' F hF (fun x => f x) (Lp.memLp f)).2 h

section Bilinear

variable {U : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U]
  {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W]

private def productLp (b : U →L[ℝ] V →L[ℝ] W) :
    Lp U 3 μ →L[ℝ] Lp V 3 μ →L[ℝ] Lp W (3 / 2) μ :=
  b.holderL μ 3 3 (3 / 2)

set_option maxHeartbeats 800000 in
private theorem tendsto_productLp (b : U →L[ℝ] V →L[ℝ] W)
    {a : ℕ → Lp U 3 μ} {c : ℕ → Lp V 3 μ} {x : Lp U 3 μ} {y : Lp V 3 μ}
    (ha : Tendsto a atTop (𝓝 x)) (hc : Tendsto c atTop (𝓝 y)) :
    Tendsto (fun n => productLp b (a n) (c n)) atTop (𝓝 (productLp b x y)) := by
  let eval : Lp U 3 μ × Lp V 3 μ → Lp W (3 / 2) μ :=
    fun z => productLp b z.1 z.2
  have hcont : Continuous eval := (productLp b).continuous₂
  have hpair : Tendsto (fun n => (a n, c n)) atTop (𝓝 (x, y)) := ha.prodMk_nhds hc
  change Tendsto (eval ∘ (fun n => (a n, c n))) atTop (𝓝 (eval (x, y)))
  exact (hcont.tendsto (x, y)).comp hpair

private theorem read_productLp (b : U →L[ℝ] V →L[ℝ] W)
    {a : Lp U 3 μ} {c : Lp V 3 μ} {f : E4 → U} {g : E4 → V}
    (ha : (fun x => a x) =ᵐ[μ] f) (hc : (fun x => c x) =ᵐ[μ] g) :
    (fun x => productLp b a c x) =ᵐ[μ] fun x => b (f x) (g x) := by
  refine (b.coeFn_holder (r := (3 / 2)) a c).trans ?_
  filter_upwards [ha, hc] with x hax hcx
  rw [hax, hcx]

private theorem read_product_row (b : U →L[ℝ] V →L[ℝ] W)
    {a a' : Lp U 3 μ} {c c' : Lp V 3 μ}
    {f f' : E4 → U} {g g' : E4 → V}
    (ha : (fun x => a x) =ᵐ[μ] f) (ha' : (fun x => a' x) =ᵐ[μ] f')
    (hc : (fun x => c x) =ᵐ[μ] g) (hc' : (fun x => c' x) =ᵐ[μ] g') :
    (fun x => (productLp b a' c + productLp b a c') x) =ᵐ[μ]
      fun x => b (f' x) (g x) + b (f x) (g' x) := by
  filter_upwards [Lp.coeFn_add (productLp b a' c) (productLp b a c'),
    read_productLp b ha' hc, read_productLp b ha hc'] with x hsum h₁ h₂
  simpa only [Pi.add_apply, h₁, h₂] using hsum

private theorem directional_product (b : U →L[ℝ] V →L[ℝ] W)
    {F : E4 → U} {G : E4 → V} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (i : Fin 4) (x : E4) :
    D (fun y => b (F y) (G y)) i x =
      b (D F i x) (G x) + b (F x) (D G i x) := by
  have hf := (hF.differentiable (by simp) x).hasFDerivAt
  have hg := (hG.differentiable (by simp) x).hasFDerivAt
  change fderiv ℝ (fun y => (⇑b ∘ F) y (G y)) x (S4StereographicMetric.basis i) = _
  rw [((b.hasFDerivAt.comp x hf).clm_apply hg).fderiv]
  simp [D, add_comm]

end Bilinear

section Testing

variable {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

private def testPair (ψ : E4 → ℝ) (hψ : Continuous ψ) : Lp W (3 / 2) μ →L[ℝ] W :=
  (ContinuousLinearMap.lsmul ℝ ℝ).lpPairing μ 3 (3 / 2)
    ((memLp_three_of_continuous hψ).toLp ψ)

private theorem testPair_read (ψ : E4 → ℝ) (hψ : Continuous ψ)
    {q : Lp W (3 / 2) μ} {v : E4 → W} (hq : (fun x => q x) =ᵐ[μ] v) :
    testPair ψ hψ q = ∫ x, ψ x • v x ∂μ := by
  unfold testPair
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [(memLp_three_of_continuous hψ).coeFn_toLp, hq] with x h₁ h₂
  rw [h₁, h₂]
  rfl

omit [CompleteSpace W] in
private theorem smooth_directional_ibp {H : E4 → W} (hH : ContDiff ℝ ∞ H)
    {ψ : E4 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ Ball) (i : Fin 4) :
    (∫ x : E4, ψ x • D H i x ∂μ) = -(∫ x : E4, D ψ i x • H x ∂μ) := by
  have hDerivSupp : tsupport (D ψ i) ⊆ Ball :=
    (tsupport_fderiv_apply_subset ℝ _).trans hs
  have hψDc : HasCompactSupport (D ψ i) := hψc.fderiv_apply ℝ _
  have h₁ : Integrable (fun x : E4 => D ψ i x • H x) volume :=
    ((directional_continuous hψ i).smul hH.continuous).integrable_of_hasCompactSupport hψDc.smul_right
  have h₂ : Integrable (fun x : E4 => ψ x • D H i x) volume :=
    (hψ.continuous.smul (directional_continuous hH i)).integrable_of_hasCompactSupport hψc.smul_right
  have h₃ : Integrable (fun x : E4 => ψ x • H x) volume :=
    (hψ.continuous.smul hH.continuous).integrable_of_hasCompactSupport hψc.smul_right
  have hLeft : (∫ x : E4, ψ x • D H i x ∂μ) = ∫ x : E4, ψ x • D H i x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)), zero_smul]
  have hRight : (∫ x : E4, D ψ i x • H x ∂μ) = ∫ x : E4, D ψ i x • H x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hDerivSupp h)), zero_smul]
  rw [hLeft, hRight]
  exact integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable h₁ h₂ h₃
    (fun x _ => hψ.differentiable (by simp) x) (fun x _ => hH.differentiable (by simp) x)

end Testing

theorem the_same_strong_weak_jets_have_their_actual_bilinear_rows :
    ExpectedActualBilinearFirstWeakRows.{u, v, w} := by
  intro U _ _ V _ _ W _ _ _ b f f' g g' F G hF hG
  have hF₀ (n : ℕ) : MemLp (F n) 3 μ := memLp_three_of_continuous (hF.1 n).continuous
  have hG₀ (n : ℕ) : MemLp (G n) 3 μ := memLp_three_of_continuous (hG.1 n).continuous
  have hF₁ (i : Fin 4) (n : ℕ) : MemLp (D (F n) i) 3 μ :=
    memLp_three_of_continuous (directional_continuous (hF.1 n) i)
  have hG₁ (i : Fin 4) (n : ℕ) : MemLp (D (G n) i) 3 μ :=
    memLp_three_of_continuous (directional_continuous (hG.1 n) i)
  let fₙ (n : ℕ) := (hF₀ n).toLp (F n)
  let gₙ (n : ℕ) := (hG₀ n).toLp (G n)
  let f'ₙ (i : Fin 4) (n : ℕ) := (hF₁ i n).toLp (D (F n) i)
  let g'ₙ (i : Fin 4) (n : ℕ) := (hG₁ i n).toLp (D (G n) i)
  have hf₀ : Tendsto fₙ atTop (𝓝 f) := tendsto_ball_toLp_three hF₀ hF.2.1
  have hg₀ : Tendsto gₙ atTop (𝓝 g) := tendsto_ball_toLp_three hG₀ hG.2.1
  have hf₁ (i : Fin 4) : Tendsto (f'ₙ i) atTop (𝓝 (f' i)) :=
    tendsto_ball_toLp_three (hF₁ i) (hF.2.2 i)
  have hg₁ (i : Fin 4) : Tendsto (g'ₙ i) atTop (𝓝 (g' i)) :=
    tendsto_ball_toLp_three (hG₁ i) (hG.2.2 i)
  let p := productLp b f g
  let p' (i : Fin 4) := productLp b (f' i) g + productLp b f (g' i)
  let pₙ (n : ℕ) := productLp b (fₙ n) (gₙ n)
  let p'ₙ (i : Fin 4) (n : ℕ) := productLp b (f'ₙ i n) (gₙ n) + productLp b (fₙ n) (g'ₙ i n)
  have hp₀ : Tendsto pₙ atTop (𝓝 p) := tendsto_productLp b hf₀ hg₀
  have hp₁ (i : Fin 4) : Tendsto (p'ₙ i) atTop (𝓝 (p' i)) :=
    (tendsto_productLp b (hf₁ i) hg₀).add (tendsto_productLp b hf₀ (hg₁ i))
  refine ⟨p, p', read_productLp b .rfl .rfl,
    fun i => read_product_row b .rfl .rfl .rfl .rfl, ?_⟩
  intro i ψ hψ hψc hψB
  let H (n : ℕ) (x : E4) := b (F n x) (G n x)
  have hH (n : ℕ) : ContDiff ℝ ∞ (H n) := (b.contDiff.comp (hF.1 n)).clm_apply (hG.1 n)
  have hRead (n : ℕ) : (fun x => pₙ n x) =ᵐ[μ] H n :=
    read_productLp b (hF₀ n).coeFn_toLp (hG₀ n).coeFn_toLp
  have hRead' (n : ℕ) : (fun x => p'ₙ i n x) =ᵐ[μ] D (H n) i := by
    refine (read_product_row b (hF₀ n).coeFn_toLp (hF₁ i n).coeFn_toLp
      (hG₀ n).coeFn_toLp (hG₁ i n).coeFn_toLp).trans ?_
    exact Eventually.of_forall fun x => (directional_product b (hF.1 n) (hG.1 n) i x).symm
  let L : Lp W (3 / 2) μ →L[ℝ] W := testPair ψ hψ.continuous
  let R : Lp W (3 / 2) μ →L[ℝ] W := testPair (D ψ i) (directional_continuous hψ i)
  have hSmoothIBP (n : ℕ) : L (p'ₙ i n) = -R (pₙ n) := by
    change testPair ψ hψ.continuous (p'ₙ i n) =
      -testPair (D ψ i) (directional_continuous hψ i) (pₙ n)
    rw [testPair_read _ _ (hRead' n), testPair_read _ _ (hRead n)]
    exact smooth_directional_ibp (hH n) hψ hψc hψB i
  have hLp : Tendsto (fun n => L (p'ₙ i n)) atTop (𝓝 (L (p' i))) :=
    (L.continuous.tendsto _).comp (hp₁ i)
  have hRp : Tendsto (fun n => -R (pₙ n)) atTop (𝓝 (-R p)) :=
    ((R.continuous.tendsto _).comp hp₀).neg
  have heq : L (p' i) = -R p := tendsto_nhds_unique hLp (hRp.congr fun n => (hSmoothIBP n).symm)
  change testPair ψ hψ.continuous (p' i) = -testPair (D ψ i) (directional_continuous hψ i) p at heq
  rwa [testPair_read _ _ (.rfl : (fun x => p' i x) =ᵐ[μ] (fun x => p' i x)),
    testPair_read _ _ (.rfl : (fun x => p x) =ᵐ[μ] (fun x => p x))] at heq



end KnotHolonomy.ProofExecution20261113.OriginalUnitBallStrongWeakJetsHaveTheirActualBilinearRows
