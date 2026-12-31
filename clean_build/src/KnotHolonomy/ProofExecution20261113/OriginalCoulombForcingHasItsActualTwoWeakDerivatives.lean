import KnotHolonomy.ProofExecution20261113.OriginalCoulombSameFieldHasItsActualHigherWeakJets
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

noncomputable section

open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal ContDiff BigOperators Pointwise

set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalCoulombForcingHasItsActualTwoWeakDerivatives

export OriginalCoulombSameFieldHasItsActualHigherWeakJets
  (E4 C4 firstWeakJet weakFirstOrder actualFirstOrder)

abbrev Op := C4 →L[ℂ] C4

def firstDuhamel (U : ℝ → ℝ → E4 → Op) (D : Fin 4 → ℝ → E4 → Op)
    (i : Fin 4) (t : ℝ) (x : E4) : Op :=
  ∫ s in Icc 0 t, (U t s x).comp ((D i s x).comp (U s 0 x))

def secondDuhamel (U : ℝ → ℝ → E4 → Op) (D : Fin 4 → ℝ → E4 → Op)
    (H : Fin 4 → Fin 4 → ℝ → E4 → Op)
    (i j : Fin 4) (t : ℝ) (x : E4) : Op :=
  ∫ s in Icc 0 t, (U t s x).comp
    ((H i j s x).comp (U s 0 x) +
      (D i s x).comp (firstDuhamel U D j s x) +
      (D j s x).comp (firstDuhamel U D i s x))

private abbrev L2C := Lp C4 2 (volume : Measure E4)
private abbrev Color := Fin 2 × Fin 2
private abbrev dx {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E4 → E) (i : Fin 4) (x : E4) :=
  fderiv ℝ f x (S4StereographicMetric.basis i)

private theorem dx_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E4 → E} (hf : ContDiff ℝ ∞ f) (i : Fin 4) : ContDiff ℝ ∞ (dx f i) :=
  (ContinuousLinearMap.apply ℝ E (S4StereographicMetric.basis i)).contDiff.comp
    (hf.fderiv_right (by simp))

private theorem clm_dx {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F)
    {f : E4 → E} (hf : ContDiff ℝ ∞ f) (i : Fin 4) (x : E4) :
    dx (fun y => L (f y)) i x = L (dx f i x) := by
  change fderiv ℝ (L ∘ f) x (S4StereographicMetric.basis i) = _
  rw [(L.hasFDerivAt.comp x ((hf.differentiable (by simp)) x).hasFDerivAt).fderiv]
  rfl

private theorem compact_comp_clm {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {f : E4 → E} (hf : HasCompactSupport f) :
    HasCompactSupport (fun x => L (f x)) :=
  hf.mono (fun _ hx h0 => hx (by simp [h0]))

private theorem integral_pair_lp_right {ψ : E4 → C4} (hψ : MemLp ψ 2 volume) (u : L2C) :
    (∫ x : E4, inner ℂ (ψ x) (u x)) = inner ℂ (hψ.toLp ψ) u := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hψ.coeFn_toLp] with x hx
  rw [hx]

private theorem integrable_pair_c4 {f g : E4 → C4}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Integrable (fun x : E4 => inner ℂ (f x) (g x)) := by
  apply (L2.integrable_inner (𝕜 := ℂ) (hf.toLp f) (hg.toLp g)).congr
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
  rw [hfx, hgx]

private theorem firstWeakJet_congr {v v' j j' : E4 → C4} {i : Fin 4}
    (h : firstWeakJet v j i) (hv : v =ᵐ[volume] v') (hj : j =ᵐ[volume] j') :
    firstWeakJet v' j' i := by
  intro φ hφ hc
  rw [← integral_congr_ae (hj.mono fun x hx => congrArg (inner ℂ (φ x)) hx),
    ← integral_congr_ae (hv.mono fun x hx => congrArg (inner ℂ (dx φ i x)) hx)]
  exact h φ hφ hc

theorem the_same_unitary_insertions_have_their_first_and_second_norm_bounds :
∀ (U : ℝ → ℝ → E4 → Op) (D : Fin 4 → ℝ → E4 → Op)
    (H : Fin 4 → Fin 4 → ℝ → E4 → Op)
    (t : ℝ) (x : E4) (i j : Fin 4),
    (∀ s ∈ Icc 0 t, ‖U t s x‖ ≤ 1 ∧ ‖U s 0 x‖ ≤ 1) →
    IntegrableOn (fun s => (U t s x).comp ((D i s x).comp (U s 0 x))) (Icc 0 t) →
    IntegrableOn (fun s => ‖D i s x‖) (Icc 0 t) →
    IntegrableOn (fun s => (U t s x).comp
      ((H i j s x).comp (U s 0 x) +
        (D i s x).comp (firstDuhamel U D j s x) +
        (D j s x).comp (firstDuhamel U D i s x))) (Icc 0 t) →
    IntegrableOn (fun s => ‖H i j s x‖ + ‖D i s x‖ * ‖firstDuhamel U D j s x‖ +
      ‖D j s x‖ * ‖firstDuhamel U D i s x‖) (Icc 0 t) →
    ‖firstDuhamel U D i t x‖ ≤ (∫ s in Icc 0 t, ‖D i s x‖) ∧
    ‖secondDuhamel U D H i j t x‖ ≤ ∫ s in Icc 0 t,
      ‖H i j s x‖ + ‖D i s x‖ * ‖firstDuhamel U D j s x‖ +
        ‖D j s x‖ * ‖firstDuhamel U D i s x‖ := by
  intro U D H t x i j hU hInt1 hInt1B hInt2 hInt2B
  constructor
  · calc
      ‖firstDuhamel U D i t x‖
          ≤ ∫ s in Icc 0 t, ‖(U t s x).comp ((D i s x).comp (U s 0 x))‖ :=
            norm_integral_le_integral_norm _
      _ ≤ ∫ s in Icc 0 t, ‖D i s x‖ := by
            refine setIntegral_mono_on hInt1.norm hInt1B measurableSet_Icc fun s hs => ?_
            calc
              ‖(U t s x).comp ((D i s x).comp (U s 0 x))‖
                  ≤ ‖U t s x‖ * ‖(D i s x).comp (U s 0 x)‖ :=
                    ContinuousLinearMap.opNorm_comp_le _ _
              _ ≤ 1 * ‖(D i s x).comp (U s 0 x)‖ :=
                    mul_le_mul_of_nonneg_right (hU s hs).1 (norm_nonneg _)
              _ = ‖(D i s x).comp (U s 0 x)‖ := one_mul _
              _ ≤ ‖D i s x‖ * ‖U s 0 x‖ := ContinuousLinearMap.opNorm_comp_le _ _
              _ ≤ ‖D i s x‖ * 1 := mul_le_mul_of_nonneg_left (hU s hs).2 (norm_nonneg _)
              _ = ‖D i s x‖ := mul_one _
  · calc
      ‖secondDuhamel U D H i j t x‖
          ≤ ∫ s in Icc 0 t, ‖(U t s x).comp
              ((H i j s x).comp (U s 0 x) +
                (D i s x).comp (firstDuhamel U D j s x) +
                (D j s x).comp (firstDuhamel U D i s x))‖ :=
            norm_integral_le_integral_norm _
      _ ≤ ∫ s in Icc 0 t,
            ‖H i j s x‖ + ‖D i s x‖ * ‖firstDuhamel U D j s x‖ +
              ‖D j s x‖ * ‖firstDuhamel U D i s x‖ := by
            refine setIntegral_mono_on hInt2.norm hInt2B measurableSet_Icc fun s hs => ?_
            let Z : Op :=
              (H i j s x).comp (U s 0 x) +
                (D i s x).comp (firstDuhamel U D j s x) +
                (D j s x).comp (firstDuhamel U D i s x)
            calc
              ‖(U t s x).comp Z‖
                  ≤ ‖U t s x‖ * ‖Z‖ := ContinuousLinearMap.opNorm_comp_le _ _
              _ ≤ 1 * ‖Z‖ := mul_le_mul_of_nonneg_right (hU s hs).1 (norm_nonneg _)
              _ = ‖Z‖ := one_mul _
              _ ≤ ‖(H i j s x).comp (U s 0 x) + (D i s x).comp (firstDuhamel U D j s x)‖ +
                    ‖(D j s x).comp (firstDuhamel U D i s x)‖ := norm_add_le _ _
              _ ≤ (‖(H i j s x).comp (U s 0 x)‖ + ‖(D i s x).comp (firstDuhamel U D j s x)‖) +
                    ‖(D j s x).comp (firstDuhamel U D i s x)‖ :=
                  add_le_add (norm_add_le _ _) le_rfl
              _ ≤ (‖H i j s x‖ * ‖U s 0 x‖ + ‖D i s x‖ * ‖firstDuhamel U D j s x‖) +
                    ‖D j s x‖ * ‖firstDuhamel U D i s x‖ :=
                  add_le_add
                    (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
                      (ContinuousLinearMap.opNorm_comp_le _ _))
                    (ContinuousLinearMap.opNorm_comp_le _ _)
              _ ≤ (‖H i j s x‖ * 1 + ‖D i s x‖ * ‖firstDuhamel U D j s x‖) +
                    ‖D j s x‖ * ‖firstDuhamel U D i s x‖ :=
                  add_le_add
                    (add_le_add (mul_le_mul_of_nonneg_left (hU s hs).2 (norm_nonneg _)) le_rfl)
                    le_rfl
              _ = ‖H i j s x‖ + ‖D i s x‖ * ‖firstDuhamel U D j s x‖ +
                    ‖D j s x‖ * ‖firstDuhamel U D i s x‖ := by ring

theorem the_same_physical_weak_test_is_closed_in_strong_l2 :
∀ (i : Fin 4) (f df : ℕ → Lp C4 2 (volume : Measure E4))
    (g G : Lp C4 2 (volume : Measure E4)),
    Tendsto f atTop (nhds g) → Tendsto df atTop (nhds G) →
    (∀ n, firstWeakJet (f n) (df n) i) → firstWeakJet g G i := by
  intro i f df g G hf hdf hJet φ hφ hφc
  have hp : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hφc
  have hdp : MemLp (dx φ i) 2 volume :=
    (dx_smooth hφ i).continuous.memLp_of_hasCompactSupport
      (hφc.fderiv_apply ℝ (S4StereographicMetric.basis i))
  have hEq : ∀ n : ℕ, inner ℂ (hp.toLp φ) (df n) = -inner ℂ (hdp.toLp (dx φ i)) (f n) := by
    intro n
    rw [← integral_pair_lp_right hp (df n), ← integral_pair_lp_right hdp (f n)]
    exact hJet n φ hφ hφc
  have hLimLeft : Tendsto (fun n => inner ℂ (hp.toLp φ) (df n)) atTop
      (𝓝 (inner ℂ (hp.toLp φ) G)) :=
    (tendsto_const_nhds (x := hp.toLp φ)).inner (𝕜 := ℂ) hdf
  have hLimRight : Tendsto (fun n => -inner ℂ (hdp.toLp (dx φ i)) (f n)) atTop
      (𝓝 (-inner ℂ (hdp.toLp (dx φ i)) g)) :=
    ((tendsto_const_nhds (x := hdp.toLp (dx φ i))).inner (𝕜 := ℂ) hf).neg
  rw [integral_pair_lp_right hp G, integral_pair_lp_right hdp g]
  exact tendsto_nhds_unique hLimLeft (hLimRight.congr fun n => (hEq n).symm)

private def eBasis (c : Color) : C4 :=
  PiLp.single 2 c (1 : ℂ)

private def projRe (c : Color) : C4 →L[ℝ] ℝ :=
  Complex.reCLM.comp (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Color => ℂ) c)

private def projIm (c : Color) : C4 →L[ℝ] ℝ :=
  Complex.imCLM.comp (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Color => ℂ) c)

private theorem piLp_sum_apply {ι : Type*} (s : Finset ι) (g : ι → C4) (c₀ : Color) :
    (∑ k ∈ s, g k) c₀ = ∑ k ∈ s, g k c₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]

private theorem c4_real_basis_expand (z : C4) :
    z = ∑ c : Color, (projRe c z • eBasis c + projIm c z • (Complex.I • eBasis c)) := by
  apply PiLp.ext
  intro c₀
  rw [piLp_sum_apply]
  rw [Finset.sum_eq_single c₀]
  · change z c₀ =
      (z c₀).re • eBasis c₀ c₀ + (z c₀).im • (Complex.I • eBasis c₀) c₀
    simp only [eBasis, PiLp.smul_apply, PiLp.single_apply, ↓reduceIte,
      Complex.real_smul, smul_eq_mul, mul_one]
    exact (Complex.re_add_im (z c₀)).symm
  · intro c _ hne
    have h0 : eBasis c c₀ = 0 := by
      simp [eBasis, Ne.symm hne]
    simp [PiLp.add_apply, PiLp.smul_apply, h0]
  · intro h
    exact False.elim (h (Finset.mem_univ c₀))

private theorem op_weak_row_const_vec_test
    {a w : C4} {f df : E4 → Op} {i : Fin 4}
    (hRow : ∀ ψ : E4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      Integrable (fun x : E4 => ψ x • df x) ∧
      Integrable (fun x : E4 => dx ψ i x • f x) ∧
      (∫ x : E4, ψ x • df x) = -(∫ x : E4, dx ψ i x • f x))
    {ψ : E4 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    (∫ x : E4, inner ℂ (ψ x • w) (df x a)) =
      -(∫ x : E4, inner ℂ (dx ψ i x • w) (f x a)) := by
  let L : Op →L[ℝ] ℂ :=
    ((innerSL ℂ w).comp (ContinuousLinearMap.apply ℂ C4 a)).restrictScalars ℝ
  have hLsmul : ∀ (r : ℝ) (T : Op), L (r • T) = inner ℂ (r • w) (T a) := by
    intro r T
    rw [map_smul]
    change r • inner ℂ w (T a) = inner ℂ (r • w) (T a)
    exact (inner_smul_real_left w (T a) r).symm
  obtain ⟨hInt1, hInt2, hEq⟩ := hRow ψ hψ hψc
  have h1 : (∫ x : E4, inner ℂ (ψ x • w) (df x a)) = L (∫ x : E4, ψ x • df x) := by
    rw [← L.integral_comp_comm hInt1]
    congr 1
    funext x
    exact (hLsmul (ψ x) (df x)).symm
  have h2 : (∫ x : E4, inner ℂ (dx ψ i x • w) (f x a)) = L (∫ x : E4, dx ψ i x • f x) := by
    rw [← L.integral_comp_comm hInt2]
    congr 1
    funext x
    exact (hLsmul (dx ψ i x) (f x)).symm
  rw [h1, h2, hEq, map_neg]

theorem the_same_output_evaluation_preserves_the_actual_ordered_weak_row :
∀ (a : C4) (f df : E4 → Op) (i : Fin 4),
    MemLp f 2 volume → MemLp df 2 volume →
    (∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Integrable (fun x : E4 => φ x • df x) ∧
      Integrable (fun x : E4 => fderiv ℝ φ x (S4StereographicMetric.basis i) • f x) ∧
      (∫ x : E4, φ x • df x) =
        -(∫ x : E4, fderiv ℝ φ x (S4StereographicMetric.basis i) • f x)) →
    MemLp (fun x => f x a) 2 volume ∧ MemLp (fun x => df x a) 2 volume ∧
    firstWeakJet (fun x => f x a) (fun x => df x a) i := by
  intro a f df i hf hdf hRow
  have hfa : MemLp (fun x => f x a) 2 volume :=
    hf.continuousLinearMap_comp (ContinuousLinearMap.apply ℂ C4 a)
  have hdfa : MemLp (fun x => df x a) 2 volume :=
    hdf.continuousLinearMap_comp (ContinuousLinearMap.apply ℂ C4 a)
  refine ⟨hfa, hdfa, ?_⟩
  intro φ hφ hφc
  let φRe (c : Color) (x : E4) : ℝ := projRe c (φ x)
  let φIm (c : Color) (x : E4) : ℝ := projIm c (φ x)
  have hφReS : ∀ c : Color, ContDiff ℝ ∞ (φRe c) := fun c => (projRe c).contDiff.comp hφ
  have hφImS : ∀ c : Color, ContDiff ℝ ∞ (φIm c) := fun c => (projIm c).contDiff.comp hφ
  have hφReC : ∀ c : Color, HasCompactSupport (φRe c) := fun c => compact_comp_clm (projRe c) hφc
  have hφImC : ∀ c : Color, HasCompactSupport (φIm c) := fun c => compact_comp_clm (projIm c) hφc
  have hdRe : ∀ c : Color, ∀ x : E4, projRe c (dx φ i x) = dx (φRe c) i x := fun c x =>
    (clm_dx (projRe c) hφ i x).symm
  have hdIm : ∀ c : Color, ∀ x : E4, projIm c (dx φ i x) = dx (φIm c) i x := fun c x =>
    (clm_dx (projIm c) hφ i x).symm
  have hTermLp : ∀ (ψ : E4 → ℝ) (w : C4),
      ContDiff ℝ ∞ ψ → HasCompactSupport ψ → MemLp (fun x => ψ x • w) 2 volume := by
    intro ψ w hψ hψc
    have hSmooth : ContDiff ℝ ∞ (fun x => ψ x • w) := hψ.smul contDiff_const
    have hCpt : HasCompactSupport (fun x => ψ x • w) :=
      hψc.mono (fun x hx h0 => hx (by simp [h0]))
    exact hSmooth.continuous.memLp_of_hasCompactSupport hCpt
  have hIntRe1 : ∀ c : Color, Integrable (fun x => inner ℂ (φRe c x • eBasis c) (df x a)) :=
    fun c => integrable_pair_c4 (hTermLp (φRe c) (eBasis c) (hφReS c) (hφReC c)) hdfa
  have hIntIm1 : ∀ c : Color,
      Integrable (fun x => inner ℂ (φIm c x • (Complex.I • eBasis c)) (df x a)) :=
    fun c => integrable_pair_c4 (hTermLp (φIm c) (Complex.I • eBasis c) (hφImS c) (hφImC c)) hdfa
  have hIntRe2 : ∀ c : Color, Integrable (fun x => inner ℂ (dx (φRe c) i x • eBasis c) (f x a)) :=
    fun c => integrable_pair_c4
      (hTermLp (dx (φRe c) i) (eBasis c) (dx_smooth (hφReS c) i)
        ((hφReC c).fderiv_apply ℝ (S4StereographicMetric.basis i))) hfa
  have hIntIm2 : ∀ c : Color,
      Integrable (fun x => inner ℂ (dx (φIm c) i x • (Complex.I • eBasis c)) (f x a)) :=
    fun c => integrable_pair_c4
      (hTermLp (dx (φIm c) i) (Complex.I • eBasis c) (dx_smooth (hφImS c) i)
        ((hφImC c).fderiv_apply ℝ (S4StereographicMetric.basis i))) hfa
  have hExpand1 :
      (fun x : E4 => inner ℂ (φ x) (df x a)) =
        fun x : E4 => ∑ c : Color,
          (inner ℂ (φRe c x • eBasis c) (df x a) +
            inner ℂ (φIm c x • (Complex.I • eBasis c)) (df x a)) := by
    funext x
    conv_lhs => rw [c4_real_basis_expand (φ x)]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun c _ => ?_
    exact inner_add_left _ _ _
  have hExpand2 :
      (fun x : E4 => inner ℂ (dx φ i x) (f x a)) =
        fun x : E4 => ∑ c : Color,
          (inner ℂ (dx (φRe c) i x • eBasis c) (f x a) +
            inner ℂ (dx (φIm c) i x • (Complex.I • eBasis c)) (f x a)) := by
    funext x
    conv_lhs => rw [c4_real_basis_expand (dx φ i x)]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hdRe c x, hdIm c x]
    exact inner_add_left _ _ _
  have hIntSum1 : ∀ c : Color,
      Integrable (fun x : E4 =>
        inner ℂ (φRe c x • eBasis c) (df x a) +
          inner ℂ (φIm c x • (Complex.I • eBasis c)) (df x a)) :=
    fun c => (hIntRe1 c).add (hIntIm1 c)
  have hIntSum2 : ∀ c : Color,
      Integrable (fun x : E4 =>
        inner ℂ (dx (φRe c) i x • eBasis c) (f x a) +
          inner ℂ (dx (φIm c) i x • (Complex.I • eBasis c)) (f x a)) :=
    fun c => (hIntRe2 c).add (hIntIm2 c)
  change (∫ x : E4, inner ℂ (φ x) (df x a)) = -(∫ x : E4, inner ℂ (dx φ i x) (f x a))
  rw [hExpand1, hExpand2,
    integral_finsetSum Finset.univ (fun c _ => hIntSum1 c),
    integral_finsetSum Finset.univ (fun c _ => hIntSum2 c),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [integral_add (hIntRe1 c) (hIntIm1 c), integral_add (hIntRe2 c) (hIntIm2 c),
    op_weak_row_const_vec_test hRow (hφReS c) (hφReC c),
    op_weak_row_const_vec_test hRow (hφImS c) (hφImC c)]
  abel

theorem the_same_smooth_atom_jets_give_the_actual_weak_derivatives :
∀ (u : ℕ → Lp C4 2 (volume : Measure E4))
    (Du : ℕ → Fin 4 → Lp C4 2 (volume : Measure E4))
    (D2u : ℕ → Fin 4 → Fin 4 → Lp C4 2 (volume : Measure E4))
    (v : Lp C4 2 (volume : Measure E4))
    (G : Fin 4 → Lp C4 2 (volume : Measure E4))
    (H : Fin 4 → Fin 4 → Lp C4 2 (volume : Measure E4)),
    Tendsto u atTop (nhds v) →
    (∀ i, Tendsto (fun n => Du n i) atTop (nhds (G i))) →
    (∀ i j, Tendsto (fun n => D2u n i j) atTop (nhds (H i j))) →
    (∀ n i, firstWeakJet (u n) (Du n i) i) →
    (∀ n i j, firstWeakJet (Du n i) (D2u n i j) j) →
    (∀ i, firstWeakJet v (G i) i) ∧ ∀ i j, firstWeakJet (G i) (H i j) j := by
  intro u Du D2u v G H hu hDu hD2u hJet1 hJet2
  exact ⟨fun i =>
      the_same_physical_weak_test_is_closed_in_strong_l2 i u (fun n => Du n i) v (G i)
        hu (hDu i) (fun n => hJet1 n i),
    fun i j =>
      the_same_physical_weak_test_is_closed_in_strong_l2 j
        (fun n => Du n i) (fun n => D2u n i j) (G i) (H i j)
        (hDu i) (hD2u i j) (fun n => hJet2 n i j)⟩

private theorem firstWeakJet_zero_lp (i : Fin 4) :
    firstWeakJet ((0 : L2C) : E4 → C4) ((0 : L2C) : E4 → C4) i := by
  have h0 : ((0 : L2C) : E4 → C4) =ᵐ[volume] (0 : E4 → C4) :=
    Lp.coeFn_zero C4 2 (volume : Measure E4)
  refine firstWeakJet_congr ?_ h0.symm h0.symm
  intro φ _ _
  simp

private theorem firstWeakJet_smul_lp (r : ℝ) {u du : L2C} {i : Fin 4}
    (h : firstWeakJet u du i) :
    firstWeakJet ((r • u : L2C) : E4 → C4) ((r • du : L2C) : E4 → C4) i := by
  refine firstWeakJet_congr ?_ (Lp.coeFn_smul r u).symm (Lp.coeFn_smul r du).symm
  intro φ hφ hφc
  have h1 : (fun x : E4 => inner ℂ (φ x) (r • du x)) = fun x : E4 => r • inner ℂ (φ x) (du x) := by
    funext x
    exact inner_smul_real_right (φ x) (du x) r
  have h2 :
      (fun x : E4 => inner ℂ (dx φ i x) (r • u x)) =
        fun x : E4 => r • inner ℂ (dx φ i x) (u x) := by
    funext x
    exact inner_smul_real_right (dx φ i x) (u x) r
  change (∫ x : E4, inner ℂ (φ x) (r • du x)) = -(∫ x : E4, inner ℂ (dx φ i x) (r • u x))
  rw [h1, h2, integral_smul, integral_smul, ← smul_neg]
  exact congrArg (r • ·) (h φ hφ hφc)

private theorem firstWeakJet_add_lp {u₁ du₁ u₂ du₂ : L2C} {i : Fin 4}
    (h₁ : firstWeakJet u₁ du₁ i) (h₂ : firstWeakJet u₂ du₂ i) :
    firstWeakJet ((u₁ + u₂ : L2C) : E4 → C4) ((du₁ + du₂ : L2C) : E4 → C4) i := by
  refine firstWeakJet_congr ?_ (Lp.coeFn_add u₁ u₂).symm (Lp.coeFn_add du₁ du₂).symm
  intro φ hφ hφc
  have hp : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hφc
  have hdp : MemLp (dx φ i) 2 volume :=
    (dx_smooth hφ i).continuous.memLp_of_hasCompactSupport
      (hφc.fderiv_apply ℝ (S4StereographicMetric.basis i))
  have h1 :
      (fun x : E4 => inner ℂ (φ x) (du₁ x + du₂ x)) =
        fun x : E4 => inner ℂ (φ x) (du₁ x) + inner ℂ (φ x) (du₂ x) := by
    funext x
    exact inner_add_right _ _ _
  have h2 :
      (fun x : E4 => inner ℂ (dx φ i x) (u₁ x + u₂ x)) =
        fun x : E4 => inner ℂ (dx φ i x) (u₁ x) + inner ℂ (dx φ i x) (u₂ x) := by
    funext x
    exact inner_add_right _ _ _
  change (∫ x : E4, inner ℂ (φ x) (du₁ x + du₂ x)) =
    -(∫ x : E4, inner ℂ (dx φ i x) (u₁ x + u₂ x))
  rw [h1, h2,
    integral_add (integrable_pair_c4 hp (Lp.memLp du₁)) (integrable_pair_c4 hp (Lp.memLp du₂)),
    integral_add (integrable_pair_c4 hdp (Lp.memLp u₁)) (integrable_pair_c4 hdp (Lp.memLp u₂)),
    h₁ φ hφ hφc, h₂ φ hφ hφc]
  abel

private theorem lp_partial_sum_ae_eval (c : ℕ → ℝ) (w : ℕ → L2C) (N : ℕ) :
    ∀ᵐ x ∂(volume : Measure E4),
      ((∑ n ∈ Finset.range N, c n • w n : L2C) : E4 → C4) x =
        ∑ n ∈ Finset.range N, c n • w n x := by
  induction N with
  | zero =>
    filter_upwards [Lp.coeFn_zero C4 2 (volume : Measure E4)] with x hx
    simpa only [Finset.range_zero, Finset.sum_empty, Pi.zero_apply] using hx
  | succ N ih =>
    filter_upwards [ih,
      Lp.coeFn_add (∑ n ∈ Finset.range N, c n • w n) (c N • w N),
      Lp.coeFn_smul (c N) (w N)] with x hxSum hxAdd hxSmul
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have h1 :
        ((∑ n ∈ Finset.range N, c n • w n) + c N • w N : L2C) x =
          (∑ n ∈ Finset.range N, c n • w n : L2C) x + (c N • w N : L2C) x := hxAdd
    have h2 : (c N • w N : L2C) x = c N • w N x := hxSmul
    rw [h1, hxSum, h2]

private theorem lp_weighted_series_converges_and_norm
    (c b : ℕ → ℝ) (w : ℕ → L2C)
    (hSum : Summable (fun n => |c n| * b n))
    (hw : ∀ n, ‖w n‖ ≤ b n) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, c n • w n) atTop (𝓝 (∑' n, c n • w n)) ∧
      ‖∑' n, c n • w n‖ ≤ ∑' n, |c n| * b n := by
  have hBound : ∀ n : ℕ, ‖c n • w n‖ ≤ |c n| * b n := by
    intro n
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hw n) (abs_nonneg _)
  have hSumW : Summable (fun n => c n • w n) := Summable.of_norm_bounded hSum hBound
  have hLim : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, c n • w n) atTop (𝓝 (∑' n, c n • w n)) :=
    hSumW.hasSum.tendsto_sum_nat
  refine ⟨hLim, ?_⟩
  refine le_of_tendsto_of_tendsto' hLim.norm hSum.hasSum.tendsto_sum_nat fun N => ?_
  calc
    ‖∑ n ∈ Finset.range N, c n • w n‖
        ≤ ∑ n ∈ Finset.range N, ‖c n • w n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.range N, |c n| * b n := Finset.sum_le_sum fun n _ => hBound n

private theorem firstWeakJet_partial_sum_lp (c : ℕ → ℝ) (u du : ℕ → L2C) (i : Fin 4)
    (hJet : ∀ n, firstWeakJet (u n) (du n) i) (N : ℕ) :
    firstWeakJet
      ((∑ n ∈ Finset.range N, c n • u n : L2C) : E4 → C4)
      ((∑ n ∈ Finset.range N, c n • du n : L2C) : E4 → C4) i := by
  induction N with
  | zero =>
    simpa only [Finset.range_zero, Finset.sum_empty] using firstWeakJet_zero_lp i
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    exact firstWeakJet_add_lp ih (firstWeakJet_smul_lp (c N) (hJet N))

theorem the_same_fixed_forcing_sum_has_its_actual_two_weak_derivatives :
let L := Lp C4 2 (volume : Measure E4)
  ∀ (c b : ℕ → ℝ) (v : ℕ → L) (G : ℕ → Fin 4 → L)
    (H : ℕ → Fin 4 → Fin 4 → L) (g : E4 → C4),
    (∀ n, 0 ≤ b n) → Summable (fun n => |c n| * b n) →
    (∀ n, ‖v n‖ ≤ b n ∧ (∀ i, ‖G n i‖ ≤ b n ∧ firstWeakJet (v n) (G n i) i) ∧
      ∀ i j, ‖H n i j‖ ≤ b n ∧ firstWeakJet (G n i) (H n i j) j) →
    (∀ᵐ x ∂(volume : Measure E4),
      HasSum (fun n => c n • v n x) (g x)) →
    let J := fun i => ∑' n, c n • G n i
    let Q := fun i j => ∑' n, c n • H n i j
    let F := ∑' n, c n • v n
    MemLp g 2 volume ∧ ((fun x => F x) =ᵐ[volume] g) ∧
      (∀ i, firstWeakJet g (J i) i ∧ ‖J i‖ ≤ ∑' n, |c n| * b n) ∧
      ∀ i j, firstWeakJet (J i) (Q i j) j ∧ ‖Q i j‖ ≤ ∑' n, |c n| * b n := by
  intro L c b v G H g _ hSum hAtoms hPoint J Q F
  have hFConv := lp_weighted_series_converges_and_norm c b v hSum (fun n => (hAtoms n).1)
  have hJConv := fun i : Fin 4 =>
    lp_weighted_series_converges_and_norm c b (fun n => G n i) hSum
      (fun n => ((hAtoms n).2.1 i).1)
  have hQConv := fun i j : Fin 4 =>
    lp_weighted_series_converges_and_norm c b (fun n => H n i j) hSum
      (fun n => ((hAtoms n).2.2 i j).1)
  have hFg : (fun x => F x) =ᵐ[volume] g := by
    obtain ⟨s, hsMono, hsAe⟩ :=
      (tendstoInMeasure_of_tendsto_Lp hFConv.1).exists_seq_tendsto_ae
    have hPartAll : ∀ᵐ x ∂(volume : Measure E4), ∀ N : ℕ,
        ((∑ n ∈ Finset.range N, c n • v n : L2C) : E4 → C4) x =
          ∑ n ∈ Finset.range N, c n • v n x :=
      ae_all_iff.2 (lp_partial_sum_ae_eval c v)
    filter_upwards [hsAe, hPartAll, hPoint] with x hxLim hxPart hxHasSum
    have hxSub : Tendsto (fun k => ∑ n ∈ Finset.range (s k), c n • v n x) atTop (𝓝 (g x)) :=
      hxHasSum.tendsto_sum_nat.comp hsMono.tendsto_atTop
    have hxSub' :
        Tendsto (fun k => ((∑ n ∈ Finset.range (s k), c n • v n : L2C) : E4 → C4) x)
          atTop (𝓝 (g x)) :=
      hxSub.congr fun k => (hxPart (s k)).symm
    exact tendsto_nhds_unique hxLim hxSub'
  have hgMem : MemLp g 2 volume := (memLp_congr_ae hFg).mp (Lp.memLp F)
  let u : ℕ → L2C := fun N => ∑ n ∈ Finset.range N, c n • v n
  let Du : ℕ → Fin 4 → L2C := fun N i => ∑ n ∈ Finset.range N, c n • G n i
  let D2u : ℕ → Fin 4 → Fin 4 → L2C := fun N i j => ∑ n ∈ Finset.range N, c n • H n i j
  have hJets :=
    the_same_smooth_atom_jets_give_the_actual_weak_derivatives u Du D2u F J Q
      hFConv.1 (fun i => (hJConv i).1) (fun i j => (hQConv i j).1)
      (fun N i => firstWeakJet_partial_sum_lp c v (fun n => G n i) i
        (fun n => ((hAtoms n).2.1 i).2) N)
      (fun N i j => firstWeakJet_partial_sum_lp c (fun n => G n i) (fun n => H n i j) j
        (fun n => ((hAtoms n).2.2 i j).2) N)
  refine ⟨hgMem, hFg,
    fun i => ⟨firstWeakJet_congr (hJets.1 i) hFg EventuallyEq.rfl, (hJConv i).2⟩,
    fun i j => ⟨hJets.2 i j, (hQConv i j).2⟩⟩

private theorem lp_weighted_tsum_ae_zero_outside
    (K : Set E4) (c b : ℕ → ℝ) (w : ℕ → L2C)
    (hSum : Summable (fun n => |c n| * b n))
    (hw : ∀ n, ‖w n‖ ≤ b n)
    (hZero : ∀ n, ∀ᵐ x ∂(volume : Measure E4), x ∉ K → w n x = 0) :
    ∀ᵐ x ∂(volume : Measure E4), x ∉ K → (∑' n, c n • w n : L2C) x = 0 := by
  have hConv := lp_weighted_series_converges_and_norm c b w hSum hw
  obtain ⟨s, _, hsAe⟩ := (tendstoInMeasure_of_tendsto_Lp hConv.1).exists_seq_tendsto_ae
  have hPartAll : ∀ᵐ x ∂(volume : Measure E4), ∀ N : ℕ,
      ((∑ n ∈ Finset.range N, c n • w n : L2C) : E4 → C4) x =
        ∑ n ∈ Finset.range N, c n • w n x :=
    ae_all_iff.2 (lp_partial_sum_ae_eval c w)
  have hZeroAll : ∀ᵐ x ∂(volume : Measure E4), ∀ n : ℕ, x ∉ K → w n x = 0 :=
    ae_all_iff.2 hZero
  filter_upwards [hsAe, hPartAll, hZeroAll] with x hxLim hxPart hxZero hxNotK
  have hEq0 : ∀ k : ℕ, ((∑ n ∈ Finset.range (s k), c n • w n : L2C) : E4 → C4) x = 0 := by
    intro k
    rw [hxPart (s k)]
    refine Finset.sum_eq_zero fun n _ => ?_
    rw [hxZero n hxNotK, smul_zero]
  exact tendsto_nhds_unique hxLim (tendsto_const_nhds.congr fun k => (hEq0 k).symm)

private theorem literal_jet_on_compact {K : Set E4} (hK : IsCompact K)
    (u : L2C) (hu : ∀ᵐ x ∂(volume : Measure E4), x ∉ K → u x = 0) :
    Function.support (K.indicator (u : E4 → C4)) ⊆ K ∧
      MemLp (K.indicator (u : E4 → C4)) 2 volume ∧
      (u : E4 → C4) =ᵐ[volume] K.indicator (u : E4 → C4) := by
  classical
  refine ⟨?_, (Lp.memLp u).indicator hK.measurableSet, ?_⟩
  · intro x hx
    by_contra hxNot
    exact hx (indicator_of_notMem hxNot _)
  · filter_upwards [hu] with x hx
    by_cases hxK : x ∈ K
    · rw [indicator_of_mem hxK]
    · rw [indicator_of_notMem hxK, hx hxK]

theorem the_actual_two_forcing_derivatives_supply_the_same_higher_coulomb_graph :
let L := Lp C4 2 (volume : Measure E4)
  ∀ (c b : ℕ → ℝ) (v : ℕ → L) (G : ℕ → Fin 4 → L)
    (H : ℕ → Fin 4 → Fin 4 → L)
    (A : Fin 4 → E4 → Op) (B : E4 → Op) (K : Set E4) (field g : E4 → C4) (C ε₀ : ℝ),
    (∀ n, 0 ≤ b n) → Summable (fun n => |c n| * b n) →
    (∀ n, ‖v n‖ ≤ b n ∧ (∀ i, ‖G n i‖ ≤ b n ∧ firstWeakJet (v n) (G n i) i) ∧
      ∀ i j, ‖H n i j‖ ≤ b n ∧ firstWeakJet (G n i) (H n i j) j) →
    (∀ᵐ x ∂(volume : Measure E4), HasSum (fun n => c n • v n x) (g x)) →
    (∀ n i, ∀ᵐ x ∂(volume : Measure E4), x ∉ K → G n i x = 0) →
    (∀ n i j, ∀ᵐ x ∂(volume : Measure E4), x ∉ K → H n i j x = 0) →
    (∀ i, ContDiff ℝ ∞ (A i) ∧ HasCompactSupport (A i)) →
    ContDiff ℝ ∞ B → HasCompactSupport B → IsCompact K →
    Function.support field ⊆ K → Function.support g ⊆ K →
    MemLp field 2 volume → weakFirstOrder A B field g →
    0 ≤ C → 0 < ε₀ →
    (∀ (f : E4 → C4), ContDiff ℝ ∞ f →
      tsupport f ⊆ K + Metric.closedBall (0 : E4) ε₀ →
      ∀ (i : Fin 4)
        (hD : MemLp (fun x => fderiv ℝ f x (S4StereographicMetric.basis i)) 2 volume)
        (hg : MemLp (actualFirstOrder A B f) 2 volume),
        ‖hD.toLp _‖ ≤ C * ‖hg.toLp _‖) →
    ∃ (J : Fin 4 → L) (D : Fin 4 → Fin 4 → L) (Q : Fin 4 → Fin 4 → Fin 4 → L),
      (∀ i, firstWeakJet field (J i) i) ∧
      (∀ i j, firstWeakJet (J i) (D i j) j) ∧
      (∀ i j k, firstWeakJet (D i j) (Q i j k) k) ∧
      (∀ i, ∀ᵐ x ∂volume, x ∉ K → J i x = 0) ∧
      (∀ i j, ∀ᵐ x ∂volume, x ∉ K → D i j x = 0) ∧
      (∀ i j k, ∀ᵐ x ∂volume, x ∉ K → Q i j k x = 0) := by
  classical
  intro L c b v G H A B K field g C ε₀
    hb hSum hAtoms hPoint hGsupp hHsupp
    hA hB hBc hK hfieldK hgK hfieldMem hweak hC hε₀ hEst
  obtain ⟨hgMem, _, hJsum, hQsum⟩ :=
    the_same_fixed_forcing_sum_has_its_actual_two_weak_derivatives
      c b v G H g hb hSum hAtoms hPoint
  let Jg : Fin 4 → L2C := fun j => ∑' n, c n • G n j
  let Qg : Fin 4 → Fin 4 → L2C := fun j k => ∑' n, c n • H n j k
  have hJgZero : ∀ j : Fin 4, ∀ᵐ x ∂(volume : Measure E4), x ∉ K → Jg j x = 0 := fun j =>
    lp_weighted_tsum_ae_zero_outside K c b (fun n => G n j) hSum
      (fun n => ((hAtoms n).2.1 j).1) (fun n => hGsupp n j)
  have hQgZero : ∀ j k : Fin 4, ∀ᵐ x ∂(volume : Measure E4), x ∉ K → Qg j k x = 0 := fun j k =>
    lp_weighted_tsum_ae_zero_outside K c b (fun n => H n j k) hSum
      (fun n => ((hAtoms n).2.2 j k).1) (fun n => hHsupp n j k)
  let Glit : Fin 4 → E4 → C4 := fun j => K.indicator (Jg j : E4 → C4)
  let Hlit : Fin 4 → Fin 4 → E4 → C4 := fun j k => K.indicator (Qg j k : E4 → C4)
  have hGlit : ∀ j : Fin 4,
      Function.support (Glit j) ⊆ K ∧ MemLp (Glit j) 2 volume ∧
        firstWeakJet g (Glit j) j := by
    intro j
    obtain ⟨hSupp, hMem, hAe⟩ := literal_jet_on_compact hK (Jg j) (hJgZero j)
    exact ⟨hSupp, hMem, firstWeakJet_congr (hJsum j).1 EventuallyEq.rfl hAe⟩
  have hHlit : ∀ j k : Fin 4,
      Function.support (Hlit j k) ⊆ K ∧ MemLp (Hlit j k) 2 volume ∧
        firstWeakJet (Glit j) (Hlit j k) k := by
    intro j k
    obtain ⟨_, _, hAeG⟩ := literal_jet_on_compact hK (Jg j) (hJgZero j)
    obtain ⟨hSupp, hMem, hAeH⟩ := literal_jet_on_compact hK (Qg j k) (hQgZero j k)
    exact ⟨hSupp, hMem, firstWeakJet_congr (hQsum j k).1 hAeG hAeH⟩
  exact OriginalCoulombSameFieldHasItsActualHigherWeakJets.the_same_original_compact_coulomb_field_has_its_actual_h2_h3_jets
    A B K field g Glit Hlit C ε₀
    hA hB hBc hK hfieldK hgK hfieldMem hgMem hweak hGlit hHlit hC hε₀ hEst

end KnotHolonomy.ProofExecution20261113.OriginalCoulombForcingHasItsActualTwoWeakDerivatives
