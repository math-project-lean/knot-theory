import KnotHolonomy.ProofExecution20261113.OriginalNormalZeroHalfSpaceJetsHaveTheirActualReflection
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

noncomputable section
open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal ContDiff Pointwise

set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalReflectedJetsHaveTheirActualSymmetricMollification

universe u

open OriginalNormalZeroHalfSpaceJetsHaveTheirActualReflection (E3 E half plane reflect atBoundary flatBasis reflectionSign)

def radius (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

def ExpectedSameReflectedGraphApproximation : Prop :=
  let μ : Measure E := volume
  ∃ η : ℕ → E → ℝ,
    (∀ n, ContDiff ℝ ∞ (η n) ∧ HasCompactSupport (η n) ∧
      tsupport (η n) ⊆ Metric.closedBall (0 : E) (radius n) ∧
      (∀ y : E, 0 ≤ η n y ∧ η n (reflect y) = η n y) ∧
      (∫ y : E, η n y ∂μ) = 1) ∧
    ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      (p : ℝ≥0∞) [Fact (1 ≤ p)], (p = 2 ∨ p = 3) →
      let Y := Lp V p μ
      let d := fun (ψ : E → ℝ) (j : Fin 4) (x : E) => fderiv ℝ ψ x (flatBasis j)
      let smoothRead := fun (g : E → V) (n : ℕ) (x : E) => ∫ y : E, η n y • g (x - y) ∂μ
      ∀ (K : Set E), IsCompact K →
        ∀ (F : Fin 4 → E → V) (J : Fin 4 → Fin 4 → E → V),
          ∀ (hF : ∀ i, MemLp (F i) p μ) (hJ : ∀ j i, MemLp (J j i) p μ),
          (∀ i, Function.support (fun x : E => F i x) ⊆ K ∧
            ∀ x : E, F i (reflect x) = reflectionSign i • F i x) →
          (∀ j i, Function.support (fun x : E => J j i x) ⊆ K) →
          (∀ (ψ : E → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∀ j i : Fin 4,
            Integrable (fun x : E => ψ x • J j i x) μ ∧
            Integrable (fun x : E => d ψ j x • F i x) μ ∧
            (∫ x : E, ψ x • J j i x ∂μ) = -(∫ x : E, d ψ j x • F i x ∂μ)) →
          let Fₙ := fun n i => smoothRead (F i) n
          let Jₙ := fun n j i => smoothRead (J j i) n
          (∀ n i, ContDiff ℝ ∞ (Fₙ n i) ∧ HasCompactSupport (Fₙ n i) ∧
            tsupport (Fₙ n i) ⊆ K + Metric.closedBall (0 : E) (radius n) ∧
            (∀ x : E, Fₙ n i (reflect x) = reflectionSign i • Fₙ n i x)) ∧
          (∀ n j i, ContDiff ℝ ∞ (Jₙ n j i) ∧ HasCompactSupport (Jₙ n j i) ∧
            tsupport (Jₙ n j i) ⊆ K + Metric.closedBall (0 : E) (radius n) ∧
            ∀ x : E, fderiv ℝ (Fₙ n i) x (flatBasis j) = Jₙ n j i x) ∧
          (∀ n (z : E3), Fₙ n 0 (atBoundary z) = 0) ∧
          ∃ (f : ℕ → Fin 4 → Y) (g : ℕ → Fin 4 → Fin 4 → Y),
            (∀ n i, (fun x : E => f n i x) =ᵐ[μ] Fₙ n i) ∧
            (∀ n j i, (fun x : E => g n j i x) =ᵐ[μ] Jₙ n j i) ∧
            Tendsto f atTop (nhds (fun i => (hF i).toLp (F i))) ∧
            Tendsto g atTop (nhds (fun j i => (hJ j i).toLp (J j i)))

open scoped Convolution

set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private abbrev μ : Measure E := volume

local instance : μ.IsAddLeftInvariant where
  map_add_left_eq_self x :=
    ((measurePreserving_add_left (volume : Measure ℝ) x.1).prod
      (measurePreserving_add_left (volume : Measure E3) x.2)).map_eq

local instance : μ.IsNegInvariant where
  neg_eq_self :=
    ((Measure.measurePreserving_neg (volume : Measure ℝ)).prod
      (Measure.measurePreserving_neg (volume : Measure E3))).map_eq

private theorem reflect_involution : Function.Involutive reflect :=
  OriginalNormalZeroHalfSpaceJetsHaveTheirActualReflection.the_original_flat_collar_reflection_preserves_its_volume_and_directions.1

private theorem reflect_smooth : ContDiff ℝ ∞ reflect :=
  OriginalNormalZeroHalfSpaceJetsHaveTheirActualReflection.the_original_flat_collar_reflection_preserves_its_volume_and_directions.2.1

private theorem reflect_preserving : MeasurePreserving reflect μ μ :=
  OriginalNormalZeroHalfSpaceJetsHaveTheirActualReflection.the_original_flat_collar_reflection_preserves_its_volume_and_directions.2.2.1

private theorem reflect_fixes_boundary (z : E3) : reflect (atBoundary z) = atBoundary z :=
  OriginalNormalZeroHalfSpaceJetsHaveTheirActualReflection.the_original_flat_collar_reflection_preserves_its_volume_and_directions.2.2.2.2.2.1 z

private theorem reflect_sub (x y : E) : reflect (x - y) = reflect x - reflect y := by
  apply Prod.ext
  · change -(x.1 - y.1) = -x.1 - -y.1
    ring
  · rfl

private theorem reflect_norm (x : E) : ‖reflect x‖ = ‖x‖ := by
  simp [reflect, Prod.norm_def]

private def reflectHomeomorph : E ≃ₜ E where
  toFun := reflect
  invFun := reflect
  left_inv := reflect_involution
  right_inv := reflect_involution
  continuous_toFun := reflect_smooth.continuous
  continuous_invFun := reflect_smooth.continuous

private theorem radius_pos (n : ℕ) : 0 < radius n := by
  unfold radius
  positivity

private theorem radius_tendsto_zero : Tendsto radius atTop (𝓝 0) := by
  unfold radius
  exact tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)

private def rawBump (n : ℕ) : ContDiffBump (0 : E) :=
  { rIn := radius n / 2
    rOut := radius n
    rIn_pos := half_pos (radius_pos n)
    rIn_lt_rOut := half_lt_self (radius_pos n) }

private def kernel (n : ℕ) (y : E) : ℝ :=
  (1 / 2 : ℝ) * ((rawBump n).normed μ y + (rawBump n).normed μ (reflect y))

private theorem kernel_smooth (n : ℕ) : ContDiff ℝ ∞ (kernel n) := by
  let k : E → ℝ := (rawBump n).normed μ
  have hk : ContDiff ℝ ∞ k := (rawBump n).contDiff_normed
  exact contDiff_const.mul (hk.add (hk.comp reflect_smooth))

private theorem kernel_outside (n : ℕ) (y : E) (hy : y ∉ Metric.closedBall (0 : E) (radius n)) :
    kernel n y = 0 := by
  have hk (z : E) (hz : z ∉ Metric.closedBall (0 : E) (radius n)) :
      (rawBump n).normed μ z = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    rw [(rawBump n).tsupport_normed_eq (μ := μ)]
    exact hz
  have hry : reflect y ∉ Metric.closedBall (0 : E) (radius n) := by
    simpa only [Metric.mem_closedBall, dist_zero_right, reflect_norm] using hy
  simp [kernel, hk y hy, hk (reflect y) hry]

private theorem kernel_support (n : ℕ) :
    tsupport (kernel n) ⊆ Metric.closedBall (0 : E) (radius n) :=
  closure_minimal (fun y hy => by by_contra h; exact hy (kernel_outside n y h)) Metric.isClosed_closedBall

private theorem kernel_compact (n : ℕ) : HasCompactSupport (kernel n) :=
  (isCompact_closedBall (0 : E) (radius n)).of_isClosed_subset (isClosed_tsupport _) (kernel_support n)

private theorem kernel_nonneg (n : ℕ) (y : E) : 0 ≤ kernel n y :=
  mul_nonneg (by norm_num) (add_nonneg ((rawBump n).nonneg_normed y)
    ((rawBump n).nonneg_normed (reflect y)))

private theorem kernel_symmetric (n : ℕ) (y : E) : kernel n (reflect y) = kernel n y := by
  simp only [kernel, reflect_involution y, add_comm]

private theorem kernel_mass (n : ℕ) : (∫ y : E, kernel n y ∂μ) = 1 := by
  let k : E → ℝ := (rawBump n).normed μ
  have hkc : ContDiff ℝ ∞ k := (rawBump n).contDiff_normed
  have hi : Integrable k μ :=
    hkc.continuous.integrable_of_hasCompactSupport
      (rawBump n).hasCompactSupport_normed
  have hir : Integrable (fun y : E => k (reflect y)) μ :=
    reflect_preserving.integrable_comp_of_integrable hi
  have hm : (∫ y : E, k y ∂μ) = 1 := (rawBump n).integral_normed
  have hr : (∫ y : E, k (reflect y) ∂μ) = 1 :=
    (reflect_preserving.integral_comp reflectHomeomorph.measurableEmbedding k).trans hm
  change (∫ y : E, (1 / 2 : ℝ) * (k y + k (reflect y)) ∂μ) = 1
  rw [integral_const_mul, integral_add hi hir, hm, hr]
  norm_num

section Banach

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

private abbrev scalarAction : ℝ →L[ℝ] V →L[ℝ] V :=
  ContinuousLinearMap.lsmul ℝ ℝ

private def average (n : ℕ) (g : E → V) (x : E) : V :=
  ∫ y : E, kernel n y • g (x - y) ∂μ

omit [CompleteSpace V] in
private theorem average_smooth (n : ℕ) {g : E → V} (hg : LocallyIntegrable g μ) :
    ContDiff ℝ ∞ (average n g) :=
  (kernel_compact n).contDiff_convolution_left scalarAction (kernel_smooth n) hg

omit [CompleteSpace V] in
private theorem average_support (n : ℕ) {g : E → V} {K : Set E} (hK : IsCompact K)
    (hgK : Function.support g ⊆ K) :
    HasCompactSupport (average n g) ∧
      tsupport (average n g) ⊆ K + Metric.closedBall (0 : E) (radius n) := by
  have hc := hK.add (isCompact_closedBall (0 : E) (radius n))
  have hs : tsupport (average n g) ⊆ K + Metric.closedBall (0 : E) (radius n) := by
    apply closure_minimal _ hc.isClosed
    exact (support_convolution_subset_swap scalarAction).trans
      (add_subset_add hgK ((subset_tsupport _).trans (kernel_support n)))
  exact ⟨hc.of_isClosed_subset (isClosed_tsupport _) hs, hs⟩

omit [CompleteSpace V] in
private theorem average_parity (n : ℕ) {g : E → V} {s : ℝ}
    (hg : ∀ x : E, g (reflect x) = s • g x) (x : E) :
    average n g (reflect x) = s • average n g x := by
  unfold average
  calc
    (∫ y : E, kernel n y • g (reflect x - y) ∂μ) =
        ∫ y : E, kernel n (reflect y) • g (reflect x - reflect y) ∂μ :=
      (reflect_preserving.integral_comp reflectHomeomorph.measurableEmbedding _).symm
    _ = ∫ y : E, s • (kernel n y • g (x - y)) ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun y => by
        change kernel n (reflect y) • g (reflect x - reflect y) = _
        rw [kernel_symmetric, ← reflect_sub, hg, smul_comm]
    _ = s • (∫ y : E, kernel n y • g (x - y) ∂μ) := integral_smul _ _

omit [CompleteSpace V] in
private theorem average_derivative (n : ℕ) {f g : E → V} (hf : LocallyIntegrable f μ)
    (b : E)
    (hweak : ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∫ y : E, ψ y • g y ∂μ) = -(∫ y : E, fderiv ℝ ψ y b • f y ∂μ)) (x : E) :
    fderiv ℝ (average n f) x b = average n g x := by
  let k : E → ℝ := kernel n
  have hk : ContDiff ℝ ∞ k := kernel_smooth n
  have hc : HasCompactSupport k := kernel_compact n
  have h1 : ContDiff ℝ 1 k := hk.of_le (by simp)
  have hd : Continuous (fderiv ℝ k) := h1.continuous_fderiv one_ne_zero
  have hder : fderiv ℝ (average n f) x b =
      ∫ y : E, fderiv ℝ k (x - y) b • f y ∂μ := by
    change fderiv ℝ (k ⋆[scalarAction, μ] f) x b = _
    have hConv := (hc.hasFDerivAt_convolution_right scalarAction.flip hf h1 x).fderiv
    rw [← convolution_flip scalarAction, hConv,
      convolution_precompR_apply scalarAction.flip hf (hc.fderiv ℝ) hd x b]
    rfl
  let ψ (y : E) : ℝ := k (x - y)
  have hψ : ContDiff ℝ ∞ ψ := hk.comp (contDiff_const.sub contDiff_id)
  have hcψ : HasCompactSupport ψ := hc.comp_homeomorph (Homeomorph.subLeft x)
  have hdψ (y : E) : fderiv ℝ ψ y b = -fderiv ℝ k (x - y) b := by
    have hsub : HasFDerivAt (fun z : E => x - z) (-(ContinuousLinearMap.id ℝ E)) y :=
      (hasFDerivAt_id (𝕜 := ℝ) y).const_sub x
    have hk' := (hk.differentiable (by simp) (x - y)).hasFDerivAt
    change fderiv ℝ (k ∘ fun z : E => x - z) y b = _
    rw [(hk'.comp y hsub).fderiv]
    simp
  have hswap : average n g x = ∫ y : E, ψ y • g y ∂μ :=
    convolution_eq_swap (μ := μ) scalarAction
  rw [hder, hswap, hweak ψ hψ hcψ, ← integral_neg]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by simp [hdψ]

omit [NormedSpace ℝ V] [CompleteSpace V] in
private theorem integrable_of_supported_memLp {p : ℝ≥0∞} [Fact (1 ≤ p)] {g : E → V}
    (hg : MemLp g p μ) {K : Set E} (hK : IsCompact K) (hs : Function.support g ⊆ K) :
    Integrable g μ :=
  (integrableOn_iff_integrable_of_support_subset hs).mp
    ((hg.locallyIntegrable Fact.out).integrableOn_isCompact hK)

private def translation (y : E) : C(E, E) :=
  ⟨fun x => x - y, continuous_id.sub continuous_const⟩

private theorem translation_preserving (y : E) : MeasurePreserving (translation y) μ μ := by
  simpa only [translation, ContinuousMap.coe_mk, sub_eq_add_neg] using
    measurePreserving_add_right μ (-y)

private theorem translation_continuous : Continuous translation := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_snd.sub continuous_fst

section Lp

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

private def translateLp (y : E) (v : Lp V p μ) : Lp V p μ :=
  Lp.compMeasurePreserving (translation y) (translation_preserving y) v

omit [NormedSpace ℝ V] [CompleteSpace V] in
private theorem continuous_translateLp (hp : p ≠ ⊤) (v : Lp V p μ) :
    Continuous (fun y : E => translateLp y v) :=
  continuous_const.compMeasurePreservingLp translation_continuous translation_preserving hp

omit [NormedSpace ℝ V] [CompleteSpace V] [Fact (1 ≤ p)] in
private theorem translateLp_zero (v : Lp V p μ) : translateLp 0 v = v := by
  apply Lp.ext
  exact (Lp.coeFn_compMeasurePreserving v (translation_preserving (0 : E))).trans
    (Eventually.of_forall fun x => by simp [translation])

omit [NormedSpace ℝ V] [CompleteSpace V] [Fact (1 ≤ p)] in
private theorem translateLp_ae {g : E → V} (hg : MemLp g p μ) (y : E) :
    (fun x : E => translateLp y (hg.toLp g) x) =ᵐ[μ] (fun x => g (x - y)) := by
  refine (Lp.coeFn_compMeasurePreserving (hg.toLp g) (translation_preserving y)).trans ?_
  exact (translation_preserving y).quasiMeasurePreserving.ae_eq_comp hg.coeFn_toLp

private def averageLp (n : ℕ) (v : Lp V p μ) : Lp V p μ :=
  ∫ y : E, kernel n y • translateLp y v ∂μ

omit [CompleteSpace V] in
private theorem averageLp_integrable (hp : p ≠ ⊤) (n : ℕ) (v : Lp V p μ) :
    Integrable (fun y : E => kernel n y • translateLp y v) μ :=
  ((kernel_smooth n).continuous.smul (continuous_translateLp hp v)).integrable_of_hasCompactSupport
    ((kernel_compact n).smul_right (f' := fun y : E => translateLp y v))

private theorem averageLp_tendsto (hp : p ≠ ⊤) (v : Lp V p μ) :
    Tendsto (fun n : ℕ => averageLp n v) atTop (𝓝 v) := by
  refine Metric.tendsto_atTop.2 ?_
  intro ε hε
  have hnbr : ∀ᶠ y : E in 𝓝 (0 : E), ‖translateLp y v - v‖ < ε / 2 := by
    have ht := (continuous_translateLp hp v).continuousAt (x := (0 : E))
    have hn : ∀ᶠ y : E in 𝓝 (0 : E), translateLp y v ∈ Metric.ball (translateLp 0 v) (ε / 2) :=
      ht.eventually (Metric.ball_mem_nhds (translateLp 0 v) (half_pos hε))
    exact hn.mono fun y hy => by simpa [Metric.mem_ball, dist_eq_norm, translateLp_zero] using hy
  obtain ⟨δ, hδ, hsmall⟩ := Metric.eventually_nhds_iff_ball.mp hnbr
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp radius_tendsto_zero δ hδ
  refine ⟨N, fun n hn => ?_⟩
  have hk : Integrable (kernel n) μ :=
    (kernel_smooth n).continuous.integrable_of_hasCompactSupport (kernel_compact n)
  have hIntegral :
      (∫ y : E, kernel n y • (translateLp y v - v) ∂μ) = averageLp n v - v := by
    simp_rw [smul_sub]
    rw [integral_sub (averageLp_integrable hp n v) (hk.smul_const v)]
    rw [integral_smul_const, kernel_mass, one_smul]
    rfl
  rw [dist_eq_norm, ← hIntegral]
  calc
    ‖∫ y : E, kernel n y • (translateLp y v - v) ∂μ‖ ≤
        ∫ y : E, (ε / 2) * kernel n y ∂μ := by
      apply norm_integral_le_of_norm_le (hk.const_mul (ε / 2))
      exact Eventually.of_forall fun y => by
        change ‖kernel n y • (translateLp y v - v)‖ ≤ (ε / 2) * kernel n y
        by_cases hy : y ∈ Metric.closedBall (0 : E) (radius n)
        · have hy' : y ∈ Metric.ball (0 : E) δ := by
            have hnδ : radius n < δ := (le_abs_self _).trans_lt (by simpa using hN n hn)
            exact (Metric.mem_closedBall.mp hy).trans_lt hnδ
          rw [norm_smul, Real.norm_of_nonneg (kernel_nonneg n y), mul_comm (ε / 2)]
          exact mul_le_mul_of_nonneg_left (hsmall y hy').le (kernel_nonneg n y)
        · simp [kernel_outside n y hy]
    _ = ε / 2 := by rw [integral_const_mul, kernel_mass, mul_one]
    _ < ε := half_lt_self hε

/-- Integration over a finite-volume set is a continuous linear observation of an Lp class. -/
private def setIntegralCLM (s : Set E) (hs : μ s < ⊤) : Lp V p μ →L[ℝ] V := by
  let ν := μ.restrict s
  let c : ℝ≥0∞ := ν Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal)
  have h1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  let L : Lp V p μ →ₗ[ℝ] V :=
    { toFun := fun v => ∫ x in s, v x ∂μ
      map_add' := fun v w => by
        change (∫ x in s, (v + w) x ∂μ) = (∫ x in s, v x ∂μ) + ∫ x in s, w x ∂μ
        rw [integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_add v w))]
        exact integral_add (integrableOn_Lp_of_measure_ne_top v h1 hs.ne)
          (integrableOn_Lp_of_measure_ne_top w h1 hs.ne)
      map_smul' := fun r v => by
        change (∫ x in s, (r • v) x ∂μ) = r • ∫ x in s, v x ∂μ
        rw [integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_smul r v))]
        exact integral_smul r _ }
  have hc : c ≠ ⊤ := by
    apply (ENNReal.rpow_lt_top_of_nonneg ?_ ?_).ne
    · simp only [ENNReal.toReal_one, div_one, sub_nonneg]
      by_cases hp : p = ⊤
      · simp [hp]
      · simpa using (one_div_le_one_div_of_le (a := 1) (b := p.toReal) zero_lt_one
          (by simpa using ENNReal.toReal_mono hp h1))
    · simpa [ν] using hs.ne
  refine L.mkContinuous c.toReal ?_
  intro v
  have hv : AEStronglyMeasurable (fun x : E => v x) ν := (Lp.aestronglyMeasurable v).restrict
  have hse : eLpNorm (fun x : E => v x) 1 ν ≤ eLpNorm v p μ * c :=
    (eLpNorm_le_eLpNorm_mul_rpow_measure_univ h1 hv).trans
      (mul_le_mul_of_nonneg_right (eLpNorm_mono_measure _ Measure.restrict_le_self) (by positivity))
  change ‖∫ x in s, v x ∂μ‖ ≤ c.toReal * ‖v‖
  calc
    ‖∫ x in s, v x ∂μ‖ ≤ ∫ x in s, ‖v x‖ ∂μ := norm_integral_le_integral_norm _
    _ = (eLpNorm (fun x : E => v x) 1 ν).toReal := by
      rw [eLpNorm_one_eq_lintegral_enorm hv, integral_norm_eq_lintegral_enorm hv]
    _ ≤ c.toReal * ‖v‖ := by
      rw [Lp.norm_def, mul_comm, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top v) hc) hse

private theorem averageLp_ae (hp : p ≠ ⊤) (n : ℕ) {g : E → V} (hg : MemLp g p μ)
    {K : Set E} (hK : IsCompact K) (hs : Function.support g ⊆ K) :
    (fun x : E => averageLp n (hg.toLp g) x) =ᵐ[μ] average n g := by
  have h1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  let v := hg.toLp g
  have hmem : MemLp (average n g) p μ :=
    (average_smooth n (hg.locallyIntegrable h1)).continuous.memLp_of_hasCompactSupport
      (average_support n hK hs).1
  have hzero : p ≠ 0 := (zero_lt_one.trans_le h1).ne'
  have hin (f : Lp V p μ) (s : Set E) (_ : MeasurableSet s) (hμs : μ s < ⊤) :
      IntegrableOn f s μ := integrableOn_Lp_of_measure_ne_top f h1 hμs.ne
  refine (Lp.ae_eq_of_forall_setIntegral_eq (averageLp n v) (hmem.toLp _) hzero hp
    (hin _) (hin _) ?_).trans hmem.coeFn_toLp
  intro s _ hμs
  let I : Lp V p μ →L[ℝ] V := setIntegralCLM s hμs
  have hk : Integrable (kernel n) μ :=
    (kernel_smooth n).continuous.integrable_of_hasCompactSupport (kernel_compact n)
  have hpairs : Integrable (Function.uncurry (fun x y : E => kernel n y • g (x - y)))
      ((μ.restrict s).prod μ) :=
    (hk.convolution_integrand scalarAction (integrable_of_supported_memLp hg hK hs)).mono_measure
      (Measure.prod_mono Measure.restrict_le_self le_rfl)
  calc
    (∫ x in s, averageLp n v x ∂μ) = I (averageLp n v) := rfl
    _ = ∫ y : E, I (kernel n y • translateLp y v) ∂μ :=
      (I.integral_comp_comm (averageLp_integrable hp n v)).symm
    _ = ∫ y : E, ∫ x in s, kernel n y • g (x - y) ∂μ ∂μ := by
      apply integral_congr_ae
      refine Eventually.of_forall fun y => ?_
      change (∫ x in s, (kernel n y • translateLp y v) x ∂μ) = _
      apply integral_congr_ae
      exact ae_restrict_of_ae ((Lp.coeFn_smul (kernel n y) (translateLp y v)).trans
        ((translateLp_ae hg y).fun_comp (fun w : V => kernel n y • w)))
    _ = ∫ x in s, average n g x ∂μ := (integral_integral_swap hpairs).symm
    _ = ∫ x in s, hmem.toLp (average n g) x ∂μ :=
      integral_congr_ae (ae_restrict_of_ae hmem.coeFn_toLp.symm)

end Lp

end Banach

theorem the_same_reflected_weak_jets_have_their_actual_symmetric_mollification :
    ExpectedSameReflectedGraphApproximation.{u} := by
  refine ⟨kernel, fun n => ⟨kernel_smooth n, kernel_compact n, kernel_support n,
    fun y => ⟨kernel_nonneg n y, kernel_symmetric n y⟩, kernel_mass n⟩, ?_⟩
  dsimp only
  intro V _ _ _ p _ hp K hK F J hF hJ hFs hJs hweak
  have h1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hp' : p ≠ ⊤ := by rcases hp with rfl | rfl <;> norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n i
    exact ⟨average_smooth n ((hF i).locallyIntegrable h1),
      (average_support n hK (hFs i).1).1, (average_support n hK (hFs i).1).2,
      average_parity n (hFs i).2⟩
  · intro n j i
    exact ⟨average_smooth n ((hJ j i).locallyIntegrable h1),
      (average_support n hK (hJs j i)).1, (average_support n hK (hJs j i)).2,
      average_derivative n ((hF i).locallyIntegrable h1) (flatBasis j)
        (fun ψ hψ hc => (hweak ψ hψ hc j i).2.2)⟩
  · intro n z
    change average n (F 0) (atBoundary z) = 0
    let v := average n (F 0) (atBoundary z)
    have hv : v = -v := by
      have hr := average_parity n (hFs 0).2 (atBoundary z)
      rw [reflect_fixes_boundary] at hr
      simpa [v, reflectionSign] using hr
    have hv₂ : (2 : ℝ) • v = 0 := by
      rw [two_smul]
      calc
        v + v = v + -v := congrArg (fun w => v + w) hv
        _ = 0 := add_neg_cancel v
    exact (smul_eq_zero.mp hv₂).resolve_left (by norm_num)
  · refine ⟨fun n i => averageLp n ((hF i).toLp (F i)),
      fun n j i => averageLp n ((hJ j i).toLp (J j i)), ?_, ?_, ?_, ?_⟩
    · exact fun n i => averageLp_ae hp' n (hF i) hK (hFs i).1
    · exact fun n j i => averageLp_ae hp' n (hJ j i) hK (hJs j i)
    · exact tendsto_pi_nhds.mpr fun i => averageLp_tendsto hp' ((hF i).toLp (F i))
    · exact tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun i =>
        averageLp_tendsto hp' ((hJ j i).toLp (J j i))

#print axioms the_same_reflected_weak_jets_have_their_actual_symmetric_mollification


end KnotHolonomy.ProofExecution20261113.OriginalReflectedJetsHaveTheirActualSymmetricMollification
