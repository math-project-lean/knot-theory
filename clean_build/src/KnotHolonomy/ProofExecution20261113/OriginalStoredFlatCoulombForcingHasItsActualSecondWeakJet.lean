import KnotHolonomy.ProofExecution20261113.OriginalCoulombGaugeHasItsActualFourCoordinateRows
import KnotHolonomy.ProofExecution20261113.OriginalNativeAtlasLimitSuppliesItsActualSmallWindowRows
import KnotHolonomy.ProofExecution20261113.OriginalAffineWeakConnectionEntersItsActualCoulombGraph
import KnotHolonomy.ProofExecution20261113.OriginalWeakPolarComparisonCarriesItsActualSobolevJets
import KnotHolonomy.ProofExecution20261113.OriginalMixedWeakJetsHaveTheirActualOneSmoothApproximation

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ContDiff ENNReal BigOperators InnerProductSpace
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1200000

namespace KnotHolonomy.ProofExecution20261113.OriginalStoredFlatCoulombForcingHasItsActualSecondWeakJet

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows
  (Gram quadraticRead nativePairRead sameSDRead)
open OriginalFiniteCoulombAtlasHasItsCommonNativeLimit
  (NativeCoulombStage NativeCoulombLimit NativeCoulombLimitOf)
open OriginalNativeAtlasLimitSuppliesItsActualSmallWindowRows
  (nativeLimitValue nativeLimitOrderedJet)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)

def ExpectedActualStoredFlatCoulombForcingHasItsSameOrderedSecondWeakJet : Prop :=
  ∀ {K U P O Kc W : Set E4} {m : ℕ} (basis : OrthonormalBasis (Fin m) ℝ V)
    {X : Submodule ℝ (Jet 2)} (stage : ℕ → NativeCoulombStage X)
    (L : NativeCoulombLimit K m) (H : Fin 4 → Fin 4 → Fin 4 → E4 → V),
    let A := nativeLimitValue basis L
    let J := nativeLimitOrderedJet basis L
    let Q := fun (r : Fin 4) x => -quadraticRead (1 : Gram) (fun i => A i x) r
    let DQ := fun (r j : Fin 4) x =>
      -Fin.cases 0 (sameSDRead (1 : Gram) (nativePairRead (fun i l =>
        bracket (J j i x) (A l x) + bracket (A i x) (J j l x)))) r
    let D₂Q := fun (r j k : Fin 4) x =>
      -Fin.cases 0 (sameSDRead (1 : Gram) (nativePairRead (fun i l =>
        bracket (H j k i x) (A l x) + bracket (J j i x) (J k l x) +
        bracket (J k i x) (J j l x) + bracket (A i x) (H j k l x)))) r
    IsCompact K → IsOpen U → U ⊆ K → U ⊆ Ball →
    IsOpen O → O ⊆ U → IsCompact Kc → Kc ⊆ O → IsOpen W → W ⊆ Kc →
    NativeCoulombLimitOf U P basis stage L →
    (∀ j, OriginalNativeAffineWeakRows O O (J j) (H j)) →
    OriginalNativeAffineWeakRows W W Q (fun j r => DQ r j) ∧
      ∀ j, OriginalNativeAffineWeakRows W W (fun r => DQ r j) (fun k r => D₂Q r j k)

universe u v w

open ENNReal
open scoped NNReal

open OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore (D)
open OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation
  (strongSixOnWindow weakSixLocalDirection)
open OriginalNativeAtlasLimitSuppliesItsActualSmallWindowRows
  (the_same_actual_atlas_limit_has_its_native_strong_six_read
    the_same_actual_atlas_limit_keeps_its_weak_ordered_rows_on_its_window)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows
  (the_same_coulomb_euclidean_operator_is_its_actual_flat_symbol)
open OriginalWeakPolarComparisonCarriesItsActualSobolevJets
  (derivativeRow WeakDirectionalRow)

open private derivative_row_bilinear derivative_row_contDiff product_second_read
  smooth_directional_row norm_bound_of_compact_test tendsto_zero_of_uniform_upper
  uniform_bilinear bilinear_norm continuous_uniform_strong_six
  from KnotHolonomy.ProofExecution20261113.OriginalWeakPolarComparisonCarriesItsActualSobolevJets

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (⊤ : ℝ≥0∞)) := ⟨le_top⟩

private def StrongWindow {E : Type u} [NormedAddCommGroup E]
    (μ : Measure E4) (p : ℝ≥0∞) (f : ℕ → E4 → E) (a : E4 → E) : Prop :=
  (∀ n, MemLp (f n) p μ) ∧ MemLp a p μ ∧
    Tendsto (fun n => eLpNorm (fun x => f n x - a x) p μ) atTop (𝓝 0)

private theorem StrongWindow.add {E : Type u} [NormedAddCommGroup E]
    {μ : Measure E4} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f g : ℕ → E4 → E} {a b : E4 → E}
    (hf : StrongWindow μ p f a) (hg : StrongWindow μ p g b) :
    StrongWindow μ p (fun n x => f n x + g n x) (fun x => a x + b x) := by
  refine ⟨fun n => (hf.1 n).add (hg.1 n), hf.2.1.add hg.2.1, ?_⟩
  have hu : Tendsto (fun n => eLpNorm (fun x => f n x - a x) p μ +
      eLpNorm (fun x => g n x - b x) p μ) atTop (𝓝 0) := by
    simpa only [zero_add] using hf.2.2.add hg.2.2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun _ => zero_le)
  intro n
  change eLpNorm (fun x => f n x + g n x - (a x + b x)) p μ ≤ _
  rw [show (fun x => f n x + g n x - (a x + b x)) =
      (fun x => f n x - a x) + (fun x => g n x - b x) by
    funext x
    change f n x + g n x - (a x + b x) = (f n x - a x) + (g n x - b x)
    abel]
  exact eLpNorm_add_le hp

private theorem StrongWindow.lower_exponent {E : Type u} [NormedAddCommGroup E]
    {μ : Measure E4} [IsFiniteMeasure μ] {p q : ℝ≥0∞}
    {f : ℕ → E4 → E} {a : E4 → E} (h : StrongWindow μ q f a)
    (hpq : p ≤ q) (hpow : 0 ≤ 1 / p.toReal - 1 / q.toReal) : StrongWindow μ p f a := by
  let C : ℝ≥0∞ := μ univ ^ (1 / p.toReal - 1 / q.toReal)
  have hC : C ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hpow (measure_ne_top μ _)
  refine ⟨fun n => (h.1 n).mono_exponent hpq, h.2.1.mono_exponent hpq, ?_⟩
  have hu : Tendsto (fun n => eLpNorm (fun x => f n x - a x) q μ * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const h.2.2 (Or.inr hC)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun _ => zero_le)
  intro n
  exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq ((h.1 n).sub h.2.1).aestronglyMeasurable

private theorem StrongWindow.bilinear
    {E : Type u} {F : Type v} {G : Type w}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {μ : Measure E4} {p q r : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)] [HolderTriple p q r]
    (B : E →L[ℝ] F →L[ℝ] G)
    {f : ℕ → E4 → E} {a : E4 → E} {g : ℕ → E4 → F} {b : E4 → F}
    (hf : StrongWindow μ p f a) (hg : StrongWindow μ q g b) :
    StrongWindow μ r (fun n x => B (f n x) (g n x)) (fun x => B (a x) (b x)) := by
  refine ⟨fun n => B.memLp_of_bilin r (hf.1 n) (hg.1 n),
    B.memLp_of_bilin r hf.2.1 hg.2.1, ?_⟩
  let C := eLpNorm b q μ + 1
  have hC : C ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hg.2.1.eLpNorm_ne_top, by simp⟩
  have hB : ‖B‖ₑ ≠ ⊤ := by simp
  have hA : ‖B‖ₑ * eLpNorm a p μ ≠ ⊤ := ENNReal.mul_ne_top hB hf.2.1.eLpNorm_ne_top
  have h₁ : Tendsto (fun n => ‖B‖ₑ * eLpNorm (fun x => f n x - a x) p μ * C) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using
      ENNReal.Tendsto.mul_const (ENNReal.Tendsto.const_mul hf.2.2 (Or.inr hB)) (Or.inr hC)
  have h₂ : Tendsto (fun n => (‖B‖ₑ * eLpNorm a p μ) *
      eLpNorm (fun x => g n x - b x) q μ) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hg.2.2 (Or.inr hA)
  have hLim : Tendsto (fun n => ‖B‖ₑ * eLpNorm (fun x => f n x - a x) p μ * C +
      (‖B‖ₑ * eLpNorm a p μ) * eLpNorm (fun x => g n x - b x) q μ) atTop (𝓝 0) := by
    simpa only [zero_add] using h₁.add h₂
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLim
    (Eventually.of_forall fun _ => zero_le)
  filter_upwards [hg.2.2.eventually_lt_const (show (0 : ℝ≥0∞) < 1 by norm_num)] with n hn
  let e := fun x => B (f n x - a x) (g n x)
  let d := fun x => B (a x) (g n x - b x)
  have hG : eLpNorm (g n) q μ ≤ C := by
    have htri : eLpNorm (g n) q μ ≤ eLpNorm (fun x => g n x - b x) q μ + eLpNorm b q μ := by
      have heq : (fun x => g n x - b x) + b = g n := by
        funext x
        exact sub_add_cancel _ _
      calc
        eLpNorm (g n) q μ = eLpNorm ((fun x => g n x - b x) + b) q μ := congrArg (fun y => eLpNorm y q μ) heq.symm
        _ ≤ _ := eLpNorm_add_le (show 1 ≤ q from Fact.out)
    exact htri.trans (by dsimp [C]; rw [add_comm]; gcongr)
  have he : eLpNorm e r μ ≤ ‖B‖ₑ * eLpNorm (fun x => f n x - a x) p μ * C :=
    (eLpNorm_le_enorm_mul_eLpNorm_mul_eLpNorm (p := p) (q := q) (r := r) B
      ((hf.1 n).sub hf.2.1).aestronglyMeasurable (hg.1 n).aestronglyMeasurable).trans
        (by
          change ‖B‖ₑ * eLpNorm (fun x => f n x - a x) p μ * eLpNorm (g n) q μ ≤ _
          gcongr)
  have hd : eLpNorm d r μ ≤ ‖B‖ₑ * eLpNorm a p μ *
      eLpNorm (fun x => g n x - b x) q μ :=
    eLpNorm_le_enorm_mul_eLpNorm_mul_eLpNorm (p := p) (q := q) (r := r) B hf.2.1.aestronglyMeasurable
      ((hg.1 n).sub hg.2.1).aestronglyMeasurable
  change eLpNorm (fun x => B (f n x) (g n x) - B (a x) (b x)) r μ ≤ _
  rw [show (fun x => B (f n x) (g n x) - B (a x) (b x)) = e + d by
    funext x
    change _ = B (f n x - a x) (g n x) + B (a x) (g n x - b x)
    rw [map_sub, _root_.sub_apply, map_sub]
    abel]
  exact (eLpNorm_add_le (show 1 ≤ r from Fact.out)).trans (add_le_add he hd)

private theorem strong_top_of_uniform {E : Type u} [NormedAddCommGroup E]
    {W : Set E4} (hW : MeasurableSet W) {f : ℕ → E4 → E} {a : E4 → E}
    (hf : ∀ n, ContinuousOn (f n) W) (ha : ContinuousOn a W)
    (hU : TendstoUniformlyOn f a atTop W) {C : ℝ}
    (hB : ∀ n x, x ∈ W → ‖f n x‖ ≤ C ∧ ‖a x‖ ≤ C) :
    StrongWindow (volume.restrict W) ⊤ f a := by
  have hAE := ae_restrict_mem (μ := (volume : Measure E4)) hW
  refine ⟨fun n => memLp_top_of_bound ((hf n).aestronglyMeasurable hW) C
    (hAE.mono fun x hx => (hB n x hx).1),
    memLp_top_of_bound (ha.aestronglyMeasurable hW) C
      (hAE.mono fun x hx => (hB 0 x hx).2), ?_⟩
  apply tendsto_zero_of_uniform_upper (K := 1) (by simp)
  intro δ hδ
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hU δ hδ] with n hn
  have hm : AEStronglyMeasurable (f n - a) (volume.restrict W) :=
    ((hf n).sub ha).aestronglyMeasurable hW
  change eLpNorm (f n - a) ⊤ (volume.restrict W) ≤ 1 * ENNReal.ofReal δ
  rw [one_mul, eLpNorm_exponent_top hm]
  apply eLpNormEssSup_le_of_ae_bound
  filter_upwards [hAE] with x hx
  change ‖f n x - a x‖ ≤ δ
  simpa only [dist_eq_norm, norm_sub_rev] using (hn x hx).le

private theorem memLp_smooth_window {W K : Set E4} {f : E4 → V}
    (hW : MeasurableSet W) (hK : IsCompact K) (hWK : W ⊆ K)
    [IsFiniteMeasure ((volume : Measure E4).restrict W)] (hf : Continuous f) :
    MemLp f 6 ((volume : Measure E4).restrict W) := by
  obtain ⟨C, hC⟩ := hK.bddAbove_image hf.norm.continuousOn
  apply (memLp_top_of_bound (hf.continuousOn.aestronglyMeasurable hW) C ?_).mono_exponent le_top
  filter_upwards [ae_restrict_mem (μ := (volume : Measure E4)) hW] with x hx
  exact hC ⟨x, hWK hx, rfl⟩

private theorem test_integral_limit {W : Set E4} [IsFiniteMeasure ((volume : Measure E4).restrict W)]
    {f : ℕ → E4 → V} {a : E4 → V} (h : StrongWindow (volume.restrict W) 2 f a)
    {φ : E4 → ℝ} (hφ : Continuous φ) (hφK : HasCompactSupport φ) :
    Integrable (fun x => φ x • a x) (volume.restrict W) ∧
    Tendsto (fun n => ∫ x, φ x • f n x ∂(volume.restrict W)) atTop
      (𝓝 (∫ x, φ x • a x ∂(volume.restrict W))) := by
  obtain ⟨C, hC⟩ := norm_bound_of_compact_test hφ hφK
  have hMem : MemLp φ ⊤ (volume.restrict W) :=
    memLp_top_of_bound hφ.aestronglyMeasurable C (Eventually.of_forall hC)
  have hConst : StrongWindow (volume.restrict W) ⊤ (fun _ => φ) φ :=
    ⟨fun _ => hMem, hMem, by simp⟩
  have hProd := hConst.bilinear (r := 2) (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] V →L[ℝ] V) h
  have hOne := hProd.lower_exponent (p := 1) (by norm_num) (by norm_num)
  refine ⟨memLp_one_iff_integrable.mp hOne.2.1, ?_⟩
  exact tendsto_integral_of_L1' _ (Eventually.of_forall fun n => memLp_one_iff_integrable.mp (hOne.1 n)) hOne.2.2

private def WeakWindow (W : Set E4) (f : E4 → V) (d : Fin 4 → E4 → V) : Prop :=
  MemLp f 2 (volume.restrict W) ∧
    ∀ i, MemLp (d i) 2 (volume.restrict W) ∧ WeakDirectionalRow W i f (d i)

private theorem close_smooth_window {K W : Set E4}
    [IsFiniteMeasure ((volume : Measure E4).restrict W)]
    (hK : IsCompact K) (hW : IsOpen W) (hWK : W ⊆ K)
    {f : ℕ → E4 → V} {a : E4 → V} {d : Fin 4 → E4 → V}
    (hf : ∀ n, ContDiff ℝ ∞ (f n)) (h : StrongWindow (volume.restrict W) 2 f a)
    (hd : ∀ i, StrongWindow (volume.restrict W) 2 (fun n => derivativeRow (f n) i) (d i)) :
    WeakWindow W a d := by
  refine ⟨h.2.1, fun i => ⟨(hd i).2.1, ?_⟩⟩
  intro φ hφ hφK hSupp
  let ψ := derivativeRow φ i
  have hψC : Continuous ψ := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hψK : HasCompactSupport ψ := hφK.fderiv_apply _ _
  obtain ⟨hL, hLT⟩ := test_integral_limit (hd i) hφ.continuous hφK
  obtain ⟨hR, hRT⟩ := test_integral_limit h hψC hψK
  refine ⟨hL, hR, tendsto_nhds_unique hLT ?_⟩
  apply hRT.neg.congr'
  refine Eventually.of_forall fun n => ?_
  have hsC : Continuous (derivativeRow (f n) i) :=
    ((hf n).continuous_fderiv (by simp)).clm_apply continuous_const
  exact ((smooth_directional_row hW (hf n).contDiffOn i
    (memLp_smooth_window hW.measurableSet hK hWK (hf n).continuous)
    (memLp_smooth_window hW.measurableSet hK hWK hsC) φ hφ hφK hSupp).2.2).symm

private theorem WeakWindow.add {W : Set E4} {f g : E4 → V} {d e : Fin 4 → E4 → V}
    (hf : WeakWindow W f d) (hg : WeakWindow W g e) :
    WeakWindow W (fun x => f x + g x) (fun i x => d i x + e i x) := by
  refine ⟨hf.1.add hg.1, fun i => ⟨(hf.2 i).1.add (hg.2 i).1, ?_⟩⟩
  intro φ hφ hφK hSupp
  obtain ⟨hL, hR, hEq⟩ := (hf.2 i).2 φ hφ hφK hSupp
  obtain ⟨hL', hR', hEq'⟩ := (hg.2 i).2 φ hφ hφK hSupp
  simp only [smul_add]
  refine ⟨hL.add hL', hR.add hR', ?_⟩
  rw [integral_add hL hL', integral_add hR hR', hEq, hEq', neg_add]

private theorem WeakWindow.neg {W : Set E4} {f : E4 → V} {d : Fin 4 → E4 → V}
    (hf : WeakWindow W f d) : WeakWindow W (fun x => -f x) (fun i x => -d i x) := by
  refine ⟨hf.1.neg, fun i => ⟨(hf.2 i).1.neg, ?_⟩⟩
  intro φ hφ hφK hSupp
  obtain ⟨hL, hR, hEq⟩ := (hf.2 i).2 φ hφ hφK hSupp
  simp only [smul_neg]
  exact ⟨hL.neg, hR.neg, by simpa only [integral_neg, neg_neg] using congrArg Neg.neg hEq⟩

private theorem WeakWindow.zero (W : Set E4) :
    WeakWindow W (fun _ => 0) (fun _ _ => 0) := by
  refine ⟨MemLp.zero, fun i => ⟨MemLp.zero, ?_⟩⟩
  intro φ hφ hφK hSupp
  simp only [smul_zero, integral_zero, neg_zero, and_true]
  exact ⟨integrable_zero _ _ _, integrable_zero _ _ _⟩

set_option maxHeartbeats 1600000 in
private theorem actual_pair_has_its_ordered_weak_rows {K W : Set E4}
    [IsFiniteMeasure ((volume : Measure E4).restrict W)]
    (hK : IsCompact K) (hW : IsOpen W) (hWK : W ⊆ K)
    (B : V →L[ℝ] V →L[ℝ] V)
    {f g : ℕ → E4 → V} {a b : E4 → V}
    {da db : Fin 4 → E4 → V} {ha hb : Fin 4 → Fin 4 → E4 → V}
    (hf : ∀ n, ContDiff ℝ ∞ (f n)) (hg : ∀ n, ContDiff ℝ ∞ (g n))
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hu₁ : TendstoUniformlyOn f a atTop W) (hu₂ : TendstoUniformlyOn g b atTop W)
    (hb₁ : ∀ n x, x ∈ W → ‖f n x‖ ≤ C₁ ∧ ‖a x‖ ≤ C₁)
    (hb₂ : ∀ n x, x ∈ W → ‖g n x‖ ≤ C₂ ∧ ‖b x‖ ≤ C₂)
    (hF : StrongWindow (volume.restrict W) ⊤ f a)
    (hG : StrongWindow (volume.restrict W) ⊤ g b)
    (hF₆ : StrongWindow (volume.restrict W) 6 f a)
    (hG₆ : StrongWindow (volume.restrict W) 6 g b)
    (hDA : ∀ j, StrongWindow (volume.restrict W) 6 (fun n => derivativeRow (f n) j) (da j))
    (hDB : ∀ j, StrongWindow (volume.restrict W) 6 (fun n => derivativeRow (g n) j) (db j))
    (hHA : ∀ j k, StrongWindow (volume.restrict W) 2
      (fun n => derivativeRow (derivativeRow (f n) j) k) (ha j k))
    (hHB : ∀ j k, StrongWindow (volume.restrict W) 2
      (fun n => derivativeRow (derivativeRow (g n) j) k) (hb j k)) :
    let Q := fun x => B (a x) (b x)
    let J := fun j x => B (da j x) (b x) + B (a x) (db j x)
    let H := fun j k x => B (ha j k x) (b x) + B (da j x) (db k x) +
      B (da k x) (db j x) + B (a x) (hb j k x)
    WeakWindow W Q J ∧ ∀ j, WeakWindow W (J j) (H j) := by
  intro Q J H
  let P := fun n x => B (f n x) (g n x)
  have hP (n : ℕ) : ContDiff ℝ ∞ (P n) :=
    (B.contDiff.comp (hf n)).clm_apply (hg n)
  have hDP (n : ℕ) (j : Fin 4) : ContDiff ℝ ∞ (derivativeRow (P n) j) :=
    contDiffOn_univ.mp (derivative_row_contDiff isOpen_univ (hP n).contDiffOn j)
  let hol : HolderTriple (6 : ℝ≥0∞) 6 3 := ⟨by
    change (((6 : ℝ≥0) : ℝ≥0∞)⁻¹ + ((6 : ℝ≥0) : ℝ≥0∞)⁻¹ = ((3 : ℝ≥0) : ℝ≥0∞)⁻¹)
    rw [← ENNReal.coe_inv (by norm_num : (6 : ℝ≥0) ≠ 0),
      ← ENNReal.coe_inv (by norm_num : (3 : ℝ≥0) ≠ 0)]
    norm_cast
    norm_num⟩
  have r₀ : StrongWindow (volume.restrict W) 2 P Q := by
    have hUniform : TendstoUniformlyOn P Q atTop W :=
      uniform_bilinear B hu₁ hu₂ hC₁ hC₂
        (fun n x hx => (hb₂ n x hx).1) (fun x hx => (hb₁ 0 x hx).2)
    have hBound {x y : V} (hx : ‖x‖ ≤ C₁) (hy : ‖y‖ ≤ C₂) :
        ‖B x y‖ ≤ ‖B‖ * C₁ * C₂ :=
      (bilinear_norm B x y).trans (by gcongr)
    have hContQ : ContinuousOn Q W :=
      hUniform.continuousOn (Frequently.of_forall fun n => (hP n).continuous.continuousOn)
    have hS : StrongWindow (volume.restrict W) 6 P Q :=
      continuous_uniform_strong_six hW (hK.isBounded.subset hWK)
        (fun n => (hP n).continuous.continuousOn) hContQ hUniform
        (fun n x hx => hBound (hb₁ n x hx).1 (hb₂ n x hx).1)
        (fun x hx => hBound (hb₁ 0 x hx).2 (hb₂ 0 x hx).2)
    exact hS.lower_exponent (by norm_num) (by norm_num)
  have r₁ (j : Fin 4) :
      StrongWindow (volume.restrict W) 2 (fun n => derivativeRow (P n) j) (J j) := by
    have h₁ := (hDA j).bilinear (r := 3) B hG₆
    have h₂ := hF₆.bilinear (r := 3) B (hDB j)
    have hl := (h₁.add (by norm_num) h₂).lower_exponent (p := 2) (by norm_num) (by norm_num)
    have hEq : (fun n => derivativeRow (P n) j) =
        (fun n x => B (derivativeRow (f n) j x) (g n x) +
          B (f n x) (derivativeRow (g n) j x)) := by
      funext n x
      exact derivative_row_bilinear B ((hf n).differentiable (by simp) x)
        ((hg n).differentiable (by simp) x) j
    rw [hEq]
    exact hl
  have r₂ (j k : Fin 4) :
      StrongWindow (volume.restrict W) 2
        (fun n => derivativeRow (derivativeRow (P n) j) k) (H j k) := by
    have h₁ := hG.bilinear (r := 2) B.flip (hHA j k)
    have h₂ := (hDA j).bilinear (r := 3) B (hDB k)
    have h₃ := (hDA k).bilinear (r := 3) B (hDB j)
    have h₄ := hF.bilinear (r := 2) B (hHB j k)
    have h₂' := h₂.lower_exponent (p := 2) (by norm_num) (by norm_num)
    have h₃' := h₃.lower_exponent (p := 2) (by norm_num) (by norm_num)
    have hl := ((h₁.add (by norm_num) h₂').add (by norm_num) h₃').add (by norm_num) h₄
    have hEq : (fun n => derivativeRow (derivativeRow (P n) j) k) =
        (fun n x => B (derivativeRow (derivativeRow (f n) j) k x) (g n x) +
          B (derivativeRow (f n) j x) (derivativeRow (g n) k x) +
          B (derivativeRow (f n) k x) (derivativeRow (g n) j x) +
          B (f n x) (derivativeRow (derivativeRow (g n) j) k x)) := by
      funext n x
      exact product_second_read B isOpen_univ (hf n).contDiffOn (hg n).contDiffOn k j (mem_univ x)
    rw [hEq]
    exact hl
  exact ⟨close_smooth_window hK hW hWK hP r₀ r₁,
    fun j => close_smooth_window hK hW hWK (fun n => hDP n j) (r₁ j) (r₂ j)⟩

private theorem actual_flat_pair_read (b : Fin 4 → Fin 4 → V) (r : Fin 3) :
    sameSDRead (1 : Gram) (nativePairRead b) r =
      Fin.cases (b 0 1 + b 2 3)
        (Fin.cases (b 0 2 + b 3 1) (fun _ => b 0 3 + b 1 2)) r := by
  have h := the_same_coulomb_euclidean_operator_is_its_actual_flat_symbol.2 b
  fin_cases r
  · exact h.1
  · exact h.2.1
  · exact h.2.2



private def forcingReadFromPairs (b : Fin 4 → Fin 4 → V) (r : Fin 4) : V :=
  -Fin.cases 0 (sameSDRead (1 : Gram) (nativePairRead b)) r

private theorem weak_flat_read {W : Set E4} {p : Fin 4 → Fin 4 → E4 → V}
    {d : Fin 4 → Fin 4 → Fin 4 → E4 → V}
    (hp : ∀ i l, WeakWindow W (p i l) (d i l)) (r : Fin 4) :
    WeakWindow W (fun x => forcingReadFromPairs (fun i l => p i l x) r)
      (fun j x => forcingReadFromPairs (fun i l => d i l j x) r) := by
  refine r.cases ?_ (fun r => ?_)
  · simpa only [forcingReadFromPairs, Fin.cases_zero, neg_zero] using WeakWindow.zero W
  · refine r.cases ?_ (fun s => ?_)
    · simpa only [forcingReadFromPairs, Fin.cases_succ, Fin.cases_zero, actual_flat_pair_read]
        using ((hp 0 1).add (hp 2 3)).neg
    · refine s.cases ?_ (fun t => ?_)
      · simpa only [forcingReadFromPairs, Fin.cases_succ, Fin.cases_zero, actual_flat_pair_read]
          using ((hp 0 2).add (hp 3 1)).neg
      · have ht : t = 0 := Subsingleton.elim _ _
        subst t
        simpa only [forcingReadFromPairs, Fin.cases_succ, Fin.cases_zero, actual_flat_pair_read]
          using ((hp 0 3).add (hp 1 2)).neg

private theorem affine_rows_of_weak_window {W : Set E4} {f : Fin 4 → E4 → V}
    {d : Fin 4 → Fin 4 → E4 → V} (h : ∀ i, WeakWindow W (f i) (fun j => d j i)) :
    OriginalNativeAffineWeakRows W W f d :=
  ⟨fun i => (h i).1, fun j i => ((h i).2 j).1,
    fun φ hφ hC hS j i => (((h i).2 j).2 φ hφ hC hS).2.2⟩

open OriginalMixedWeakJetsHaveTheirActualOneSmoothApproximation
  (ExpectedActualMixedWeakJetsHaveTheirSameCompactWindowApproximation)

private theorem actual_flat_forcing_from_mixed_approximation
    (hmixed : ExpectedActualMixedWeakJetsHaveTheirSameCompactWindowApproximation.{0}) :
    ExpectedActualStoredFlatCoulombForcingHasItsSameOrderedSecondWeakJet := by
  intro K U P O Kc W m basis X stage L H A J Q DQ D₂Q
    hK hU hUK hUBall hO hOU hKc hKcO hW hWKc hL hH
  let μO : Measure E4 := volume.restrict O
  let μW : Measure E4 := volume.restrict W
  let finiteO : IsFiniteMeasure μO :=
    ⟨by rw [Measure.restrict_apply_univ]; exact
      (measure_mono (hOU.trans hUBall)).trans_lt measure_ball_lt_top⟩
  let finiteW : IsFiniteMeasure μW :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono hWKc).trans_lt hKc.measure_lt_top⟩
  have hAW := (the_same_actual_atlas_limit_has_its_native_strong_six_read
    K U P O m basis X stage L hK hO.measurableSet (hOU.trans hUK) hL).1
  obtain ⟨hWeakA, hJ6, _⟩ := the_same_actual_atlas_limit_keeps_its_weak_ordered_rows_on_its_window
    K U P O m basis X stage L hK hO hOU hUK hL
  have hApprox (i : Fin 4) := hmixed V O Kc W (A i) (fun j => J j i) (fun k j => H j k i)
    hO (hOU.trans hUBall) hKc hKcO hW.measurableSet hWKc
    (hAW i).1 ((hAW i).2.1.mono_exponent le_top)
    (fun j => ⟨hJ6 j i, fun φ hφ hC hS => hWeakA.2.2 φ hφ hC hS j i⟩)
    (fun k j => ⟨(hH j).2.1 k i, fun φ hφ hC hS => (hH j).2.2 φ hφ hC hS k i⟩)
  choose f C hData using hApprox
  have hC (i : Fin 4) : 0 ≤ C i := (hData i).1
  have hSmooth (i : Fin 4) (n : ℕ) : ContDiff ℝ ∞ (f i n) := ((hData i).2.1 n).1
  have hUnif (i : Fin 4) : TendstoUniformlyOn (f i) (A i) atTop Kc := (hData i).2.2.1
  have hBound (i : Fin 4) := (hData i).2.2.2.1
  have hA6 (i : Fin 4) : StrongWindow μW 6 (f i) (A i) := (hData i).2.2.2.2.1
  have hFJ (i j : Fin 4) : StrongWindow μW 6 (fun n => derivativeRow (f i n) j) (J j i) :=
    (hData i).2.2.2.2.2.1 j
  have hFH (i j k : Fin 4) : StrongWindow μW 2
      (fun n => derivativeRow (derivativeRow (f i n) j) k) (H j k i) :=
    (hData i).2.2.2.2.2.2 k j
  have hFtop (i : Fin 4) : StrongWindow μW ⊤ (f i) (A i) :=
    strong_top_of_uniform hW.measurableSet (fun n => (hSmooth i n).continuous.continuousOn)
      ((hAW i).1.mono (hWKc.trans hKcO)) ((hUnif i).mono hWKc)
      (fun n x hx => hBound i n x (hWKc hx))
  let q := fun i l x => bracket (A i x) (A l x)
  let d := fun i l j x => bracket (J j i x) (A l x) + bracket (A i x) (J j l x)
  let e := fun i l j k x => bracket (H j k i x) (A l x) +
    bracket (J j i x) (J k l x) + bracket (J k i x) (J j l x) + bracket (A i x) (H j k l x)
  have hRead (i l : Fin 4) : WeakWindow W (q i l) (d i l) ∧
      ∀ j, WeakWindow W (d i l j) (e i l j) :=
    actual_pair_has_its_ordered_weak_rows hKc hW hWKc bracket
      (hSmooth i) (hSmooth l)
      (hC i) (hC l) ((hUnif i).mono hWKc) ((hUnif l).mono hWKc)
      (fun n x hx => hBound i n x (hWKc hx)) (fun n x hx => hBound l n x (hWKc hx))
      (hFtop i) (hFtop l) (hA6 i) (hA6 l) (hFJ i) (hFJ l)
      (hFH i) (hFH l)
  exact ⟨affine_rows_of_weak_window (weak_flat_read fun i l => (hRead i l).1),
    fun j => affine_rows_of_weak_window (weak_flat_read fun i l => (hRead i l).2 j)⟩


theorem the_actual_stored_flat_coulomb_forcing_has_its_same_ordered_second_weak_jet :
    ExpectedActualStoredFlatCoulombForcingHasItsSameOrderedSecondWeakJet :=
  actual_flat_forcing_from_mixed_approximation
    KnotHolonomy.ProofExecution20261113.OriginalMixedWeakJetsHaveTheirActualOneSmoothApproximation.the_actual_mixed_weak_jets_have_their_same_compact_window_approximation.{0}

end KnotHolonomy.ProofExecution20261113.OriginalStoredFlatCoulombForcingHasItsActualSecondWeakJet
