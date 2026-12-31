import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.S4FourCoordinateL2MollifierRepresentation
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.Holder

noncomputable section

open Set Function Filter MeasureTheory
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped ContDiff _root_.Topology MeasureTheory ENNReal NNReal Pointwise BoundedContinuousFunction

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

namespace KnotHolonomy.ProofExecution20261113.S4FourCoordinateL2MollificationCompactImages

private abbrev Coordinates := EuclideanSpace ℂ (Fin 2 × Fin 2)
private abbrev volume4 : Measure E4 := volume
private abbrev L2 := Lp Coordinates 2 volume4

private def recordBoundary (stage : String) : Lean.Elab.Command.CommandElabM Unit := do
  Lean.logInfo m!"B386:{stage}:NOT_PASS {← IO.monoMsNow}"

run_cmd recordBoundary "BEGIN"

private def scaledKernel (k : E4 → ℝ) (ε : ℝ) (x : E4) : ℝ :=
  (ε ^ Module.finrank ℝ E4)⁻¹ * k (ε⁻¹ • x)

private theorem scaled_kernel_bounds (k : E4 → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hk : ContDiff ℝ ∞ k) (hkSupp : tsupport k ⊆ Metric.closedBall (0 : E4) 1) :
    ∃ (B : ℝ) (L : ℝ≥0), 0 ≤ B ∧
      (∀ x : E4, ‖scaledKernel k ε x‖ ≤ B) ∧ LipschitzWith L (scaledKernel k ε) := by
  let q := scaledKernel k ε
  have hqSmooth : ContDiff ℝ ∞ q :=
    contDiff_const.mul (hk.comp (ContDiff.const_smul ε⁻¹ contDiff_id))
  have hSupp : support q ⊆ Metric.closedBall (0 : E4) ε := by
    intro x hx
    have hxK : ε⁻¹ • x ∈ support k := by
      by_contra hn
      have hZero := notMem_support.mp hn
      exact hx (by simp [q, scaledKernel, hZero])
    have hUnit := hkSupp (subset_closure hxK)
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hε.le)] at hUnit
    rw [Metric.mem_closedBall, dist_zero_right]
    calc
      ‖x‖ = ε * (ε⁻¹ * ‖x‖) := by rw [← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul]
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left hUnit hε.le
      _ = ε := mul_one _
  have hqCompact : HasCompactSupport q := (isCompact_closedBall _ _).closure_of_subset hSupp
  have hDerivativeCompact : HasCompactSupport (fderiv ℝ q) := hqCompact.fderiv (𝕜 := ℝ)
  obtain ⟨B, hB⟩ := hqCompact.exists_bound_of_continuous hqSmooth.continuous
  obtain ⟨D, hD⟩ := hDerivativeCompact.exists_bound_of_continuous
    (hqSmooth.continuous_fderiv (by simp))
  have hB0 : 0 ≤ B := (norm_nonneg (q 0)).trans (hB 0)
  have hD0 : 0 ≤ D := (norm_nonneg (fderiv ℝ q 0)).trans (hD 0)
  refine ⟨B, ⟨D, hD0⟩, hB0, hB, ?_⟩
  apply lipschitzWith_of_nnnorm_fderiv_le (hqSmooth.differentiable (by simp))
  intro x
  exact hD x

private theorem scaled_readout (k : E4 → ℝ) (u : E4 → Coordinates) (ε : ℝ) (hε : 0 < ε)
    (x : E4) :
    (∫ z : E4, k z • u (x - ε • z) ∂volume4) =
      ∫ y : E4, scaledKernel k ε (x - y) • u y ∂volume4 := by
  let D : ℝ := ε ^ Module.finrank ℝ E4
  let q := scaledKernel k ε
  let m := ∫ z : E4, k z • u (x - ε • z) ∂volume4
  have : volume4.IsNegInvariant := ⟨by
    change Measure.map (fun x : E4 => -x) volume4 = volume4
    simpa only [neg_one_smul, abs_inv, abs_neg_one_pow, inv_one, ENNReal.ofReal_one, one_smul]
      using Measure.map_addHaar_smul volume4 (r := (-1 : ℝ)) (by norm_num)⟩
  have hScale := Measure.integral_comp_inv_smul_of_nonneg volume4
    (fun z : E4 => k z • u (x - ε • z)) (R := ε) hε.le
  have hChange :
      (∫ z : E4, k (ε⁻¹ • z) • u (x - z) ∂volume4) = D • m := by
    simpa only [smul_smul, mul_inv_cancel₀ hε.ne', one_smul, D, m] using hScale
  have hD : D ≠ 0 := pow_ne_zero _ hε.ne'
  change m = ∫ y : E4, q (x - y) • u y ∂volume4
  calc
    m = D⁻¹ • (D • m) := by rw [← mul_smul, inv_mul_cancel₀ hD, one_smul]
    _ = ∫ y : E4, q y • u (x - y) ∂volume4 := by
      rw [← hChange, ← integral_smul]
      apply integral_congr_ae
      exact Eventually.of_forall fun y => (mul_smul D⁻¹ (k (ε⁻¹ • y)) (u (x - y))).symm
    _ = _ := by
      have h := integral_sub_left_eq_self (fun y : E4 => q (x - y) • u y) volume4 x
      simpa only [sub_sub_cancel] using h

run_cmd recordBoundary "SAME_SCALED_KERNEL_AND_GLOBAL_BOUNDS_END"

private theorem integrable_and_l1_bound (K : Set E4) (hK : IsCompact K)
    (u : E4 → Coordinates) (hu : MemLp u 2 volume4) (hSupp : support u ⊆ K)
    (M : ℝ) (hM : 0 ≤ M) (hNorm : ‖hu.toLp u‖ ≤ M) :
    Integrable u volume4 ∧ (∫ x : E4, ‖u x‖ ∂volume4) ≤ M * (volume4.real K) ^ (1 / 2 : ℝ) := by
  let ν := volume4.restrict K
  have hν : ν univ = volume4 K := by simp [ν, Measure.restrict_apply, MeasurableSet.univ]
  have : IsFiniteMeasure ν := ⟨by rw [hν]; exact hK.measure_lt_top⟩
  have hl : MemLp u 2 ν := MemLp.mono_measure Measure.restrict_le_self hu
  have hi : IntegrableOn u K volume4 := memLp_one_iff_integrable.mp (hl.mono_exponent (by norm_num))
  have huZero (x : E4) (hx : x ∉ K) : u x = 0 := notMem_support.mp fun hx' => hx (hSupp hx')
  refine ⟨hi.integrable_of_forall_notMem_eq_zero huZero, ?_⟩
  have hENN : eLpNorm u 2 ν ≤ ENNReal.ofReal M := calc
    _ ≤ eLpNorm u 2 volume4 := eLpNorm_mono_measure u Measure.restrict_le_self
    _ = ENNReal.ofReal ‖hu.toLp u‖ := by rw [Lp.norm_toLp, ENNReal.ofReal_toReal hu.eLpNorm_ne_top]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hNorm
  have hHolder := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) hl.aestronglyMeasurable
  have hExp : 1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) := by norm_num
  rw [hν, hExp] at hHolder
  have hFin : ENNReal.ofReal M * (volume4 K) ^ (1 / 2 : ℝ) ≠ (∞ : ℝ≥0∞) :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hK.measure_ne_top)
  have hScaled : eLpNorm u 2 ν * (volume4 K) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal M * (volume4 K) ^ (1 / 2 : ℝ) := by gcongr
  have hReal := ENNReal.toReal_mono hFin (hHolder.trans hScaled)
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hM,
    eLpNorm_one_eq_lintegral_enorm hl.aestronglyMeasurable,
    ← integral_norm_eq_lintegral_enorm hl.aestronglyMeasurable] at hReal
  have hWhole : (∫ x : E4, ‖u x‖ ∂volume4) = ∫ x : E4, ‖u x‖ ∂ν := by
    change (∫ x : E4, ‖u x‖ ∂volume4) = ∫ x in K, ‖u x‖ ∂volume4
    rw [← integral_indicator hK.measurableSet]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      by_cases hx : x ∈ K
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx]
        change ‖u x‖ = 0
        rw [huZero x hx, norm_zero]
  rw [hWhole]
  exact hReal

private theorem integral_value_and_distance (q : E4 → ℝ) (hq : Continuous q)
    {B : ℝ} (hB : ∀ x : E4, ‖q x‖ ≤ B) {L : ℝ≥0} (hL : LipschitzWith L q)
    (u : E4 → Coordinates) (hU : Integrable u volume4) (N : ℝ)
    (hN : (∫ y : E4, ‖u y‖ ∂volume4) ≤ N) (hB0 : 0 ≤ B) :
    let m := fun x : E4 => ∫ y : E4, q (x - y) • u y ∂volume4;
    (∀ x : E4, ‖m x‖ ≤ B * N) ∧
    (∀ x y : E4, dist (m x) (m y) ≤ ((L : ℝ) * N) * dist x y) := by
  intro m
  have hInt (x : E4) : Integrable (fun y : E4 => q (x - y) • u y) volume4 :=
    hU.bdd_smul B (hq.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun y => hB (x - y))
  constructor
  · intro x
    calc
      ‖m x‖ ≤ ∫ y : E4, ‖q (x - y) • u y‖ ∂volume4 := norm_integral_le_integral_norm _
      _ ≤ ∫ y : E4, B * ‖u y‖ ∂volume4 := by
        apply integral_mono (hInt x).norm (hU.norm.const_mul B)
        intro y
        change ‖q (x - y) • u y‖ ≤ B * ‖u y‖
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hB (x - y)) (norm_nonneg _)
      _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hN hB0
  · intro x z
    let A := (L : ℝ) * dist x z
    have hA : 0 ≤ A := mul_nonneg L.coe_nonneg dist_nonneg
    have hDiff : (m x - m z) =
        ∫ y : E4, q (x - y) • u y - q (z - y) • u y ∂volume4 :=
      (integral_sub (hInt x) (hInt z)).symm
    have hIntDiff : Integrable (fun y : E4 => q (x - y) • u y - q (z - y) • u y) volume4 := by
      have hi := (hInt x).sub (hInt z)
      exact hi.congr (Eventually.of_forall (fun y => rfl))
    calc
      dist (m x) (m z) = ‖m x - m z‖ := dist_eq_norm _ _
      _ = ‖∫ y : E4, q (x - y) • u y - q (z - y) • u y ∂volume4‖ := by rw [hDiff]
      _ ≤ ∫ y : E4, ‖q (x - y) • u y - q (z - y) • u y‖ ∂volume4 :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ y : E4, A * ‖u y‖ ∂volume4 := by
        apply integral_mono hIntDiff.norm (hU.norm.const_mul A)
        intro y
        change ‖q (x - y) • u y - q (z - y) • u y‖ ≤ A * ‖u y‖
        rw [← sub_smul, norm_smul, ← dist_eq_norm]
        have hh := hL.dist_le_mul (x - y) (z - y)
        rw [dist_sub_right _ _ _] at hh
        exact mul_le_mul_of_nonneg_right hh (norm_nonneg _)
      _ ≤ A * N := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hN hA
      _ = _ := by dsimp only [A]; ring

run_cmd recordBoundary "ACTUAL_COMPACT_INPUT_L1_AND_LIPSCHITZ_ESTIMATES_END"

private def zeroExtension {S : Set E4} (f : S →ᵇ Coordinates) : E4 → Coordinates :=
  Function.extend (fun y : S => (y : E4)) f (fun _ => 0)

private theorem zeroExtension_mem {S : Set E4} (f : S →ᵇ Coordinates)
    (x : E4) (hx : x ∈ S) : zeroExtension f x = f ⟨x, hx⟩ :=
  (Subtype.val_injective : Function.Injective (fun y : S => (y : E4))).extend_apply
    f (fun _ => 0) ⟨x, hx⟩

private theorem zeroExtension_notMem {S : Set E4} (f : S →ᵇ Coordinates)
    (x : E4) (hx : x ∉ S) : zeroExtension f x = 0 := by
  apply Function.extend_apply'
  rintro ⟨y, rfl⟩
  exact hx y.property

private theorem zeroExtension_memLp {S : Set E4} (hS : IsCompact S) (f : S →ᵇ Coordinates) :
    MemLp (zeroExtension f) 2 volume4 := by
  have hMeas : Measurable (zeroExtension f) :=
    (MeasurableEmbedding.subtype_coe hS.measurableSet).measurable_extend
      f.continuous.measurable measurable_const
  apply (memLp_indicator_const 2 hS.measurableSet ‖f‖ (Or.inr hS.measure_ne_top)).mono'
    hMeas.aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    by_cases hx : x ∈ S
    · rw [zeroExtension_mem f x hx, Set.indicator_of_mem hx]
      exact f.norm_coe_le_norm ⟨x, hx⟩
    · rw [zeroExtension_notMem f x hx, Set.indicator_of_notMem hx, norm_zero]

private def zeroExtensionLp {S : Set E4} (hS : IsCompact S) (f : S →ᵇ Coordinates) : L2 :=
  (zeroExtension_memLp hS f).toLp (zeroExtension f)

private theorem uniformContinuous_zeroExtensionLp {S : Set E4} (hS : IsCompact S) :
    UniformContinuous (zeroExtensionLp hS) := by
  let c : ℝ≥0 := ⟨volume4.real S ^ (1 / (2 : ℝ≥0∞).toReal), Real.rpow_nonneg (by positivity) _⟩
  apply (show LipschitzWith c (zeroExtensionLp hS) from LipschitzWith.of_dist_le_mul ?_).uniformContinuous
  intro f g
  let w := indicatorConstLp (μ := volume4) (2 : ℝ≥0∞) hS.measurableSet hS.measure_ne_top (dist f g)
  have hW : (fun x : E4 => w x) =ᵐ[volume4] S.indicator (fun _ => dist f g) :=
    indicatorConstLp_coeFn
  have hF := (zeroExtension_memLp hS f).coeFn_toLp
  have hG := (zeroExtension_memLp hS g).coeFn_toLp
  have hLe : ‖zeroExtensionLp hS f - zeroExtensionLp hS g‖ ≤ ‖w‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Lp.coeFn_sub (zeroExtensionLp hS f) (zeroExtensionLp hS g), hF, hG, hW]
      with x hSub hfx hgx hwx
    change (zeroExtensionLp hS f - zeroExtensionLp hS g) x =
      zeroExtensionLp hS f x - zeroExtensionLp hS g x at hSub
    change zeroExtensionLp hS f x = zeroExtension f x at hfx
    change zeroExtensionLp hS g x = zeroExtension g x at hgx
    rw [hSub, hfx, hgx, hwx]
    by_cases hx : x ∈ S
    · rw [zeroExtension_mem f x hx, zeroExtension_mem g x hx, Set.indicator_of_mem hx,
        ← dist_eq_norm, Real.norm_of_nonneg dist_nonneg]
      exact BoundedContinuousFunction.dist_coe_le_dist (f := f) (g := g) (⟨x, hx⟩ : S)
    · rw [zeroExtension_notMem f x hx, zeroExtension_notMem g x hx,
        Set.indicator_of_notMem hx, sub_zero]
      simp only [norm_zero, le_refl]
  rw [dist_eq_norm]
  refine hLe.trans_eq ?_
  change ‖indicatorConstLp (μ := volume4) (2 : ℝ≥0∞) hS.measurableSet hS.measure_ne_top
    (dist f g)‖ = (c : ℝ) * dist f g
  rw [norm_indicatorConstLp (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top,
    Real.norm_of_nonneg dist_nonneg, mul_comm]
  rfl

run_cmd recordBoundary "SAME_L2_ZERO_EXTENSION_UNIFORMLY_CONTINUOUS_END"

theorem actual_four_coordinate_mollification_totally_bounded :
let C := EuclideanSpace ℂ (Fin 2 × Fin 2);
  let μ : Measure E4 := volume;
  let H := Lp C 2 μ;
  ∀ (k : E4 → ℝ) (T : E4 → H →ₗᵢ[ℝ] H),
    ContDiff ℝ ∞ k → tsupport k ⊆ Metric.closedBall (0 : E4) 1 →
    (∀ (z : E4) (u : H), (fun x : E4 => (T z u) x) =ᵐ[μ] (fun x : E4 => u (x - z))) →
    (∀ u : H, Continuous (fun z : E4 => T z u)) →
    ∀ (K : Set E4) (ε M : ℝ), IsCompact K → 0 < ε → 0 ≤ M →
    TotallyBounded { v : H | ∃ (u : E4 → C) (hu : MemLp u 2 μ),
      Function.support u ⊆ K ∧ ‖hu.toLp u‖ ≤ M ∧
      v = ∫ z : E4, k z • T (ε • z) (hu.toLp u) ∂μ } := by
  intro C μ H k T hk hkSupp hT hTCont K ε M hK hε hM
  let S : Set E4 := K + Metric.closedBall (0 : E4) ε
  have hS : IsCompact S := hK.add (isCompact_closedBall _ _)
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let N := M * (volume4.real K) ^ (1 / 2 : ℝ)
  let q := scaledKernel k ε
  have hqSmooth : ContDiff ℝ ∞ q :=
    contDiff_const.mul (hk.comp (ContDiff.const_smul ε⁻¹ contDiff_id))
  have hq : Continuous q := hqSmooth.continuous
  obtain ⟨B, L, hB0, hB, hL⟩ := scaled_kernel_bounds k ε hε hk hkSupp
  let A : Set (S →ᵇ Coordinates) :=
    {f | (∀ x : S, ‖f x‖ ≤ B * N) ∧
      ∀ x y : S, dist (f x) (f y) ≤ ((L : ℝ) * N) * dist x y}
  have hRange (f : S →ᵇ Coordinates) (x : S) (hf : f ∈ A) :
      f x ∈ Metric.closedBall (0 : Coordinates) (B * N) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hf.1 x
  have hEq : Equicontinuous ((↑) : A → S → Coordinates) := by
    apply UniformEquicontinuous.equicontinuous
    rw [Metric.uniformEquicontinuous_iff]
    intro r hr
    obtain ⟨δ, hδ, hSmall⟩ := exists_pos_mul_lt hr ((L : ℝ) * N)
    refine ⟨δ, hδ, ?_⟩
    intro x y hxy f
    have hN0 : 0 ≤ N := mul_nonneg hM (Real.rpow_nonneg (by positivity) _)
    exact (f.property.2 x y).trans_lt
      ((mul_le_mul_of_nonneg_left hxy.le (mul_nonneg L.coe_nonneg hN0)).trans_lt hSmall)
  have hAc := BoundedContinuousFunction.arzela_ascoli
    (Metric.closedBall (0 : Coordinates) (B * N)) (isCompact_closedBall _ _) A hRange hEq
  apply (hAc.totallyBounded.image (uniformContinuous_zeroExtensionLp hS)).subset
  rintro _ ⟨u, hu, huK, huNorm, rfl⟩
  let m := fun x : E4 => ∫ z : E4, k z • u (x - ε • z) ∂volume4
  obtain ⟨hmSmooth, _, hmSupport, hm, hRead⟩ :=
    S4FourCoordinateL2MollifierRepresentation.four_coordinate_mollification_has_smooth_compact_representative
      k T hk hkSupp hT hTCont K u hu ε hK huK hε
  obtain ⟨huInt, huL1⟩ := integrable_and_l1_bound K hK u hu huK M hM huNorm
  have hmRep : m = fun x : E4 => ∫ y : E4, q (x - y) • u y ∂volume4 :=
    funext (scaled_readout k u ε hε)
  obtain ⟨hmBound, hmLip⟩ := integral_value_and_distance q hq hB hL u huInt N huL1 hB0
  let f : S →ᵇ Coordinates := BoundedContinuousFunction.mkOfCompact
    ⟨fun x : S => m x, hmSmooth.continuous.comp continuous_subtype_val⟩
  have hf : f ∈ A := by
    constructor
    · intro x
      change ‖m x‖ ≤ B * N
      rw [hmRep]
      exact hmBound x
    · intro x y
      change dist (m x) (m y) ≤ ((L : ℝ) * N) * dist (x : E4) (y : E4)
      rw [hmRep]
      exact hmLip x y
  refine ⟨f, subset_closure hf, ?_⟩
  rw [← hRead]
  apply Lp.ext
  filter_upwards [(zeroExtension_memLp hS f).coeFn_toLp, hm.coeFn_toLp] with x hfx hmx
  change zeroExtensionLp hS f x = zeroExtension f x at hfx
  rw [hfx, hmx]
  by_cases hx : x ∈ S
  · exact zeroExtension_mem f x hx
  · rw [zeroExtension_notMem f x hx]
    symm
    apply notMem_support.mp
    intro hmem
    exact hx (hmSupport (subset_closure hmem))

run_cmd recordBoundary "EXACT_FIXED_SCALE_L2_TOTAL_BOUNDEDNESS_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4FourCoordinateL2MollificationCompactImages
