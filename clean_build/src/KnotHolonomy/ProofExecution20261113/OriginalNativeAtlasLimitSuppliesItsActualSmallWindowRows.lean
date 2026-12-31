import KnotHolonomy.ProofExecution20261113.OriginalFiniteCoulombAtlasHasItsCommonNativeLimit
import KnotHolonomy.ProofExecution20261113.OriginalExhaustedCoulombOverlapKeepsItsActualWeakJet

noncomputable section
open Set Filter MeasureTheory
open scoped _root_.Topology ContDiff ENNReal BigOperators InnerProductSpace
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 18000000

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeAtlasLimitSuppliesItsActualSmallWindowRows

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet)
open OriginalStrongColorLimitRecoversItsActualNativeConnection (recoverNativeColorValue)
open OriginalFiniteCoulombAtlasHasItsCommonNativeLimit
  (NativeCoulombStage NativeCoulombLimit NativeCoulombLimitOf)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open OriginalExhaustedCoulombOverlapKeepsItsActualWeakJet (StrongLocalSix)

def nativeLimitValue {K : Set E4} {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V)
    (L : NativeCoulombLimit K m) (i : Fin 4) : E4 → V :=
  fun x => recoverNativeColorValue b (fun c y =>
    @dite ℝ (y ∈ K) (Classical.propDecidable (y ∈ K)) (fun hy => L.value c i ⟨y, hy⟩) (fun _ => 0)) x

def nativeLimitOrderedJet {K : Set E4} {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V)
    (L : NativeCoulombLimit K m) (l i : Fin 4) : E4 → V :=
  fun x => recoverNativeColorValue b (fun c y => L.jet c l i y) x

def actualStageNativeValue {X : Submodule ℝ (Jet 2)} (s : ℕ → NativeCoulombStage X)
    (n : ℕ) (i : Fin 4) : E4 → V :=
  fun x => ((s n).a i).val.1 x

def ExpectedActualAtlasLimitHasTheSameNativeStrongSixRead : Prop :=
  ∀ (K O P W : Set E4) (m : ℕ) (b : OrthonormalBasis (Fin m) ℝ V)
    (X : Submodule ℝ (Jet 2)) (s : ℕ → NativeCoulombStage X) (L : NativeCoulombLimit K m),
    let μW := (volume : Measure E4).restrict W
    let A := nativeLimitValue b L
    let a := actualStageNativeValue s
    IsCompact K → MeasurableSet W → W ⊆ K → NativeCoulombLimitOf O P b s L →
    (∀ i, ContinuousOn (A i) W ∧ MemLp (A i) ⊤ μW ∧
      StrongLocalSix W (fun n => a n i) (A i)) ∧
    ∃ C : ℝ, 0 ≤ C ∧ (∀ i x, x ∈ W → ‖A i x‖ ≤ C) ∧
      ∀ n i, ∀ᵐ x ∂μW, ‖a n i x‖ ≤ C

def ExpectedActualAtlasLimitKeepsTheSameWeakOrderedRowsOnItsWindow : Prop :=
  ∀ (K O P W : Set E4) (m : ℕ) (b : OrthonormalBasis (Fin m) ℝ V)
    (X : Submodule ℝ (Jet 2)) (s : ℕ → NativeCoulombStage X) (L : NativeCoulombLimit K m),
    let A := nativeLimitValue b L
    let J := nativeLimitOrderedJet b L
    let μW := (volume : Measure E4).restrict W
    IsCompact K → IsOpen W → W ⊆ O → O ⊆ K → NativeCoulombLimitOf O P b s L →
    OriginalNativeAffineWeakRows W W A J ∧ (∀ l i, MemLp (J l i) 6 μW) ∧
    ∀ᵐ x ∂μW, (∑ i : Fin 4, J i i x) = 0


open scoped BoundedContinuousFunction

open OriginalCoulombGraphKeepsItsActualPhysicalColorJets
  (colorRead the_same_actual_color_reads_preserve_the_original_adjoint_values)

set_option Elab.async false

/-- Reconstruct a bounded continuous coordinate family on its original compact set. -/
private def nativeColorRep {K : Set E4} {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V)
    (r : Fin m → (K →ᵇ ℝ)) : E4 → V :=
  recoverNativeColorValue b (fun c x =>
    @dite ℝ (x ∈ K) (Classical.propDecidable (x ∈ K)) (fun hx => r c ⟨x, hx⟩) (fun _ => 0))

private theorem nativeColorRep_continuousOn {K : Set E4} {m : ℕ}
    (b : OrthonormalBasis (Fin m) ℝ V) (r : Fin m → (K →ᵇ ℝ)) :
    ContinuousOn (nativeColorRep b r) K := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h : Continuous (fun x : K => ∑ c : Fin m, r c x • b c) :=
    continuous_finsetSum _ fun c _ => (r c).continuous.smul continuous_const
  refine h.congr fun x => ?_
  simp only [Set.domRestrict_apply, nativeColorRep, recoverNativeColorValue, dite_eq_left x.property]

private theorem nativeColorRep_norm_le {K : Set E4} {m : ℕ}
    (b : OrthonormalBasis (Fin m) ℝ V) (r : Fin m → (K →ᵇ ℝ)) {x : E4} (hx : x ∈ K) :
    ‖nativeColorRep b r x‖ ≤ ∑ c : Fin m, ‖r c‖ := by
  simp only [nativeColorRep, recoverNativeColorValue, dite_eq_left hx]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
  simpa only [norm_smul, b.norm_eq_one, mul_one] using (r c).norm_coe_le_norm ⟨x, hx⟩

private theorem nativeColorRep_sub {K : Set E4} {m : ℕ}
    (b : OrthonormalBasis (Fin m) ℝ V) (r q : Fin m → (K →ᵇ ℝ)) {x : E4} (hx : x ∈ K) :
    nativeColorRep b r x - nativeColorRep b q x = nativeColorRep b (fun c => r c - q c) x := by
  simp only [nativeColorRep, recoverNativeColorValue, dite_eq_left hx,
    BoundedContinuousFunction.sub_apply, sub_smul, Finset.sum_sub_distrib]

private theorem actualStageNativeValue_ae_eq {K O P : Set E4} {m : ℕ}
    (b : OrthonormalBasis (Fin m) ℝ V) {X : Submodule ℝ (Jet 2)}
    (s : ℕ → NativeCoulombStage X) (L : NativeCoulombLimit K m) (hK : MeasurableSet K)
    (hL : NativeCoulombLimitOf O P b s L) (n : ℕ) (i : Fin 4) :
    actualStageNativeValue s n i =ᵐ[(volume : Measure E4).restrict K]
      nativeColorRep b (fun c => L.reps n c i) := by
  have hEq : ∀ᵐ x ∂((volume : Measure E4).restrict K), ∀ c : Fin m, ∀ hx : x ∈ K,
      L.reps n c i ⟨x, hx⟩ = colorRead b c (actualStageNativeValue s n i x) :=
    Filter.eventually_all.mpr fun c => hL.1 n c i
  filter_upwards [ae_restrict_mem hK, hEq] with x hx hEqx
  simp only [nativeColorRep, recoverNativeColorValue, dite_eq_left hx, fun c => hEqx c hx]
  exact ((the_same_actual_color_reads_preserve_the_original_adjoint_values m b).2.1 _).symm

private theorem nativeColorRep_common_bound {K : Set E4} {m : ℕ}
    (r : ℕ → Fin m → Fin 4 → (K →ᵇ ℝ)) (q : Fin m → Fin 4 → (K →ᵇ ℝ))
    (hq : ∀ c i, Tendsto (fun n => r n c i) atTop (𝓝 (q c i))) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ i, (∑ c : Fin m, ‖q c i‖) ≤ C) ∧
      ∀ n i, (∑ c : Fin m, ‖r n c i‖) ≤ C := by
  have hSlot (c : Fin m) (i : Fin 4) :
      ∃ B : ℝ, ‖q c i‖ ≤ B ∧ ∀ n, ‖r n c i‖ ≤ B := by
    obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp
      (Metric.isBounded_range_of_tendsto _ (hq c i))
    exact ⟨max ‖q c i‖ B, le_max_left _ _,
      fun n => (hB _ ⟨n, rfl⟩).trans (le_max_right _ _)⟩
  choose B hQ hR using hSlot
  let C : ℝ := ∑ i : Fin 4, ∑ c : Fin m, B c i
  have hB (c : Fin m) (i : Fin 4) : 0 ≤ B c i := (norm_nonneg _).trans (hQ c i)
  have hSum (i : Fin 4) : (∑ c : Fin m, B c i) ≤ C :=
    Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun c _ => hB c j) (Finset.mem_univ i)
  refine ⟨C, Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun c _ => hB c i, ?_, ?_⟩
  · intro i
    exact (Finset.sum_le_sum fun c _ => hQ c i).trans (hSum i)
  · intro n i
    exact (Finset.sum_le_sum fun c _ => hR c i n).trans (hSum i)

theorem the_same_actual_atlas_limit_has_its_native_strong_six_read :
    ExpectedActualAtlasLimitHasTheSameNativeStrongSixRead := by
  intro K O P W m b X s L μW A a hK hW hWK hL
  have hT := hL.2.1
  obtain ⟨C, hC, hLimitBound, hStageBound⟩ := nativeColorRep_common_bound L.reps L.value hT
  have hVal (i : Fin 4) : A i = nativeColorRep b (fun c => L.value c i) := rfl
  have hCont (i : Fin 4) : ContinuousOn (A i) W :=
    ((hVal i).symm ▸ nativeColorRep_continuousOn b (fun c => L.value c i)).mono hWK
  have hPt (i : Fin 4) (x : E4) (hx : x ∈ W) : ‖A i x‖ ≤ C := by
    rw [hVal i]
    exact (nativeColorRep_norm_le b _ (hWK hx)).trans (hLimitBound i)
  have hAE (n : ℕ) (i : Fin 4) := actualStageNativeValue_ae_eq b s L hK.measurableSet hL n i
  have hStageW (n : ℕ) (i : Fin 4) : ∀ᵐ x ∂μW, ‖a n i x‖ ≤ C := by
    filter_upwards [ae_restrict_mem hW, ae_mono (Measure.restrict_mono hWK le_rfl) (hAE n i)]
      with x hx heq
    rw [show a n i x = _ from heq]
    exact (nativeColorRep_norm_le b _ (hWK hx)).trans (hStageBound n i)
  have hTop (i : Fin 4) : MemLp (A i) ⊤ μW :=
    memLp_top_of_bound ((hCont i).aestronglyMeasurable hW) C
      ((ae_restrict_mem hW).mono (hPt i))
  refine ⟨fun i => ⟨hCont i, hTop i, ?_⟩, ⟨C, hC, hPt, hStageW⟩⟩
  intro S hS hSW
  let μS := (volume : Measure E4).restrict S
  have hSK : S ⊆ K := hSW.trans hWK
  let _ : IsFiniteMeasure μS := isFiniteMeasure_restrict.mpr (hS.measure_lt_top (μ := volume)).ne
  have hLimitSix : MemLp (A i) 6 μS :=
    ((hTop i).mono_measure (Measure.restrict_mono hSW le_rfl)).mono_exponent le_top
  have hStageSix (n : ℕ) : MemLp (a n i) 6 μS := by
    have hRep : ContinuousOn (nativeColorRep b (fun c => L.reps n c i)) S :=
      (nativeColorRep_continuousOn b _).mono hSK
    have hRepAE : a n i =ᵐ[μS] nativeColorRep b (fun c => L.reps n c i) :=
      ae_mono (Measure.restrict_mono hSK le_rfl) (hAE n i)
    have hStageMeas : AEStronglyMeasurable (a n i) μS :=
      (hRep.aestronglyMeasurable hS.measurableSet).congr hRepAE.symm
    have hBound : ∀ᵐ x ∂μS, ‖a n i x‖ ≤ C :=
      ae_mono (Measure.restrict_mono hSW le_rfl) (hStageW n i)
    exact (memLp_top_of_bound hStageMeas C hBound).mono_exponent le_top
  refine ⟨hStageSix, hLimitSix, ?_⟩
  let err (n : ℕ) : ℝ := ∑ c : Fin m, ‖L.reps n c i - L.value c i‖
  have hErr : Tendsto err atTop (𝓝 0) := by
    have hSlot (c : Fin m) : Tendsto (fun n => ‖L.reps n c i - L.value c i‖) atTop (𝓝 0) := by
      simpa only [sub_self, norm_zero] using ((hT c i).sub (tendsto_const_nhds (x := L.value c i))).norm
    simpa only [Finset.sum_const_zero] using (tendsto_finsetSum Finset.univ fun c _ => hSlot c)
  let D : ℝ≥0∞ := μS univ ^ (6 : ℝ≥0∞).toReal⁻¹
  have hD : D ≠ ⊤ := by
    dsimp [D]
    exact ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _)
  have hUpper : Tendsto (fun n => D * ENNReal.ofReal (err n)) atTop (𝓝 0) := by
    have hOfReal : Tendsto (fun n => ENNReal.ofReal (err n)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        ((ENNReal.continuous_ofReal.tendsto 0).comp hErr)
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hOfReal (a := D) (Or.inr hD)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUpper (fun _ => bot_le) ?_
  intro n
  apply eLpNorm_le_of_ae_bound ((hStageSix n).sub hLimitSix).aestronglyMeasurable
  filter_upwards [ae_restrict_mem hS.measurableSet,
    ae_mono (Measure.restrict_mono hSK le_rfl) (hAE n i)] with x hx heq
  change ‖a n i x - A i x‖ ≤ err n
  rw [show a n i x = _ from heq, hVal i, nativeColorRep_sub b _ _ (hSK hx)]
  exact nativeColorRep_norm_le b _ (hSK hx)

private theorem restrict_supported_native_test {K W : Set E4} (hK : MeasurableSet K)
    (hWK : W ⊆ K) {φ : E4 → ℝ} (hφ : tsupport φ ⊆ W) (f : E4 → V) :
    (∫ x in K, φ x • f x) = ∫ x in W, φ x • f x := by
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hK hWK
  intro x hx
  have hz : φ x = 0 := Function.notMem_support.mp fun h => hx.2 (hφ (subset_tsupport _ h))
  simp only [hz, zero_smul]

theorem the_same_actual_atlas_limit_keeps_its_weak_ordered_rows_on_its_window :
    ExpectedActualAtlasLimitKeepsTheSameWeakOrderedRowsOnItsWindow := by
  intro K O P W m b X s L A J μW hK hW hWO hOK hL
  have hWK := hWO.trans hOK
  have hRestrict : μW ≤ (volume : Measure E4).restrict K := Measure.restrict_mono hWK le_rfl
  have hOldRows : OriginalNativeAffineWeakRows K O A J := hL.2.2.2.1
  have hSix (l i : Fin 4) : MemLp (J l i) 6 μW := by
    change MemLp (recoverNativeColorValue b (fun c x => L.jet c l i x)) 6 μW
    unfold recoverNativeColorValue
    refine memLp_finsetSum Finset.univ fun c _ => ?_
    exact ((ContinuousLinearMap.id ℝ ℝ).smulRight (b c)).comp_memLp'
      ((hL.2.2.1 c l i).mono_measure hRestrict)
  refine ⟨⟨fun i => (hOldRows.1 i).mono_measure hRestrict,
    fun l i => (hOldRows.2.1 l i).mono_measure hRestrict, ?_⟩,
    hSix, ae_mono (Measure.restrict_mono hWO le_rfl) hL.2.2.2.2.1⟩
  intro φ hφ hCompact hSupport l i
  let ψ : E4 → ℝ := fun x => fderiv ℝ φ x (S4StereographicMetric.basis l)
  have hψ : tsupport ψ ⊆ W :=
    (tsupport_fderiv_apply_subset ℝ (S4StereographicMetric.basis l)).trans hSupport
  change (∫ x in W, φ x • J l i x) = -(∫ x in W, ψ x • A i x)
  rw [← restrict_supported_native_test hK.measurableSet hWK hSupport (J l i),
    ← restrict_supported_native_test hK.measurableSet hWK hψ (A i)]
  exact hOldRows.2.2 φ hφ hCompact (hSupport.trans hWO) l i


end KnotHolonomy.ProofExecution20261113.OriginalNativeAtlasLimitSuppliesItsActualSmallWindowRows
