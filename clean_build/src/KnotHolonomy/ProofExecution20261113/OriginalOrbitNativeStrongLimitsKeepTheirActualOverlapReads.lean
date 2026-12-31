import KnotHolonomy.ProofExecution20261113.OriginalExhaustedCoulombOverlapKeepsItsActualWeakJet
import KnotHolonomy.ProofExecution20261113.OriginalExpandedOrbitOverlapLimitsKeepTheirActualDeckCocycle

noncomputable section
open Set Filter MeasureTheory
open scoped _root_.Topology ContDiff ENNReal BigOperators Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 18000000

namespace KnotHolonomy.ProofExecution20261113.OriginalOrbitNativeStrongLimitsKeepTheirActualOverlapReads

universe u v

open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V)
open OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions (DeckGroup actualFiniteDeckLift)
open OriginalExhaustedCoulombOverlapKeepsItsActualWeakJet (StrongLocalSix)
open OriginalRelativeGaugeKeepsItsActualOrthogonalJets (actualOrthogonalAffine rotatedNativeForm)
open OriginalExpandedOrbitOverlapLimitsKeepTheirActualDeckCocycle
  (OrbitIndex orbitStageChart orbitStageBack orbitStageOverlap)

def ExpectedActualStrongSixReadsKeepTheSameAffinePullback : Prop :=
  ∀ (E : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z : E4) (s scale : ℝ) (W U : Set E4) (σ : ℕ → ℕ)
    (f : ℕ → E4 → E) (F : E4 → E),
    let T := fun x : E4 => z + s • x
    0 < s → MapsTo T W U → Tendsto σ atTop atTop → StrongLocalSix U f F →
    StrongLocalSix W (fun n x => scale • f (σ n) (T x)) (fun x => scale • F (T x))

def ExpectedActualNativeFormStrongSixKeepsItsOwnOrthogonalGaugeRead : Prop :=
  ∀ (t : E4) (R : E4 ≃ₗᵢ[ℝ] E4) (τ : SU2)
    (W : Set E4) (a : ℕ → Fin 4 → E4 → V) (A : Fin 4 → E4 → V),
    (∀ i, StrongLocalSix W (fun n => a n i) (A i)) →
    ∀ i, StrongLocalSix ((actualOrthogonalAffine t R) ⁻¹' W)
      (fun n => rotatedNativeForm t R τ (a n) i) (rotatedNativeForm t R τ A i)

def ExpectedActualNativeStrongLimitsSupplyBothOrderedOrbitOverlapReads : Prop :=
  ∀ (ν ell : ℕ) [NeZero ν] (I : Type u)
    (O : DeckGroup ν → E4 ≃ₗᵢ[ℝ] E4) (c : I → E4) (r : I → ℝ)
    (a : ℕ → I → Fin 4 → E4 → V) (A : I → Fin 4 → E4 → V) (σ : ℕ → ℕ),
    let U := Metric.ball (0 : E4) (1 / 8)
    let τ := actualFiniteDeckLift ν ell
    let T := fun i j => orbitStageBack O c r j ∘ orbitStageChart O c r i
    let ar := fun n (i : OrbitIndex ν I) =>
      rotatedNativeForm 0 (O i.1).symm (τ i.1) (a (σ n) i.2)
    let Ar := fun i : OrbitIndex ν I =>
      rotatedNativeForm 0 (O i.1).symm (τ i.1) (A i.2)
    (∀ i, 0 < r i) → StrictMono σ →
    (∀ i k, StrongLocalSix U (fun n => a n i k) (A i k)) →
    ∀ i j k, let W := orbitStageOverlap O c r i j
      StrongLocalSix W (fun n => ar n i k) (Ar i k) ∧
      StrongLocalSix W (fun n x => (r i.2 / r j.2) • ar n j k (T i j x))
        (fun x => (r i.2 / r j.2) • Ar j k (T i j x))


open OriginalAffineCoulombChartsHaveTheirCommonPullbackOverlap
  (the_actual_affine_overlap_measure_has_its_fourth_power_factor
    the_actual_affine_charts_identify_their_common_point)
open OriginalRelativeGaugeKeepsItsActualOrthogonalJets
  (the_actual_orthogonal_affine_keeps_its_own_restricted_volume)
open OriginalOrthogonalPullbackKeepsItsActualWeakJets (rotationEntry)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualAd)

private theorem strongSix_pullback {E : Type v} [NormedAddCommGroup E]
    {W U : Set E4} {f : ℕ → E4 → E} {F : E4 → E}
    (T : E4 → E4) (hT : Continuous T) (hEmb : MeasurableEmbedding T)
    (hWU : MapsTo T W U) (m : ℝ≥0∞) (hm : m ≠ ⊤)
    (hMap : ∀ K : Set E4, IsCompact K →
      Measure.map T (volume.restrict K) = m • volume.restrict (T '' K))
    (hf : StrongLocalSix U f F) :
    StrongLocalSix W (fun n => f n ∘ T) (F ∘ T) := by
  intro K hK hKW
  let μ : Measure E4 := volume.restrict K
  let ν : Measure E4 := volume.restrict (T '' K)
  obtain ⟨hn, hF, hlim⟩ := hf (T '' K) (hK.image hT) ((hWU.mono_left hKW).image_subset)
  have hp : MeasurePreserving T μ (m • ν) := ⟨hEmb.measurable, hMap K hK⟩
  refine ⟨fun n => ((hn n).smul_measure hm).comp_measurePreserving hp,
    (hF.smul_measure hm).comp_measurePreserving hp, ?_⟩
  have hnorm (n : ℕ) :
      eLpNorm (fun x => f n (T x) - F (T x)) 6 μ =
        m ^ (1 / (6 : ℝ≥0∞)).toReal * eLpNorm (fun y => f n y - F y) 6 ν := by
    calc
      _ = eLpNorm (fun y => f n y - F y) 6 (Measure.map T μ) :=
        hEmb.eLpNorm_map_measure.symm
      _ = _ := by
        rw [hp.map_eq, eLpNorm_smul_measure_of_ne_zero_of_ne_top
          (by norm_num : (6 : ℝ≥0∞) ≠ 0) (by norm_num : (6 : ℝ≥0∞) ≠ ⊤), smul_eq_mul]
  have hmPow : m ^ (1 / (6 : ℝ≥0∞)).toReal ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hm
  change Tendsto (fun n => eLpNorm (fun x => f n (T x) - F (T x)) 6 μ) atTop (𝓝 0)
  simp only [hnorm]
  simpa only [mul_zero] using ENNReal.Tendsto.const_mul hlim (Or.inr hmPow)

private theorem strongSix_subseq {E : Type v} [NormedAddCommGroup E]
    {U : Set E4} {f : ℕ → E4 → E} {F : E4 → E} {σ : ℕ → ℕ}
    (hf : StrongLocalSix U f F) (hσ : Tendsto σ atTop atTop) :
    StrongLocalSix U (fun n => f (σ n)) F := by
  intro K hK hKU
  obtain ⟨hn, hF, hlim⟩ := hf K hK hKU
  exact ⟨fun n => hn (σ n), hF, hlim.comp hσ⟩

private theorem strongSix_smul {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E4} {f : ℕ → E4 → E} {F : E4 → E}
    (hf : StrongLocalSix U f F) (scale : ℝ) :
    StrongLocalSix U (fun n x => scale • f n x) (fun x => scale • F x) := by
  intro K hK hKU
  obtain ⟨hn, hF, hlim⟩ := hf K hK hKU
  refine ⟨fun n => (hn n).const_smul scale, hF.const_smul scale, ?_⟩
  have hnorm (n : ℕ) :
      eLpNorm (fun x => scale • f n x - scale • F x) 6 (volume.restrict K) =
        ‖scale‖ₑ * eLpNorm (fun x => f n x - F x) 6 (volume.restrict K) := by
    simp_rw [← smul_sub]
    exact eLpNorm_const_smul _ _ _ _
  simp only [hnorm]
  simpa only [mul_zero] using ENNReal.Tendsto.const_mul hlim (Or.inr enorm_ne_top)

theorem the_actual_strong_six_reads_keep_the_same_affine_pullback :
    ExpectedActualStrongSixReadsKeepTheSameAffinePullback.{v} := by
  intro E _ _ z s scale W U σ f F T hs hWU hσ hf
  have hT : Continuous T := by
    change Continuous (fun x : E4 => z + s • x)
    fun_prop
  have hEmb : MeasurableEmbedding T :=
    (the_actual_affine_overlap_measure_has_its_fourth_power_factor
      z s (∅ : Set E4) hs MeasurableSet.empty).1
  have hMap (K : Set E4) (hK : IsCompact K) :
      Measure.map T (volume.restrict K) =
        ENNReal.ofReal ((s ^ 4)⁻¹) • volume.restrict (T '' K) :=
    (the_actual_affine_overlap_measure_has_its_fourth_power_factor
      z s K hs hK.measurableSet).2.2.1
  exact strongSix_smul
    (strongSix_pullback T hT hEmb hWU _ ENNReal.ofReal_ne_top hMap (strongSix_subseq hf hσ))
    scale

private theorem strongSix_adjoint {U : Set E4} {f : ℕ → E4 → V} {F : E4 → V}
    (hf : StrongLocalSix U f F) (τ : SU2) :
    StrongLocalSix U (fun n x => actualAd τ (f n x)) (fun x => actualAd τ (F x)) := by
  intro K hK hKU
  let C := (actualAd τ).toContinuousLinearMap
  obtain ⟨hn, hF, hlim⟩ := hf K hK hKU
  refine ⟨fun n => C.comp_memLp' (hn n), C.comp_memLp' hF, ?_⟩
  have hnorm (n : ℕ) :
      eLpNorm (fun x => actualAd τ (f n x) - actualAd τ (F x)) 6 (volume.restrict K) =
        eLpNorm (fun x => f n x - F x) 6 (volume.restrict K) := by
    have hdiff : MemLp (fun x => f n x - F x) 6 (volume.restrict K) := (hn n).sub hF
    simp_rw [← (actualAd τ).map_sub]
    exact eLpNorm_congr_norm_ae (C.comp_memLp' hdiff).aestronglyMeasurable
      hdiff.aestronglyMeasurable
      (.of_forall fun x => (actualAd τ).norm_map (f n x - F x))
  simpa only [hnorm] using hlim

private theorem strongSix_sum {ι : Type*} {E : Type v} [NormedAddCommGroup E]
    {U : Set E4} {f : ℕ → ι → E4 → E} {F : ι → E4 → E} (s : Finset ι)
    (hf : ∀ j ∈ s, StrongLocalSix U (fun n => f n j) (F j)) :
    StrongLocalSix U (fun n x => ∑ j ∈ s, f n j x) (fun x => ∑ j ∈ s, F j x) := by
  intro K hK hKU
  let μ : Measure E4 := volume.restrict K
  have hRows (j : ι) (hj : j ∈ s) := hf j hj K hK hKU
  refine ⟨fun n => memLp_finsetSum s (fun j hj => (hRows j hj).1 n),
    memLp_finsetSum s (fun j hj => (hRows j hj).2.1), ?_⟩
  have hlim : Tendsto (fun n => ∑ j ∈ s, eLpNorm (fun x => f n j x - F j x) 6 μ)
      atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum (s := s) (fun j hj => (hRows j hj).2.2)
  change Tendsto
    (fun n => eLpNorm (fun x => (∑ j ∈ s, f n j x) - ∑ j ∈ s, F j x) 6 μ) atTop (𝓝 0)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => bot_le)
  intro n
  simp_rw [← Finset.sum_sub_distrib]
  have hsum : (∑ j ∈ s, fun x => f n j x - F j x) =
      (fun x => ∑ j ∈ s, (f n j x - F j x)) := by
    funext x
    exact Finset.sum_apply x s _
  rw [← hsum]
  exact eLpNorm_sum_le (μ := μ) (by norm_num : (1 : ℝ≥0∞) ≤ 6)

theorem the_actual_native_form_strong_six_keeps_its_own_orthogonal_gauge_read :
    ExpectedActualNativeFormStrongSixKeepsItsOwnOrthogonalGaugeRead := by
  intro t R τ W a A ha i
  let T := actualOrthogonalAffine t R
  have hT : Continuous T := continuous_const.add R.continuous
  obtain ⟨hEmb, hVol, _⟩ := the_actual_orthogonal_affine_keeps_its_own_restricted_volume
    t R (∅ : Set E4) MeasurableSet.empty
  change MeasurableEmbedding T at hEmb
  change MeasurePreserving T volume volume at hVol
  have hMap (K : Set E4) (_hK : IsCompact K) :
      Measure.map T (volume.restrict K) = (1 : ℝ≥0∞) • volume.restrict (T '' K) := by
    have hInv : T ⁻¹' (T '' K) = K := Set.preimage_image_eq K hEmb.injective
    have hEq := (hVol.restrict_preimage_emb hEmb (T '' K)).map_eq
    change Measure.map T (volume.restrict (T ⁻¹' (T '' K))) = volume.restrict (T '' K) at hEq
    rw [hInv] at hEq
    simpa only [one_smul] using hEq
  have hRow (j : Fin 4) : StrongLocalSix (T ⁻¹' W)
      (fun n x => rotationEntry R j i • actualAd τ (a n j (T x)))
      (fun x => rotationEntry R j i • actualAd τ (A j (T x))) :=
    strongSix_smul
      (strongSix_adjoint
        (strongSix_pullback T hT hEmb (fun _ hx => hx) 1 (by norm_num) hMap (ha j)) τ)
      (rotationEntry R j i)
  exact strongSix_sum Finset.univ (fun j _ => hRow j)

theorem the_actual_native_strong_limits_supply_both_ordered_orbit_overlap_reads :
    ExpectedActualNativeStrongLimitsSupplyBothOrderedOrbitOverlapReads.{u} := by
  intro ν ell _ I O c r a A σ U τ T ar Ar hr hσ ha i j k W
  have hRot (l : OrbitIndex ν I) (b : Fin 4) :
      StrongLocalSix U
        (fun n => rotatedNativeForm 0 (O l.1).symm (τ l.1) (a n l.2) b) (Ar l b) := by
    have hBall : (actualOrthogonalAffine 0 (O l.1).symm) ⁻¹' U = U := by
      ext x
      simp [U, actualOrthogonalAffine, Metric.mem_ball, dist_zero_right]
    simpa only [hBall] using
      the_actual_native_form_strong_six_keeps_its_own_orthogonal_gauge_read
        0 (O l.1).symm (τ l.1) U (fun n => a n l.2) (A l.2) (ha l.2) b
  have hMaps : MapsTo (T i j) W U := fun _ hx => hx.2
  have hTrans : T i j = fun x => (r j.2)⁻¹ • (O i.1 (c i.2) - O j.1 (c j.2)) +
      (r i.2 / r j.2) • x := by
    funext x
    exact ((the_actual_affine_charts_identify_their_common_point
      (O i.1 (c i.2)) (O j.1 (c j.2)) (r i.2) (r j.2) (hr i.2) (hr j.2)).2.2.1 x).2
  refine ⟨fun K hK hKW => strongSix_subseq (hRot i k) hσ.tendsto_atTop K hK
    (fun x hx => (hKW hx).1), ?_⟩
  rw [hTrans] at hMaps ⊢
  exact the_actual_strong_six_reads_keep_the_same_affine_pullback V
    ((r j.2)⁻¹ • (O i.1 (c i.2) - O j.1 (c j.2))) (r i.2 / r j.2) (r i.2 / r j.2)
    W U σ (fun n => rotatedNativeForm 0 (O j.1).symm (τ j.1) (a n j.2) k) (Ar j k)
    (div_pos (hr i.2) (hr j.2)) hMaps hσ.tendsto_atTop (hRot j k)

end KnotHolonomy.ProofExecution20261113.OriginalOrbitNativeStrongLimitsKeepTheirActualOverlapReads
