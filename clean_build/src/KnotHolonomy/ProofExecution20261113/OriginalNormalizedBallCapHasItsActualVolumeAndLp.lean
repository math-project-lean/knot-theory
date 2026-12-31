import KnotHolonomy.ProofExecution20261113.OriginalNormalizedBallCapHasItsActualInverseAndPasting
import KnotHolonomy.ProofExecution20261113.OriginalNormalizedBallCapCarriesItsActualCovectorCurl
import KnotHolonomy.ProofExecution20261113.OriginalNormalZeroHalfSpaceHasItsActualP3DivCurl

noncomputable section

open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal ContDiff

set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalNormalizedBallCapHasItsActualVolumeAndLp

open OriginalNormalZeroHalfSpaceJetsHaveTheirActualReflection (E E3 half)
open OriginalNormalZeroBallJetsHaveTheirActualFlatCapRows (E4 V)
open OriginalUnitBallHasItsActualInteriorAndCapPartition (Cap)
open OriginalBallCapHasItsActualNormalizedMetricAtTheBoundary (normalizedCollar actualPullbackVolume)
open OriginalNormalizedBallCapHasItsActualInverseAndPasting (normalizedReturn chartDomain)

open OriginalNormalZeroHalfSpaceJetsHaveTheirActualReflection (flatBasis)
open OriginalNormalZeroBallJetsHaveTheirActualFlatCapRows (flatCollar)
open OriginalUnitBallCapHasItsActualPaddedReturn (uncollar physicalCap)
open OriginalUnitBallHasItsActualInteriorAndCapPartition (radial)
open OriginalBallCapHasItsActualNormalizedMetricAtTheBoundary (normalizeTangent)
open OriginalNormalizedBallCapCarriesItsActualCovectorCurl
  (flatDir jacobian the_same_coordinate_jacobian_gives_the_actual_gram_and_density)

open private splitCoordinates from
  KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3SphereCapsHaveTheirActualAreaAndVolume

open private collar_continuous from
  KnotHolonomy.ProofExecution20261113.OriginalNormalZeroBallJetsHaveTheirActualFlatCapRows

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 150000

private theorem collar_measurable (cap : Cap) (z : E3) (A : E3 ≃L[ℝ] E3) :
    Measurable (normalizedCollar cap z A) := by
  have h : Continuous (normalizeTangent z A) :=
    continuous_fst.prodMk (continuous_const.add (A.continuous.comp continuous_snd))
  exact ((collar_continuous cap.1 cap.2).comp h).measurable

private theorem return_measurable (cap : Cap) (z : E3) (A : E3 ≃L[ℝ] E3) :
    Measurable (normalizedReturn cap z A) := by
  have hNorm : Measurable (fun x : E4 => ‖x‖) := continuous_norm.measurable
  have hRadial : Measurable radial := hNorm.inv.smul measurable_id
  have hProj : Measurable (fun x : E4 => (splitCoordinates cap.1 x).2) :=
    (splitCoordinates cap.1).measurable.snd
  have hSecond : Measurable (fun x : E4 => (uncollar cap.1 x).2) := hProj.comp hRadial
  exact (measurable_const.sub hNorm).prodMk (A.symm.continuous.measurable.comp (hSecond.sub_const z))

private theorem determinant_read (L : E4 ≃L[ℝ] E)
    (hL : ∀ j, L (S4StereographicMetric.basis j) = flatBasis j)
    (F : E → E4) (q : E) :
    ((fderiv ℝ F q).comp L.toContinuousLinearMap).det = (jacobian F q).det := by
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let D := (fderiv ℝ F q).comp L.toContinuousLinearMap
  have hMatrix : LinearMap.toMatrix b b D.toLinearMap = jacobian F q := by
    ext k i
    rw [LinearMap.toMatrix_apply]
    change (fderiv ℝ F q (L (b i))) k = (fderiv ℝ F q (flatBasis i)) k
    have hb : b i = S4StereographicMetric.basis i := EuclideanSpace.basisFun_apply (Fin 4) ℝ i
    rw [hb, hL]
  change LinearMap.det D.toLinearMap = _
  rw [← LinearMap.det_toMatrix b, hMatrix]

private theorem determinant_positive (L : E4 ≃L[ℝ] E) {F : E → E4} {R : E4 → E}
    (hL : ∀ j, L (S4StereographicMetric.basis j) = flatBasis j) (q : E)
    (h : (fderiv ℝ R (F q)).comp (fderiv ℝ F q) = ContinuousLinearMap.id ℝ E) :
    0 < actualPullbackVolume F q := by
  let D := (fderiv ℝ F q).comp L.toContinuousLinearMap
  let K := L.symm.toContinuousLinearMap.comp (fderiv ℝ R (F q))
  have hKD : K.comp D = ContinuousLinearMap.id ℝ E4 := by
    ext1 x
    have hx := congrArg (fun f : E →L[ℝ] E => f (L x)) h
    change fderiv ℝ R (F q) (fderiv ℝ F q (L x)) = L x at hx
    change L.symm (fderiv ℝ R (F q) (fderiv ℝ F q (L x))) = x
    rw [hx, L.symm_apply_apply]
  have hdet : LinearMap.det K.toLinearMap * LinearMap.det D.toLinearMap = 1 := by
    rw [← LinearMap.det_comp]
    have h := congrArg (fun f : E4 →L[ℝ] E4 => f.det) hKD
    change LinearMap.det (K.toLinearMap.comp D.toLinearMap) = LinearMap.det LinearMap.id at h
    rwa [LinearMap.det_id] at h
  have hNonzero : D.det ≠ 0 := by
    intro hz
    change LinearMap.det D.toLinearMap = 0 at hz
    rw [hz, mul_zero] at hdet
    exact zero_ne_one hdet
  rw [(the_same_coordinate_jacobian_gives_the_actual_gram_and_density F q).2.1,
    ← determinant_read L hL F q]
  exact abs_pos.mpr hNonzero

private theorem push_density (L : E4 ≃L[ℝ] E)
    (hL : MeasurePreserving L (volume : Measure E4) (volume : Measure E))
    {S : Set E} (hS : MeasurableSet S) (w : E → ℝ≥0∞) :
    Measure.map L (((volume : Measure E4).restrict (L ⁻¹' S)).withDensity (w ∘ L)) =
      ((volume : Measure E).restrict S).withDensity w := by
  apply Measure.ext
  intro B hB
  rw [Measure.map_apply hL.measurable hB, withDensity_apply _ (hB.preimage hL.measurable),
    withDensity_apply _ hB]
  exact (hL.restrict_preimage hS).setLIntegral_comp_preimage_emb
    L.toHomeomorph.measurableEmbedding w B




theorem the_same_normalized_ball_cap_has_its_actual_bidirectional_volume_transport :
  ∀ (cap : Cap) (z : E3) (A : E3 ≃L[ℝ] E3) (U : Set E),
    IsOpen U → U ⊆ chartDomain z A →
    let F := normalizedCollar cap z A
    let R := normalizedReturn cap z A
    let S := U ∩ half
    let ν := (volume : Measure E).restrict S
    let μ := (volume : Measure E4).restrict ((F '' U) ∩ Metric.ball (0 : E4) 1)
    let w := fun q => ENNReal.ofReal (actualPullbackVolume F q)
    F '' S = (F '' U) ∩ Metric.ball (0 : E4) 1 ∧
    (∀ q ∈ U, 0 < actualPullbackVolume F q) ∧
    MeasurePreserving F (ν.withDensity w) μ ∧ MeasurePreserving R μ (ν.withDensity w) := by
  intro cap z A U hU hSub
  let F := normalizedCollar cap z A
  let R := normalizedReturn cap z A
  let S := U ∩ half
  let ν := (volume : Measure E).restrict S
  let μ := (volume : Measure E4).restrict ((F '' U) ∩ Metric.ball (0 : E4) 1)
  let w := fun q => ENNReal.ofReal (actualPullbackVolume F q)
  obtain ⟨hChart, _, hSmooth, _, _, _, hRF, _, _, _, hDRF, _⟩ :=
    KnotHolonomy.ProofExecution20261113.OriginalNormalizedBallCapHasItsActualInverseAndPasting.the_same_normalized_ball_cap_has_its_two_smooth_inverse_rows cap z A
  obtain ⟨_, _, hBij, hImage, _⟩ := KnotHolonomy.ProofExecution20261113.OriginalNormalizedBallCapHasItsActualInverseAndPasting.the_actual_restricted_normalized_cap_keeps_its_open_image_and_compact_return cap z A U hU hSub
  obtain ⟨L, _, hL, hBasis⟩ :=
    OriginalNormalZeroHalfSpaceHasItsActualP3DivCurl.the_actual_flat_read_preserves_its_measure_and_ordered_basis
  have hF : Measurable F := collar_measurable cap z A
  have hR : Measurable R := return_measurable cap z A
  have hS : MeasurableSet S := hU.measurableSet.inter (isOpen_lt continuous_const continuous_fst).measurableSet
  let P := L ⁻¹' S
  let d (x : E4) := (fderiv ℝ F (L x)).comp L.toContinuousLinearMap
  have hP : MeasurableSet P := hS.preimage hL.measurable
  have hDeriv (x : E4) (hx : x ∈ P) : HasFDerivWithinAt (F ∘ L) (d x) P x := by
    have hAt : DifferentiableAt ℝ F (L x) :=
      (hSmooth.contDiffAt (hChart.mem_nhds (hSub hx.1))).differentiableAt (by simp)
    exact (hAt.hasFDerivAt.comp x L.toContinuousLinearMap.hasFDerivAt).hasFDerivWithinAt
  have hInj : InjOn (F ∘ L) P := by
    intro x hx y hy hxy
    exact L.injective (hBij.injOn hx.1 hy.1 hxy)
  have hJac := map_withDensity_abs_det_fderiv_eq_addHaar (volume : Measure E4)
    hP.nullMeasurableSet hDeriv hInj
  have hDensity : (fun x : E4 => ENNReal.ofReal |(d x).det|) =ᵐ[(volume : Measure E4).restrict P] w ∘ L := by
    filter_upwards [ae_restrict_mem hP] with x _
    change ENNReal.ofReal |(d x).det| = ENNReal.ofReal (actualPullbackVolume F (L x))
    rw [show (d x).det = (jacobian F (L x)).det from determinant_read L hBasis F (L x),
      (the_same_coordinate_jacobian_gives_the_actual_gram_and_density F (L x)).2.1]
  have hImageP : (F ∘ L) '' P = F '' S := by
    change (fun x : E4 => F (L x)) '' (L ⁻¹' S) = F '' S
    rw [← image_image F (fun x : E4 => L x), L.surjective.image_preimage]
  have hMapF : Measure.map F (ν.withDensity w) = μ := by
    rw [withDensity_congr_ae hDensity, hImageP, hImage, ← Measure.map_map hF hL.measurable,
      push_density L hL hS w] at hJac
    exact hJac
  have hCompose : (R ∘ F) =ᵐ[ν.withDensity w] id := by
    apply (withDensity_absolutelyContinuous ν w).ae_eq
    filter_upwards [ae_restrict_mem hS] with q hq
    exact hRF (hSub hq.1)
  have hMapR : Measure.map R μ = ν.withDensity w := by
    rw [← hMapF, Measure.map_map hR hF, Measure.map_congr hCompose, Measure.map_id]
  exact ⟨hImage, fun q hq => determinant_positive L hBasis q (hDRF q (hSub hq)),
    ⟨hF,hMapF⟩, ⟨hR,hMapR⟩⟩

private theorem bounded_lp_pull {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {m : Measure X} {n : Measure Y} {f : X → Y}
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p = 2 ∨ p = 3)
    (hf : Measurable f) (hdom : Measure.map f m ≤ (2 : ℝ≥0∞) • n) :
    ∃ P : Lp V p n →L[ℝ] Lp V p m,
      (∀ u, (fun x => P u x) =ᵐ[m] fun x => u (f x)) ∧
      (∀ u, ‖P u‖ ≤ 2 * ‖u‖) := by
  have h2 : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hmp : MeasurePreserving f m (Measure.map f m) := ⟨hf, rfl⟩
  let I : Lp V p n →L[ℝ] Lp V p (Measure.map f m) := Lp.LpToLpOfMeasureLeSMul h2 hdom
  let Q := Lp.compMeasurePreservingₗᵢ ℝ f hmp (E := V) (p := p)
  refine ⟨Q.toContinuousLinearMap.comp I, ?_, ?_⟩
  · intro u
    exact (Lp.coeFn_compMeasurePreserving (I u) hmp).trans
      (hmp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_LpToLpOfMeasureLeSMul h2 hdom u))
  · intro u
    have hPow : (1 / p).toReal ≤ 1 := by
      rcases hp with rfl | rfl <;> norm_num [ENNReal.toReal_div]
    have hPower := Real.rpow_le_self_of_one_le (by norm_num : (1 : ℝ) ≤ 2) hPow
    change ‖Q (I u)‖ ≤ 2 * ‖u‖
    rw [Q.norm_map]
    have hBound : eLpNorm (I u) p (Measure.map f m) ≤
        (2 : ℝ≥0∞) ^ (1 / p).toReal * eLpNorm u p n := by
      rw [eLpNorm_congr_ae (Lp.coeFn_LpToLpOfMeasureLeSMul h2 hdom u)]
      exact eLpNorm_le_of_measure_le_smul hdom
    have hFinite : (2 : ℝ≥0∞) ^ (1 / p).toReal * eLpNorm u p n ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg h2)
        (Lp.memLp u).eLpNorm_ne_top
    have hReal := ENNReal.toReal_mono hFinite hBound
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofNat, ← Lp.norm_def, ← Lp.norm_def] at hReal
    exact hReal.trans (mul_le_mul_of_nonneg_right hPower (norm_nonneg u))

private theorem bounded_pull_qmp {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {m : Measure X} {n : Measure Y} {f : X → Y} (hf : Measurable f)
    (hdom : Measure.map f m ≤ (2 : ℝ≥0∞) • n) : Measure.QuasiMeasurePreserving f m n :=
  ⟨hf, Measure.absolutelyContinuous_of_le_smul hdom⟩


theorem the_same_normalized_ball_cap_reads_its_actual_lp_in_both_directions :
  ∀ (cap : Cap) (z : E3) (A : E3 ≃L[ℝ] E3) (U : Set E),
    IsOpen U → U ⊆ chartDomain z A →
    let F := normalizedCollar cap z A
    let R := normalizedReturn cap z A
    let ν := (volume : Measure E).restrict (U ∩ half)
    let μ := (volume : Measure E4).restrict ((F '' U) ∩ Metric.ball (0 : E4) 1)
    (∀ q ∈ U ∩ half, (1 / 2 : ℝ) ≤ actualPullbackVolume F q ∧ actualPullbackVolume F q ≤ 2) →
    ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], (p = 2 ∨ p = 3) →
      ∃ T : Lp V p μ ≃L[ℝ] Lp V p ν,
        (∀ f : Lp V p μ, (fun q : E => T f q) =ᵐ[ν] fun q => f (F q)) ∧
        (∀ u : Lp V p ν, (fun x : E4 => T.symm u x) =ᵐ[μ] fun x => u (R x)) ∧
        (∀ f : Lp V p μ, ‖T f‖ ≤ 2 * ‖f‖) ∧
        (∀ u : Lp V p ν, ‖T.symm u‖ ≤ 2 * ‖u‖) := by
  intro cap z A U hU hSub
  dsimp only
  intro hBounds p _ hp
  let F := normalizedCollar cap z A
  let R := normalizedReturn cap z A
  let S := U ∩ half
  let ν := (volume : Measure E).restrict S
  let target := (F '' U) ∩ Metric.ball (0 : E4) 1
  let μ := (volume : Measure E4).restrict target
  let w := fun q => ENNReal.ofReal (actualPullbackVolume F q)
  let m := ν.withDensity w
  obtain ⟨_, _, hF, hR⟩ := the_same_normalized_ball_cap_has_its_actual_bidirectional_volume_transport cap z A U hU hSub
  obtain ⟨_, _, _, _, _, _, hRF, _, _, _, _, _⟩ := KnotHolonomy.ProofExecution20261113.OriginalNormalizedBallCapHasItsActualInverseAndPasting.the_same_normalized_ball_cap_has_its_two_smooth_inverse_rows cap z A
  have hTarget : MeasurableSet target :=
    (KnotHolonomy.ProofExecution20261113.OriginalNormalizedBallCapHasItsActualInverseAndPasting.the_actual_restricted_normalized_cap_keeps_its_open_image_and_compact_return cap z A U hU hSub).2.1.measurableSet.inter Metric.isOpen_ball.measurableSet
  have hS : MeasurableSet S := hU.measurableSet.inter (isOpen_lt continuous_const continuous_fst).measurableSet
  have hUpper : m ≤ (2 : ℝ≥0∞) • ν := by
    change ν.withDensity w ≤ _
    rw [← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem hS] with q hq
    simpa only [w, ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal (hBounds q hq).2
  have hLower : (1 / 2 : ℝ≥0∞) • ν ≤ m := by
    change _ ≤ ν.withDensity w
    rw [← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem hS] with q hq
    simpa only [w, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_one,
      ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal (hBounds q hq).1
  have hDu : Measure.map R μ ≤ (2 : ℝ≥0∞) • ν := hR.map_eq.le.trans hUpper
  have hDf : Measure.map F ν ≤ (2 : ℝ≥0∞) • μ := by
    have hν : ν ≤ (2 : ℝ≥0∞) • m := by
      calc
        _ = (2 : ℝ≥0∞) • ((1 / 2 : ℝ≥0∞) • ν) := by
          rw [smul_smul]
          have h : (2 : ℝ≥0∞) * (1 / 2) = 1 := by
            rw [one_div]
            exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
          rw [h, one_smul]
        _ ≤ _ := by gcongr
    calc
      _ ≤ Measure.map F ((2 : ℝ≥0∞) • m) := Measure.map_mono hν hF.measurable
      _ = _ := by rw [Measure.map_smul _ hF.measurable.aemeasurable, hF.map_eq]
  obtain ⟨P, hP, hPNorm⟩ := bounded_lp_pull p hp hF.measurable hDf
  obtain ⟨Q, hQ, hQNorm⟩ := bounded_lp_pull p hp hR.measurable hDu
  have hFq := bounded_pull_qmp hF.measurable hDf
  have hRq := bounded_pull_qmp hR.measurable hDu
  have hPQ : Function.LeftInverse Q P := by
    intro f
    apply Lp.ext
    have h := (hQ (P f)).trans (hRq.ae_eq_comp (hP f))
    filter_upwards [h, ae_restrict_mem hTarget] with x hx hMem
    obtain ⟨q, hq, rfl⟩ := hMem.1
    rw [hx]
    exact congrArg (fun y : E => f (F y)) (hRF (hSub hq))
  have hQP : Function.RightInverse Q P := by
    intro u
    apply Lp.ext
    have h := (hP (Q u)).trans (hFq.ae_eq_comp (hQ u))
    filter_upwards [h, ae_restrict_mem hS] with q hq hMem
    rw [hq]
    exact congrArg (fun y : E => u y) (hRF (hSub hMem.1))
  exact ⟨ContinuousLinearEquiv.equivOfInverse P Q hPQ hQP, hP, hQ, hPNorm, hQNorm⟩

#print axioms the_same_normalized_ball_cap_has_its_actual_bidirectional_volume_transport
#print axioms the_same_normalized_ball_cap_reads_its_actual_lp_in_both_directions

end KnotHolonomy.ProofExecution20261113.OriginalNormalizedBallCapHasItsActualVolumeAndLp
