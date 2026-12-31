import KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms
import Mathlib.MeasureTheory.Constructions.HaarToSphere

noncomputable section
open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalAnnulusTracesSelectTheirActualCommonSphere

open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (E4)

def ExpectedActualAnnulusTracesSelectTheirSameCommonSphere : Prop :=
  let S := Metric.sphere (0 : E4) 1
  let σ : Measure S := (volume : Measure E4).toSphere
  let A := {x : E4 | (3 / 4 : ℝ) < ‖x‖ ∧ ‖x‖ < (5 / 4 : ℝ)}
  let band := {r : Set.Ioi (0 : ℝ) | (3 / 4 : ℝ) < r.1 ∧ r.1 < (5 / 4 : ℝ)}
  let ν := (Measure.volumeIoiPow 3).restrict band
  ν univ = ENNReal.ofReal (17 / 32 : ℝ) ∧
  ∀ (f g : E4 → ℝ) (good : Set.Ioi (0 : ℝ) → Prop),
    let radialRead := fun (w : E4 → ℝ) (r : Set.Ioi (0 : ℝ)) (θ : S) => w (r.1 • θ.1)
    Measurable f → Measurable g →
    (∀ x ∈ A, 0 ≤ f x ∧ 0 ≤ g x) →
    IntegrableOn f A (volume : Measure E4) → IntegrableOn g A (volume : Measure E4) →
    (∀ᵐ r ∂ν, good r) →
    ∃ r : Set.Ioi (0 : ℝ), r ∈ band ∧ good r ∧
      Integrable (radialRead f r) σ ∧ Integrable (radialRead g r) σ ∧
      0 ≤ (∫ θ, radialRead f r θ ∂σ) ∧
      (∫ θ, radialRead f r θ ∂σ) ≤ (32 / 17 : ℝ) * ∫ x in A, f x ∂(volume : Measure E4)

open Metric

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
theorem the_actual_annulus_traces_select_their_same_common_sphere :
    ExpectedActualAnnulusTracesSelectTheirSameCommonSphere := by
  unfold ExpectedActualAnnulusTracesSelectTheirSameCommonSphere
  intro S σ A band ν
  let R := Set.Ioi (0 : ℝ)
  let a : ℝ := 3 / 4
  let b : ℝ := 5 / 4
  have hBand : MeasurableSet band :=
    measurableSet_Ioo.preimage measurable_subtype_coe
  have hBandImage : (Subtype.val : R → ℝ) '' band = Ioo a b := by
    ext r
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact hs
    · intro hr
      exact ⟨⟨r, lt_trans (by norm_num [a]) hr.1⟩, hr, rfl⟩
  have hMass : ν univ = ENNReal.ofReal (17 / 32 : ℝ) := by
    change (Measure.volumeIoiPow 3).restrict band univ = _
    rw [Measure.restrict_apply_univ, Measure.volumeIoiPow, withDensity_apply _ hBand]
    have hTransfer := setLIntegral_subtype (μ := (volume : Measure ℝ)) (s := R)
      measurableSet_Ioi band (fun r : ℝ => ENNReal.ofReal (r ^ 3))
    rw [hBandImage] at hTransfer
    rw [hTransfer]
    have hIntegrable : IntegrableOn (fun r : ℝ => r ^ 3) (Ioo a b) :=
      (continuous_id.pow 3).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hNonneg : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] fun r : ℝ => r ^ 3 := by
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo a b) measurableSet_Ioo] with r hr
      exact pow_nonneg (le_trans (by norm_num [a]) hr.1.le) _
    rw [← ofReal_integral_eq_lintegral_ofReal hIntegrable hNonneg,
      setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (show a ≤ b by
        norm_num [a, b]), integral_pow]
    norm_num [a, b]
  refine ⟨hMass, ?_⟩
  intro f g good radialRead hf hg hNonneg hfInt hgInt hGood
  let P := ({(0 : E4)}ᶜ : Set E4)
  let e := homeomorphUnitSphereProd E4
  have hP : MeasurableSet P := (measurableSet_singleton (0 : E4)).compl
  have hA : MeasurableSet A := measurableSet_Ioo.preimage continuous_norm.measurable
  have hSub : A ⊆ P := by
    intro x hx hzero
    have hxLower := hx.1
    have hxEq : x = 0 := hzero
    rw [hxEq, norm_zero] at hxLower
    norm_num at hxLower
  have hPre : e ⁻¹' (univ ×ˢ band) = (Subtype.val : P → E4) ⁻¹' A := by
    ext x
    change (e x).1 ∈ univ ∧ (e x).2 ∈ band ↔ x.val ∈ A
    simp only [mem_univ, true_and, band, A, mem_ofPred_eq, e,
      homeomorphUnitSphereProd_apply_snd_coe]
  have hProd : σ.prod ν = (σ.prod (Measure.volumeIoiPow 3)).restrict (univ ×ˢ band) := by
    change σ.prod ((Measure.volumeIoiPow 3).restrict band) = _
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hDim : Module.finrank ℝ E4 = 4 := by
    simp [E4, S4StereographicMetric.E4]
  have hMeasure := Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure E4)
  rw [hDim] at hMeasure
  have hPolar : MeasurePreserving e
      (((volume : Measure E4).comap (Subtype.val : P → E4)).restrict
        ((Subtype.val : P → E4) ⁻¹' A)) (σ.prod ν) := by
    rw [hProd, ← hPre]
    exact hMeasure.restrict_preimage (MeasurableSet.univ.prod hBand)
  have hInclusion : MeasurePreserving (Subtype.val : P → E4)
      (((volume : Measure E4).comap (Subtype.val : P → E4)).restrict
        ((Subtype.val : P → E4) ⁻¹' A)) ((volume : Measure E4).restrict A) := by
    refine ⟨measurable_subtype_coe, ?_⟩
    rw [← (MeasurableEmbedding.subtype_coe hP).restrict_map,
      map_comap_subtype_coe hP, Measure.restrict_restrict hA, inter_eq_left.mpr hSub]
  let param : S × R → E4 := Subtype.val ∘ e.symm
  have hParam : MeasurePreserving param (σ.prod ν) ((volume : Measure E4).restrict A) :=
    hInclusion.comp (MeasurePreserving.symm e.toMeasurableEquiv hPolar)
  have hEmbedding : MeasurableEmbedding param :=
    (MeasurableEmbedding.subtype_coe hP).comp e.symm.measurableEmbedding
  have hParamValue (w : E4 → ℝ) (θ : S) (r : R) :
      w (param (θ, r)) = radialRead w r θ := by
    change w ((homeomorphUnitSphereProd E4).symm (θ, r)).val = w (r.val • θ.val)
    rw [homeomorphUnitSphereProd_symm_apply_coe]
  let F : S × R → ℝ := fun p => radialRead f p.2 p.1
  let G : S × R → ℝ := fun p => radialRead g p.2 p.1
  have hFEq : f ∘ param = F := funext fun p => hParamValue f p.1 p.2
  have hGEq : g ∘ param = G := funext fun p => hParamValue g p.1 p.2
  have hFInt : Integrable F (σ.prod ν) :=
    hFEq ▸ hParam.integrable_comp_of_integrable hfInt
  have hGInt : Integrable G (σ.prod ν) :=
    hGEq ▸ hParam.integrable_comp_of_integrable hgInt
  have hFubiniF : ∀ᵐ r ∂ν, Integrable (radialRead f r) σ := hFInt.prod_left_ae
  have hFubiniG : ∀ᵐ r ∂ν, Integrable (radialRead g r) σ := hGInt.prod_left_ae
  let avgRead : R → ℝ := fun r => ∫ θ, radialRead f r θ ∂σ
  have hAvgInt : Integrable avgRead ν := hFInt.integral_prod_right
  have hAvgTotal : (∫ r, avgRead r ∂ν) = ∫ x in A, f x ∂(volume : Measure E4) := by
    calc
      (∫ r, avgRead r ∂ν) = ∫ p, F p ∂(σ.prod ν) :=
        (integral_prod_symm F hFInt).symm
      _ = ∫ x in A, f x ∂(volume : Measure E4) := by
        rw [← hFEq]
        exact hParam.integral_comp hEmbedding f
  have hAvgNonneg (r : R) (hr : r ∈ band) : 0 ≤ avgRead r := by
    apply integral_nonneg
    intro θ
    have hθ : ‖θ.val‖ = 1 := mem_sphere_zero_iff_norm.mp θ.property
    have hn : ‖r.val • θ.val‖ = r.val := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos r.property, hθ, mul_one]
    apply (hNonneg (r.val • θ.val) ?_).1
    change a < ‖r.val • θ.val‖ ∧ ‖r.val • θ.val‖ < b
    rwa [hn]
  let middle : ℝ := (32 / 17 : ℝ) * ∫ x in A, f x ∂(volume : Measure E4)
  by_contra hNoRadius
  have hStrict : ∀ᵐ r ∂ν, middle < avgRead r := by
    filter_upwards [ae_restrict_mem (μ := Measure.volumeIoiPow 3) hBand, hGood,
      hFubiniF, hFubiniG] with r hr hrGood hrF hrG
    exact lt_of_not_ge (fun hle => hNoRadius ⟨r, hr, hrGood, hrF, hrG, hAvgNonneg r hr, hle⟩)
  let _ : IsFiniteMeasure ν := ⟨by rw [hMass]; exact ENNReal.ofReal_lt_top⟩
  let gap : R → ℝ := fun r => avgRead r - middle
  have hMidInt : Integrable (fun _ : R => middle) ν := integrable_const _
  have hGapInt : Integrable gap ν := hAvgInt.sub hMidInt
  have hGapPos : ∀ᵐ r ∂ν, 0 < gap r :=
    hStrict.mono fun _ hr => sub_pos.mpr hr
  have hGapSupport : Function.support gap =ᵐ[ν] univ := by
    filter_upwards [hGapPos] with r hr
    have hr' : 0 < gap r := hr
    simp [Function.mem_support, hr'.ne']
  have hGapMeasure : 0 < ν (Function.support gap) := by
    rw [measure_congr hGapSupport, hMass, ENNReal.ofReal_pos]
    norm_num
  have hGapIntegral : 0 < ∫ r, gap r ∂ν :=
    (integral_pos_iff_support_of_nonneg_ae (hGapPos.mono fun _ hr => hr.le) hGapInt).2 hGapMeasure
  change 0 < ∫ r, avgRead r - middle ∂ν at hGapIntegral
  rw [integral_sub hAvgInt hMidInt, hAvgTotal, integral_const, measureReal_def, hMass,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 17 / 32), smul_eq_mul] at hGapIntegral
  dsimp [middle] at hGapIntegral
  linarith only [hGapIntegral]

end KnotHolonomy.ProofExecution20261113.OriginalAnnulusTracesSelectTheirActualCommonSphere
