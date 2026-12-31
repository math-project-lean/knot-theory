import KnotHolonomy.ProofExecution20261113.OriginalScalarFlatSelfDualCoreHasItsActualGreenAndEnergy
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section
open Set MeasureTheory
open scoped _root_.Topology ContDiff BigOperators ENNReal InnerProductSpace
open KnotHolonomy.FullContracts20261013.ASDGeometry (pairFirst pairSecond complementaryPair)
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalScalarSelfDualMetricChartAbsorbsItsActualFirstJetDefect

def ExpectedWholeB2293 : Prop :=
  let E := EuclideanSpace ℝ (Fin 4);
  let W := EuclideanSpace ℝ (Fin 4);
  let e := EuclideanSpace.basisFun (Fin 4) ℝ;
  let derivIn := fun (f : E → ℝ) (j : Fin 4) (x : E) => fderiv ℝ f x (e j);
  ∀ (β : Fin 4 → Fin 4 → E → ℝ) (D : E → W) (ρ : E → ℝ)
    (lo hi η C : ℝ),
    (∀ i j, ContDiff ℝ ∞ (β i j)) →
    (∀ i j, HasCompactSupport (β i j)) →
    (∀ x i j, β j i x = -β i j x) →
    (∀ x i, β (pairFirst i) (pairSecond i) x =
      β (pairFirst (complementaryPair i)) (pairSecond (complementaryPair i)) x) →
    MemLp D 2 (volume : Measure E) →
    AEMeasurable ρ (volume : Measure E) →
    0 < lo → lo ≤ hi → 0 ≤ η → 4 * η < 1 → 0 ≤ C →
    (∀ᵐ x : E ∂volume, lo ≤ ρ x ∧ ρ x ≤ hi) →
    let δ₀ := fun i x => -(∑ j : Fin 4, derivIn (β j i) j x);
    let formSquare := fun x => ∑ k : Fin 6, (β (pairFirst k) (pairSecond k) x) ^ 2;
    let jetSquare := fun x => ∑ j : Fin 4, ∑ k : Fin 6,
      (derivIn (β (pairFirst k) (pairSecond k)) j x) ^ 2;
    let dstSquare := fun x => ‖D x‖ ^ 2;
    let defect := fun x => ∑ i : Fin 4, (D x i - δ₀ i x) ^ 2;
    (∀ᵐ x : E ∂volume, defect x ≤ η * jetSquare x + C * formSquare x) →
    Integrable (fun x => ρ x * jetSquare x) ∧
    Integrable (fun x => ρ x * dstSquare x) ∧
    Integrable (fun x => ρ x * formSquare x) ∧
    Integrable defect ∧
    (1 - 4 * η) * (∫ x, jetSquare x) ≤
      4 * ((∫ x, dstSquare x) + C * (∫ x, formSquare x)) ∧
    (∫ x, ρ x * jetSquare x) ≤ (4 * hi / (lo * (1 - 4 * η))) *
      ((∫ x, ρ x * dstSquare x) + C * (∫ x, ρ x * formSquare x))


set_option maxRecDepth 4096
set_option maxHeartbeats 16000000

private abbrev Cell := EuclideanSpace ℝ (Fin 4)

private theorem volume_weight_comparison {ρ f : Cell → ℝ} {lo hi : ℝ}
    (hρ : AEMeasurable ρ volume) (lo_nonneg : 0 ≤ lo)
    (hρ_bounds : ∀ᵐ x : Cell ∂volume, lo ≤ ρ x ∧ ρ x ≤ hi)
    (hf : Integrable f) (f_nonneg : ∀ x, 0 ≤ f x) :
    Integrable (fun x => ρ x * f x) ∧
      lo * (∫ x, f x) ≤ (∫ x, ρ x * f x) ∧
      (∫ x, ρ x * f x) ≤ hi * (∫ x, f x) := by
  have nonnegative : ∀ᵐ x : Cell ∂volume, 0 ≤ ρ x * f x :=
    hρ_bounds.mono fun x hx => mul_nonneg (lo_nonneg.trans hx.1) (f_nonneg x)
  have lower : ∀ᵐ x : Cell ∂volume, lo * f x ≤ ρ x * f x :=
    hρ_bounds.mono fun x hx => mul_le_mul_of_nonneg_right hx.1 (f_nonneg x)
  have upper : ∀ᵐ x : Cell ∂volume, ρ x * f x ≤ hi * f x :=
    hρ_bounds.mono fun x hx => mul_le_mul_of_nonneg_right hx.2 (f_nonneg x)
  have hWeighted : Integrable (fun x => ρ x * f x) :=
    (hf.const_mul hi).mono_nonneg (hρ.mul hf.aemeasurable).aestronglyMeasurable nonnegative upper
  refine ⟨hWeighted, ?_, ?_⟩
  · simpa only [integral_const_mul] using integral_mono_ae (hf.const_mul lo) hWeighted lower
  · simpa only [integral_const_mul] using integral_mono_ae hWeighted (hf.const_mul hi) upper

private theorem weighted_absorption {lo hi gap C jet dst form wJet wDst wForm : ℝ}
    (lo_pos : 0 < lo) (hi_nonneg : 0 ≤ hi) (gap_pos : 0 < gap) (C_nonneg : 0 ≤ C)
    (unweighted : gap * jet ≤ 4 * (dst + C * form))
    (jet_bound : wJet ≤ hi * jet) (dst_bound : lo * dst ≤ wDst)
    (form_bound : lo * form ≤ wForm) :
    wJet ≤ (4 * hi / (lo * gap)) * (wDst + C * wForm) := by
  have lower : lo * (dst + C * form) ≤ wDst + C * wForm := calc
    lo * (dst + C * form) = lo * dst + C * (lo * form) := by ring
    _ ≤ wDst + C * wForm := add_le_add dst_bound (mul_le_mul_of_nonneg_left form_bound C_nonneg)
  have denom_pos := mul_pos lo_pos gap_pos
  rw [div_mul_eq_mul_div₀]
  apply (le_div_iff₀ denom_pos).2
  calc
    wJet * (lo * gap) ≤ (hi * jet) * (lo * gap) :=
      mul_le_mul_of_nonneg_right jet_bound denom_pos.le
    _ = (hi * lo) * (gap * jet) := by ring
    _ ≤ (hi * lo) * (4 * (dst + C * form)) :=
      mul_le_mul_of_nonneg_left unweighted (mul_nonneg hi_nonneg lo_pos.le)
    _ = (4 * hi) * (lo * (dst + C * form)) := by ring
    _ ≤ (4 * hi) * (wDst + C * wForm) :=
      mul_le_mul_of_nonneg_left lower (mul_nonneg (by norm_num) hi_nonneg)

theorem the_original_scalar_self_dual_metric_chart_absorbs_its_actual_first_jet_defect :
    ExpectedWholeB2293 := by
  intro β D ρ lo hi η C smoothβ supportβ skew selfDual hD hρ lo_pos lo_le_hi
    _η_nonneg η_small C_nonneg hρ_bounds δ₀ formSquare jetSquare dstSquare defect hDefect
  have hFlat := KnotHolonomy.ProofExecution20261113.OriginalScalarFlatSelfDualCoreHasItsActualGreenAndEnergy.the_original_scalar_flat_self_dual_core_has_its_actual_green_and_energy
    β (fun _ _ => 0) smoothβ supportβ (fun _ => contDiff_const)
    (fun _ => HasCompactSupport.zero) skew selfDual
  let flatSquare : Cell → ℝ := fun x => ∑ i : Fin 4, (δ₀ i x)^2
  have hFlatInt : Integrable flatSquare := hFlat.2.2.1
  have hJetInt : Integrable jetSquare := hFlat.2.2.2.1
  have hFlatEnergy : 2 * (∫ x, flatSquare x) = ∫ x, jetSquare x := hFlat.2.2.2.2.2
  have hFormInt : Integrable formSquare := by
    apply integrable_finsetSum Finset.univ
    intro k _
    let f := β (pairFirst k) (pairSecond k)
    have hf : Continuous f := (smoothβ _ _).continuous
    have hs : HasCompactSupport f := supportβ _ _
    have hsSquare : HasCompactSupport (fun x : Cell => f x ^ 2) := by
      rw [show (fun x : Cell => f x ^ 2) = f * f from funext (fun x => pow_two (f x))]
      exact hs.mul_right
    exact (hf.pow 2).integrable_of_hasCompactSupport hsSquare
  have hDstInt : Integrable dstSquare := hD.integrable_norm_pow (p := 2) (by decide)
  have hDstRow (x : Cell) : dstSquare x = ∑ i : Fin 4, (D x i)^2 :=
    EuclideanSpace.real_norm_sq_eq (D x)
  have hδContinuous (i : Fin 4) : Continuous (δ₀ i) := by
    refine (continuous_finsetSum Finset.univ (fun j _ => ?_)).neg
    exact ((smoothβ j i).fderiv_right (m := ∞) (by simp)).continuous.clm_apply continuous_const
  have hDMeasurable (i : Fin 4) : AEMeasurable (fun x => D x i) volume := by
    have coordinate : Continuous (fun y : Cell => y i) :=
      PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i
    exact coordinate.measurable.comp_aemeasurable hD.aestronglyMeasurable.aemeasurable
  have defectNonnegative (x : Cell) : 0 ≤ defect x :=
    Finset.sum_nonneg (fun i _ => sq_nonneg (D x i - δ₀ i x))
  have hDefectMeasurable : AEMeasurable defect volume :=
    Finset.aemeasurable_sum Finset.univ (fun i _ =>
      ((hDMeasurable i).sub (hδContinuous i).aemeasurable).pow_const 2)
  have hDefectMajorant : Integrable (fun x => η * jetSquare x + C * formSquare x) :=
    (hJetInt.const_mul η).add (hFormInt.const_mul C)
  have hDefectInt : Integrable defect :=
    hDefectMajorant.mono_nonneg hDefectMeasurable.aestronglyMeasurable
      (Filter.Eventually.of_forall defectNonnegative) hDefect
  have hDefectIntegral :
      (∫ x, defect x) ≤ η * (∫ x, jetSquare x) + C * (∫ x, formSquare x) := by
    have h := integral_mono_ae hDefectInt hDefectMajorant hDefect
    simpa only [integral_add (hJetInt.const_mul η) (hFormInt.const_mul C), integral_const_mul] using h
  have hPointwise (x : Cell) : flatSquare x ≤ 2 * dstSquare x + 2 * defect x := by
    have row (i : Fin 4) :
        (δ₀ i x)^2 ≤ 2 * (D x i)^2 + 2 * (D x i - δ₀ i x)^2 := by
      nlinarith only [sq_nonneg (2 * D x i - δ₀ i x)]
    calc
      flatSquare x ≤ ∑ i : Fin 4, (2 * (D x i)^2 + 2 * (D x i - δ₀ i x)^2) :=
        Finset.sum_le_sum fun i _ => row i
      _ = 2 * dstSquare x + 2 * defect x := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hDstRow, defect]
  have hTriangle :
      (∫ x, flatSquare x) ≤ 2 * (∫ x, dstSquare x) + 2 * (∫ x, defect x) := by
    have h : (∫ x, flatSquare x) ≤ (∫ x, 2 * dstSquare x + 2 * defect x) :=
      integral_mono_ae hFlatInt ((hDstInt.const_mul 2).add (hDefectInt.const_mul 2))
        (Filter.Eventually.of_forall hPointwise)
    simpa only [integral_add (hDstInt.const_mul 2) (hDefectInt.const_mul 2), integral_const_mul] using h
  have hUnweighted : (1 - 4 * η) * (∫ x, jetSquare x) ≤
      4 * ((∫ x, dstSquare x) + C * (∫ x, formSquare x)) := by
    linarith only [hFlatEnergy, hDefectIntegral, hTriangle]
  have jetNonnegative (x : Cell) : 0 ≤ jetSquare x :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have formNonnegative (x : Cell) : 0 ≤ formSquare x :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hWeightedJet := volume_weight_comparison hρ lo_pos.le hρ_bounds hJetInt jetNonnegative
  have hWeightedDst := volume_weight_comparison hρ lo_pos.le hρ_bounds hDstInt
    (fun _ => sq_nonneg _)
  have hWeightedForm := volume_weight_comparison hρ lo_pos.le hρ_bounds hFormInt formNonnegative
  exact ⟨hWeightedJet.1, hWeightedDst.1, hWeightedForm.1, hDefectInt, hUnweighted,
    weighted_absorption lo_pos (lo_pos.le.trans lo_le_hi) (sub_pos.mpr η_small) C_nonneg
      hUnweighted hWeightedJet.2.2 hWeightedDst.2.1 hWeightedForm.2.1⟩


end KnotHolonomy.ProofExecution20261113.OriginalScalarSelfDualMetricChartAbsorbsItsActualFirstJetDefect
