import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

noncomputable section

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateBochnerL2Pointwise

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open MeasureTheory
open Set
open scoped Topology
open scoped MeasureTheory
open Filter

set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

private abbrev Coeff := EuclideanSpace ℂ (Fin 2 × Fin 2)
private abbrev volume4 : Measure E4 := volume
local notation "L2Coeffs" => Lp Coeff 2 volume4

private def recordBoundary (label : String) : Lean.Elab.Command.CommandElabM Unit := do
  Lean.logInfo m!"B330:{label}:NOT_PASS {← IO.monoMsNow}"

run_cmd recordBoundary "BEGIN"

private def restrictedMeasureFactor (S : Set E4) : ENNReal :=
  (volume4.restrict S) univ ^ (1 / (1 : ENNReal).toReal - 1 / (2 : ENNReal).toReal)

private theorem finite_restriction_bound {S : Set E4} (hS : volume4 S < ⊤)
    (v : L2Coeffs) :
    Integrable (fun x : E4 => v x) (volume4.restrict S) ∧
      (∫ x in S, ‖v x‖ ∂volume4) ≤ (restrictedMeasureFactor S).toReal * ‖v‖ := by
  let ν := volume4.restrict S
  let : IsFiniteMeasure ν := ⟨by
    change (volume4.restrict S) univ < ⊤
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact hS⟩
  have hv := Lp.memLp v
  have hvν : MemLp (fun x : E4 => v x) 2 ν := hv.mono_measure Measure.restrict_le_self
  have hvOne : Integrable (fun x : E4 => v x) ν :=
    memLp_one_iff_integrable.1 (hvν.mono_exponent (by norm_num : (1 : ENNReal) ≤ 2))
  have hLp : eLpNorm (fun x : E4 => v x) 1 ν ≤
      eLpNorm (fun x : E4 => v x) 2 volume4 * restrictedMeasureFactor S := by
    calc
      _ ≤ eLpNorm (fun x : E4 => v x) 2 ν * restrictedMeasureFactor S :=
        eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num) hvν.aestronglyMeasurable
      _ ≤ _ := mul_le_mul_left (eLpNorm_mono_measure _ Measure.restrict_le_self) _
  have hFactor : restrictedMeasureFactor S ≠ ⊤ := by
    unfold restrictedMeasureFactor
    exact (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (measure_ne_top ν univ)).ne
  have hIntNorm : (∫ x : E4, ‖v x‖ ∂ν) = (eLpNorm (fun x : E4 => v x) 1 ν).toReal := by
    rw [eLpNorm_one_eq_lintegral_enorm hvν.aestronglyMeasurable]
    exact integral_norm_eq_lintegral_enorm hvν.aestronglyMeasurable
  refine ⟨hvOne, ?_⟩
  rw [hIntNorm, Lp.norm_def, mul_comm, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hv.eLpNorm_ne_top hFactor) hLp

private def finiteSetIntegralLinear (S : Set E4) (hS : volume4 S < ⊤) :
    L2Coeffs →ₗ[ℝ] Coeff where
  toFun v := ∫ x in S, v x ∂volume4
  map_add' := by
    intro v w
    calc
      _ = ∫ x in S, (v x + w x) ∂volume4 :=
        integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_add v w))
      _ = _ := integral_add (finite_restriction_bound hS v).1 (finite_restriction_bound hS w).1
  map_smul' := by
    intro a v
    calc
      _ = ∫ x in S, a • v x ∂volume4 :=
        integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_smul a v))
      _ = _ := integral_smul a _

private def finiteSetIntegralCLM (S : Set E4) (hS : volume4 S < ⊤) :
    L2Coeffs →L[ℝ] Coeff :=
  (finiteSetIntegralLinear S hS).mkContinuous (restrictedMeasureFactor S).toReal fun v => by
    change ‖∫ x in S, v x ∂volume4‖ ≤ (restrictedMeasureFactor S).toReal * ‖v‖
    exact (norm_integral_le_integral_norm _).trans (finite_restriction_bound hS v).2

run_cmd recordBoundary "ACTUAL_RESTRICTED_HOLDER_AND_INTEGRAL_LINEAR_MAP_END"

private theorem integrable_on_product_with_finite_target
    {F : E4 → L2Coeffs} {G : E4 → E4 → Coeff}
    (hF : Integrable F volume4)
    (hG : AEStronglyMeasurable (Function.uncurry G) (volume4.prod volume4))
    (hRep : ∀ᵐ z ∂volume4, (fun x : E4 => F z x) =ᵐ[volume4] G z)
    {S : Set E4} (hS : volume4 S < ⊤) :
    Integrable (Function.uncurry G) (volume4.prod (volume4.restrict S)) := by
  let ν := volume4.restrict S
  have hGν : AEStronglyMeasurable (Function.uncurry G) (volume4.prod ν) :=
    hG.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  have hRows : ∀ᵐ z ∂volume4, Integrable (G z) ν ∧
      (∫ x : E4, ‖G z x‖ ∂ν) ≤ (restrictedMeasureFactor S).toReal * ‖F z‖ := by
    filter_upwards [hRep] with z hz
    have hLoc : (fun x : E4 => F z x) =ᵐ[ν] G z := ae_restrict_of_ae hz
    have hFz := finite_restriction_bound hS (F z)
    refine ⟨hFz.1.congr hLoc, ?_⟩
    calc
      (∫ x : E4, ‖G z x‖ ∂ν) = ∫ x : E4, ‖F z x‖ ∂ν :=
        integral_congr_ae (hLoc.fun_comp norm).symm
      _ ≤ (restrictedMeasureFactor S).toReal * ‖F z‖ := hFz.2
  have hDom : Integrable (fun z => (restrictedMeasureFactor S).toReal * ‖F z‖) volume4 :=
    hF.norm.const_mul _
  apply (integrable_prod_iff hGν).2
  refine ⟨hRows.mono (fun _ hz => hz.1), ?_⟩
  apply hDom.mono_nonneg hGν.norm.integral_prod_right'
  · exact ae_of_all _ (fun z => integral_nonneg (fun x => norm_nonneg (G z x)))
  · exact hRows.mono (fun _ hz => hz.2)

run_cmd recordBoundary "ACTUAL_JOINT_BOCHNER_INTEGRABILITY_ON_EACH_FINITE_SET_END"

private theorem pointwise_integrable_from_finite_targets
    {F : E4 → L2Coeffs} {G : E4 → E4 → Coeff}
    (hF : Integrable F volume4)
    (hG : AEStronglyMeasurable (Function.uncurry G) (volume4.prod volume4))
    (hRep : ∀ᵐ z ∂volume4, (fun x : E4 => F z x) =ᵐ[volume4] G z) :
    ∀ᵐ x ∂volume4, Integrable (fun z : E4 => G z x) volume4 := by
  have hEach (n : ℕ) : ∀ᵐ x ∂volume4, x ∈ spanningSets volume4 n →
      Integrable (fun z : E4 => G z x) volume4 := by
    apply (ae_restrict_iff' (measurableSet_spanningSets volume4 n)).1
    exact (integrable_on_product_with_finite_target hF hG hRep (measure_spanningSets_lt_top volume4 n)).prod_left_ae
  have hAll : ∀ᵐ x ∂volume4, ∀ n : ℕ, x ∈ spanningSets volume4 n →
      Integrable (fun z : E4 => G z x) volume4 := ae_all_iff.2 hEach
  filter_upwards [hAll] with x hx
  have hMem : x ∈ ⋃ n : ℕ, spanningSets volume4 n := by
    rw [iUnion_spanningSets]
    exact mem_univ x
  obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hMem
  exact hx n hn

run_cmd recordBoundary "ACTUAL_ALMOST_EVERY_POINTWISE_SOURCE_INTEGRABILITY_END"

theorem original_bochner_l2_pointwise_representation :
    let C := EuclideanSpace ℂ (Fin 2 × Fin 2);
      let μ : Measure E4 := volume;
      let H := Lp C 2 μ;
      ∀ (F : E4 → H) (G : E4 → E4 → C),
        Integrable F μ → AEStronglyMeasurable (Function.uncurry G) (μ.prod μ) →
        (∀ᵐ z ∂μ, (fun x : E4 => F z x) =ᵐ[μ] G z) →
        (∀ᵐ x ∂μ, Integrable (fun z : E4 => G z x) μ) ∧
        ((fun x : E4 => (∫ z : E4, F z ∂μ) x) =ᵐ[μ] fun x : E4 => ∫ z : E4, G z x ∂μ) := by
  intro C μ H F G hF hG hRep
  refine ⟨pointwise_integrable_from_finite_targets hF hG hRep, ?_⟩
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
  · intro S _ hS
    exact (finite_restriction_bound hS (∫ z : E4, F z ∂volume4)).1
  · intro S _ hS
    exact (integrable_on_product_with_finite_target hF hG hRep hS).integral_prod_right
  · intro S _ hS
    let L := finiteSetIntegralCLM S hS
    have hJoint := integrable_on_product_with_finite_target hF hG hRep hS
    have hRows : ∀ᵐ z ∂volume4, L (F z) = ∫ x in S, G z x ∂volume4 := by
      filter_upwards [hRep] with z hz
      exact integral_congr_ae (ae_restrict_of_ae hz)
    calc
      (∫ x in S, (∫ z : E4, F z ∂volume4) x ∂volume4) =
          L (∫ z : E4, F z ∂volume4) := rfl
      _ = ∫ z : E4, L (F z) ∂volume4 := (L.integral_comp_comm hF).symm
      _ = ∫ z : E4, ∫ x in S, G z x ∂volume4 ∂volume4 := integral_congr_ae hRows
      _ = ∫ x in S, ∫ z : E4, G z x ∂volume4 ∂volume4 := integral_integral_swap hJoint

run_cmd recordBoundary "ACTUAL_FINITE_SET_TEST_AND_AE_UNIQUENESS_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateBochnerL2Pointwise
