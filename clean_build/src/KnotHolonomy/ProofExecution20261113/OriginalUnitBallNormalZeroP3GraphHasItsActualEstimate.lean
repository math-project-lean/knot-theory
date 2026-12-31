import KnotHolonomy.ProofExecution20261113.OriginalUnitBallSmoothNormalZeroHasItsActualP3Estimate
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallNormalZeroGraphHasItsActualSmoothCore

noncomputable section

open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal ContDiff BigOperators
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallNormalZeroP3GraphHasItsActualEstimate

def ExpectedActualSameNormalZeroBallP3GraphEstimate : Prop :=
  let E4 := S4StereographicMetric.E4
  let V := KnotHolonomy.FullContracts20261013.ASDAdjoint.AdjointModel
  let B := Metric.ball (0 : E4) 1
  let S := ↥(Metric.sphere (0 : E4) 1)
  let μ := (volume : Measure E4).restrict B
  let σ : Measure S := (volume : Measure E4).toSphere
  let b := S4StereographicMetric.basis
  let p : ℝ≥0∞ := 3
  letI : Fact (1 ≤ p) := ⟨by norm_num [p]⟩
    let U := Lp V p μ
    let B₀ := Lp V p σ
    let Jets := U × (Fin 4 → U)
    let weak := fun (a : Jets) =>
      ∀ (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
        ∀ i : Fin 4, (∫ x : E4, ψ x • a.2 i x ∂μ) =
          -(∫ x : E4, fderiv ℝ ψ x (b i) • a.1 x ∂μ)
    let agrees := fun (a : Jets) (F : E4 → V) =>
      (fun x : E4 => a.1 x) =ᵐ[μ] F ∧
      ∀ i : Fin 4, (fun x : E4 => a.2 i x) =ᵐ[μ] fun x => fderiv ℝ F x (b i)
    ∃ (X : Submodule ℝ Jets) (tr : X →L[ℝ] B₀),
      (X : Set Jets) = {a | weak a} ∧ IsClosed (X : Set Jets) ∧ CompleteSpace X ∧
      (∀ a b : X, a.val.1 = b.val.1 → a = b) ∧
      (∀ (a : X) (F : E4 → V), ContDiff ℝ ∞ F → HasCompactSupport F → agrees a.val F →
        (fun θ : S => tr a θ) =ᵐ[σ] fun θ => F (θ : E4)) ∧
      (∀ a : X, ∃ (F : ℕ → E4 → V) (v : ℕ → X),
        (∀ m, ContDiff ℝ ∞ (F m) ∧ HasCompactSupport (F m) ∧ agrees (v m).val (F m)) ∧
        Tendsto v atTop (nhds a)) ∧
      (∀ (a : X) (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ → ∀ i : Fin 4,
        Integrable (fun x : E4 => ψ x • a.val.2 i x) μ ∧
        Integrable (fun x : E4 => fderiv ℝ ψ x (b i) • a.val.1 x) μ ∧
        Integrable (fun θ : S => (ψ (θ : E4) * (θ : E4) i) • tr a θ) σ ∧
        (∫ x : E4, ψ x • a.val.2 i x ∂μ) +
          (∫ x : E4, fderiv ℝ ψ x (b i) • a.val.1 x ∂μ) =
          ∫ θ : S, (ψ (θ : E4) * (θ : E4) i) • tr a θ ∂σ) ∧
      let div := fun (a : Fin 4 → X) (x : E4) => ∑ i : Fin 4, (a i).val.2 i x
      let normal := fun (a : Fin 4 → X) (θ : S) => ∑ i : Fin 4, (θ : E4) i • tr (a i) θ
      (∀ (a : Fin 4 → X) (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ →
        (∫ x : E4, ψ x • div a x ∂μ) +
          (∫ x : E4, ∑ i : Fin 4, fderiv ℝ ψ x (b i) • (a i).val.1 x ∂μ) =
          ∫ θ : S, ψ (θ : E4) • normal a θ ∂σ) ∧
      (∀ a : Fin 4 → X, normal a =ᵐ[σ] (0 : S → V) →
        (∫ x : E4, div a x ∂μ) = 0 ∧
        ∀ i : Fin 4, (∫ x : E4, (a i).val.1 x ∂μ) =
          -(∫ x : E4, x i • div a x ∂μ)) ∧
      (∀ a : Fin 4 → X, normal a =ᵐ[σ] (0 : S → V) →
        ∃ (F : ℕ → Fin 4 → E4 → V) (v : ℕ → Fin 4 → X),
          (∀ n i, ContDiff ℝ ∞ (F n i) ∧ HasCompactSupport (F n i) ∧
            agrees (v n i).val (F n i)) ∧
          (∀ n x, x ∈ Metric.sphere (0 : E4) 1 → (∑ i : Fin 4, x i • F n i x) = 0) ∧
          Tendsto v atTop (nhds a)) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ a : Fin 4 → X, normal a =ᵐ[σ] (0 : S → V) →
        let values := fun i : Fin 4 => (a i).val.1
        let J := fun l i : Fin 4 => (a i).val.2 l
        let Δ := ∑ i : Fin 4, J i i
        let d := fun l i : Fin 4 => J l i - J i l
        ‖values‖ + ‖J‖ ≤ C * (‖Δ‖ + ‖d‖ + ‖values‖)


open OriginalNormalZeroBallJetsHaveTheirActualFlatCapRows (E4 V)
open OriginalNormalizedBallCapCarriesItsActualCovectorCurl (physicalDir physicalCurl)
open OriginalNormalizedBallCapCarriesItsActualDivergence (physicalDiv)
open OriginalSmoothBallCapSuppliesItsActualPhysicalP3Rows (smoothSupportedNormalZero)
open OriginalSmallBallCapHasItsActualPhysicalP3Estimate (physicalBallVolume physicalP3Norm physicalValueNorm physicalFirstJet physicalJetNorm)
open OriginalUnitBallSmoothNormalZeroHasItsActualP3Estimate (ExpectedActualUnitBallSmoothNormalZeroP3Estimate)

local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

private abbrev BallLp := Lp V 3 physicalBallVolume
private abbrev ValueSlots := Fin 4 → BallLp
private abbrev JetSlots := Fin 4 → Fin 4 → BallLp

private def divSlot (J : JetSlots) : BallLp := ∑ i : Fin 4, J i i

private def curlSlots (J : JetSlots) : JetSlots :=
  fun l i => J l i - J i l

private theorem physical_norm_read (v : BallLp) (F : E4 → V)
    (h : (fun x : E4 => v x) =ᵐ[physicalBallVolume] F) : physicalP3Norm F = ‖v‖ := by
  unfold physicalP3Norm
  rw [← eLpNorm_congr_ae h, Lp.norm_def]

private theorem value_max_le_sum (u : ValueSlots) :
    ‖u‖ ≤ ∑ i : Fin 4, ‖u i‖ := by
  apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg (u i))).2
  intro i
  exact Finset.single_le_sum (fun j _ => norm_nonneg (u j)) (Finset.mem_univ i)

private theorem jet_max_le_sum (J : JetSlots) :
    ‖J‖ ≤ ∑ l : Fin 4, ∑ i : Fin 4, ‖J l i‖ := by
  apply (pi_norm_le_iff_of_nonneg
    (Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun i _ => norm_nonneg (J l i))).2
  intro l
  exact (value_max_le_sum (J l)).trans
    (Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun i _ => norm_nonneg (J k i))
      (Finset.mem_univ l))

private theorem finite_slots_bound (u : ValueSlots) (J : JetSlots) :
    ‖divSlot J‖ + (∑ l : Fin 4, ∑ i : Fin 4, ‖curlSlots J l i‖) + (∑ i : Fin 4, ‖u i‖) ≤
      16 * (‖divSlot J‖ + ‖curlSlots J‖ + ‖u‖) := by
  have hv : (∑ i : Fin 4, ‖u i‖) ≤ 4 * ‖u‖ := by
    calc
      _ ≤ ∑ _ : Fin 4, ‖u‖ := Finset.sum_le_sum fun i _ => norm_le_pi_norm u i
      _ = _ := by norm_num [Finset.sum_const, nsmul_eq_mul]
  have hd : (∑ l : Fin 4, ∑ i : Fin 4, ‖curlSlots J l i‖) ≤ 16 * ‖curlSlots J‖ := by
    calc
      _ ≤ ∑ _ : Fin 4, ∑ _ : Fin 4, ‖curlSlots J‖ :=
        Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun i _ =>
          (norm_le_pi_norm (curlSlots J l) i).trans (norm_le_pi_norm (curlSlots J) l)
      _ = _ := by
        norm_num [Finset.sum_const, nsmul_eq_mul]
        ring
  linarith only [hv, hd, norm_nonneg u, norm_nonneg (divSlot J)]

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem smooth_graph_estimate (C : ℝ) (hC : 0 < C)
    (hEstimate : ∀ (K : Set E4) (a : Fin 4 → E4 → V),
      IsCompact K → smoothSupportedNormalZero a K →
      physicalValueNorm a + physicalJetNorm (physicalFirstJet a) ≤
        C * (physicalP3Norm (physicalDiv a) + physicalJetNorm (physicalCurl a) + physicalValueNorm a))
    (u : ValueSlots) (J : JetSlots) (F : Fin 4 → E4 → V)
    (hF : ∀ i, ContDiff ℝ ∞ (F i) ∧ HasCompactSupport (F i))
    (hNormal : ∀ x ∈ Metric.sphere (0 : E4) 1, (∑ i : Fin 4, x i • F i x) = 0)
    (hu : ∀ i, (fun x : E4 => u i x) =ᵐ[physicalBallVolume] F i)
    (hJ : ∀ l i, (fun x : E4 => J l i x) =ᵐ[physicalBallVolume] physicalFirstJet F l i) :
    ‖u‖ + ‖J‖ ≤ (16 * C) * (‖divSlot J‖ + ‖curlSlots J‖ + ‖u‖) := by
  let K : Set E4 := ⋃ i : Fin 4, tsupport (F i)
  have hK : IsCompact K := isCompact_iUnion fun i => (hF i).2
  have hs : smoothSupportedNormalZero F K :=
    ⟨fun i => ⟨(hF i).1, subset_iUnion (fun j => tsupport (F j)) i⟩, hNormal⟩
  have hValNorm (i : Fin 4) : physicalP3Norm (F i) = ‖u i‖ :=
    physical_norm_read (u i) (F i) (hu i)
  have hJetNorm (l i : Fin 4) : physicalP3Norm (physicalFirstJet F l i) = ‖J l i‖ :=
    physical_norm_read (J l i) (physicalFirstJet F l i) (hJ l i)
  have hCurlNorm (l i : Fin 4) : physicalP3Norm (physicalCurl F l i) = ‖curlSlots J l i‖ := by
    apply physical_norm_read
    exact (Lp.coeFn_sub (J l i) (J i l)).trans ((hJ l i).sub (hJ i l))
  have hDivNorm : physicalP3Norm (physicalDiv F) = ‖divSlot J‖ := by
    apply physical_norm_read
    refine (Lp.coeFn_fun_finsetSum Finset.univ (fun i => J i i)).trans ?_
    filter_upwards [ae_all_iff.mpr fun i => hJ i i] with x hx
    exact Finset.sum_congr rfl fun i _ => hx i
  have h := hEstimate K F hK hs
  simp only [physicalValueNorm, physicalJetNorm, hValNorm, hJetNorm, hDivNorm, hCurlNorm] at h
  calc
    _ ≤ (∑ i : Fin 4, ‖u i‖) + (∑ l : Fin 4, ∑ i : Fin 4, ‖J l i‖) :=
      add_le_add (value_max_le_sum u) (jet_max_le_sum J)
    _ ≤ C * (‖divSlot J‖ + (∑ l : Fin 4, ∑ i : Fin 4, ‖curlSlots J l i‖) + (∑ i : Fin 4, ‖u i‖)) := h
    _ ≤ C * (16 * (‖divSlot J‖ + ‖curlSlots J‖ + ‖u‖)) :=
      mul_le_mul_of_nonneg_left (finite_slots_bound u J) hC.le
    _ = _ := by ring

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
set_option backward.isDefEq.respectTransparency false in
private theorem actual_graph_estimate_impl
    (hSmooth : ExpectedActualUnitBallSmoothNormalZeroP3Estimate) :
    ExpectedActualSameNormalZeroBallP3GraphEstimate := by
  dsimp only [ExpectedActualSameNormalZeroBallP3GraphEstimate]
  obtain ⟨X, tr, hX, hClosed, hComplete, hUnique, hTrace, hDense, hGreen, hFlux, hMean, hCore⟩ :=
    OriginalUnitBallNormalZeroGraphHasItsActualSmoothCore.the_same_unit_ball_normal_zero_graph_has_its_actual_smooth_core
      (3 : ℝ≥0∞) (Or.inr rfl)
  refine ⟨X, tr, hX, hClosed, hComplete, hUnique, hTrace, hDense, hGreen, hFlux, hMean, hCore, ?_⟩
  obtain ⟨ε, m, p, χ, W, C, _, _, _, _, hC, hEstimate⟩ := hSmooth
  refine ⟨16 * C, mul_pos (by norm_num) hC, ?_⟩
  intro a hZero
  obtain ⟨F, v, hF, hNormal, hv⟩ := hCore a hZero
  let u (i : Fin 4) : BallLp := (a i).val.1
  let J (l i : Fin 4) : BallLp := (a i).val.2 l
  let uₙ (n : ℕ) (i : Fin 4) : BallLp := (v n i).val.1
  let Jₙ (n : ℕ) (l i : Fin 4) : BallLp := (v n i).val.2 l
  have hSlots (i : Fin 4) : Tendsto (fun n => (v n i).val) atTop (nhds (a i).val) :=
    (continuous_subtype_val.tendsto (a i)).comp (hv.apply_nhds i)
  have hu : Tendsto uₙ atTop (nhds u) := tendsto_pi_nhds.mpr fun i =>
    (continuous_fst.tendsto (a i).val).comp (hSlots i)
  have hJ : Tendsto Jₙ atTop (nhds J) := tendsto_pi_nhds.mpr fun l =>
    tendsto_pi_nhds.mpr fun i =>
      (((continuous_apply l).comp continuous_snd).tendsto (a i).val).comp (hSlots i)
  have hDiv : Tendsto (fun n => divSlot (Jₙ n)) atTop (nhds (divSlot J)) :=
    tendsto_finsetSum _ fun i _ => (hJ.apply_nhds i).apply_nhds i
  have hCurl : Tendsto (fun n => curlSlots (Jₙ n)) atTop (nhds (curlSlots J)) :=
    tendsto_pi_nhds.mpr fun l => tendsto_pi_nhds.mpr fun i =>
      ((hJ.apply_nhds l).apply_nhds i).sub ((hJ.apply_nhds i).apply_nhds l)
  have hLeft := hu.norm.add hJ.norm
  have hRight : Tendsto (fun n => (16 * C) * (‖divSlot (Jₙ n)‖ + ‖curlSlots (Jₙ n)‖ + ‖uₙ n‖))
      atTop (nhds ((16 * C) * (‖divSlot J‖ + ‖curlSlots J‖ + ‖u‖))) :=
    tendsto_const_nhds.mul ((hDiv.norm.add hCurl.norm).add hu.norm)
  refine le_of_tendsto_of_tendsto' hLeft hRight fun n => ?_
  exact smooth_graph_estimate C hC hEstimate (uₙ n) (Jₙ n) (F n)
    (fun i => ⟨(hF n i).1, (hF n i).2.1⟩) (hNormal n)
    (fun i => (hF n i).2.2.1) (fun l i => (hF n i).2.2.2 l)

theorem the_same_unit_ball_normal_zero_p3_graph_has_its_actual_estimate : ExpectedActualSameNormalZeroBallP3GraphEstimate :=
  actual_graph_estimate_impl
    OriginalUnitBallSmoothNormalZeroHasItsActualP3Estimate.the_same_unit_ball_smooth_normal_zero_fields_have_their_actual_p3_estimate

#print axioms the_same_unit_ball_normal_zero_p3_graph_has_its_actual_estimate

end KnotHolonomy.ProofExecution20261113.OriginalUnitBallNormalZeroP3GraphHasItsActualEstimate
