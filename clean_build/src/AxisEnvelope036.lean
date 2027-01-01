import TurnBounds036
import MoveDecay
import SurfaceMajorant036
import TravelBounds036
import TravelAt036
import FrameTwin036

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 1600000

open Set Topology
open scoped BigOperators

namespace Knot036.Chart

open Gaussian
open private join2_norm from SurfaceSplit036

theorem axis_envelope {U : Set Plane} {R : Plane → Frame4} {b : Plane → ℝ}
    (d : Window U R b) (A : ℝ) (ha : 0 < A) :
    ∃ M : ℝ, 0 < M ∧ ∃ B : ℝ, 0 < B ∧ ∃ c : ℝ, 0 < c ∧
      ∀ (x z : Axis2) (s : Plane) (h : ℝ),
        let y := join2 x (h • z)
        let u := (R y).symm s
        y ∈ tsupport b → A * ‖z‖ ≤ ‖s‖ →
          ‖x‖ ≤ M ∧ |b y ^ 2 * volumeFactor (R y) * d.η (h • u)| ≤ B ∧
            attenuate u ≤ Real.exp (-c * ‖z‖ ^ 2) := by
  let K : Set Plane := tsupport b
  have hK : IsCompact K := d.support
  have hR : ContinuousOn (fun y => (R y).toContinuousLinearMap) K :=
    d.direct.continuousOn.mono (d.inV.trans d.inU)
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn
    (continuous_id.continuousOn : ContinuousOn (id : Plane → Plane) K)
  obtain ⟨D₀, hD₀⟩ := hK.exists_bound_of_continuousOn hR
  have hw : ContinuousOn (fun y => b y ^ 2 * volumeFactor (R y)) K :=
    (d.weight.continuous.continuousOn.pow 2).mul (volumeFactor_continuous R K hR)
  obtain ⟨W₀, hW₀⟩ := hK.exists_bound_of_continuousOn hw
  obtain ⟨E₀, hE₀⟩ := (isCompact_closedBall (0 : Plane) (2 * d.a)).exists_bound_of_continuousOn
    d.smooth.continuous.continuousOn
  let M := max M₀ 1
  let D := max D₀ 1
  let W := max W₀ 1
  let E := max E₀ 1
  let c : ℝ := (A / D) ^ 2 / 8
  have hM : 0 < M := zero_lt_one.trans_le (le_max_right _ _)
  have hD : 0 < D := zero_lt_one.trans_le (le_max_right _ _)
  have hW : 0 < W := zero_lt_one.trans_le (le_max_right _ _)
  have hE : 0 < E := zero_lt_one.trans_le (le_max_right _ _)
  have hc : 0 < c := div_pos (pow_pos (div_pos ha hD) 2) (by norm_num)
  have heta (v : Plane) : |d.η v| ≤ E := by
    by_cases hv : v ∈ tsupport d.η
    · have hn : ‖d.η v‖ ≤ E := (hE₀ v (d.small hv)).trans (le_max_left _ _)
      simpa only [Real.norm_eq_abs] using hn
    · rw [image_eq_zero_of_notMem_tsupport hv, abs_zero]
      exact hE.le
  refine ⟨M, hM, W * E, mul_pos hW hE, c, hc, ?_⟩
  intro x z s h
  dsimp only
  intro hy hs
  let y := join2 x (h • z)
  let u := (R y).symm s
  change y ∈ K at hy
  change ‖x‖ ≤ M ∧ |b y ^ 2 * volumeFactor (R y) * d.η (h • u)| ≤ W * E ∧
    attenuate u ≤ Real.exp (-c * ‖z‖ ^ 2)
  have hx : ‖x‖ ≤ ‖y‖ := by
    change ‖x‖ ≤ ‖join2 x (h • z)‖
    rw [join2_norm, EuclideanSpace.norm_eq x]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => sq_nonneg _)))
  have hw' : |b y ^ 2 * volumeFactor (R y)| ≤ W := by
    have hn : ‖b y ^ 2 * volumeFactor (R y)‖ ≤ W :=
      (hW₀ y hy).trans (le_max_left _ _)
    simpa only [Real.norm_eq_abs] using hn
  refine ⟨hx.trans ((hM₀ y hy).trans (le_max_left _ _)), ?_, ?_⟩
  · rw [abs_mul]
    exact mul_le_mul hw' (heta (h • u)) (abs_nonneg _) hW.le
  have hu : R y u = s := (R y).apply_symm_apply s
  have hs' : ‖s‖ ≤ D * ‖u‖ := by
    rw [← hu]
    exact ((R y).toContinuousLinearMap.le_opNorm u).trans
      (mul_le_mul_of_nonneg_right ((hD₀ y hy).trans (le_max_left _ _)) (norm_nonneg u))
  have hz' : (A / D) * ‖z‖ ≤ ‖u‖ := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hD).mpr
    simpa only [mul_comm ‖u‖ D] using hs.trans hs'
  have hsq : (A / D) ^ 2 * ‖z‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    simpa only [mul_pow] using
      pow_le_pow_left₀ (mul_nonneg (div_nonneg ha.le hD.le) (norm_nonneg z)) hz' 2
  unfold attenuate
  apply Real.exp_le_exp.mpr
  calc
    -‖u‖ ^ 2 / 8 ≤ -((A / D) ^ 2 * ‖z‖ ^ 2) / 8 :=
      div_le_div_of_nonneg_right (neg_le_neg hsq) (by norm_num)
    _ = -c * ‖z‖ ^ 2 := by dsimp [c]; ring

#print axioms axis_envelope

end Knot036.Chart
