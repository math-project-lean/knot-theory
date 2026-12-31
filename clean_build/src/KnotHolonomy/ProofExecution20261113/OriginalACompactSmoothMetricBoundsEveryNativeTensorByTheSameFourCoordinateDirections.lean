import KnotHolonomy.ProofExecution20261113.OriginalASDNativeWeakEndTensorsHaveTheirFullAxisCoverLp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory
open scoped _root_.Topology BigOperators InnerProductSpace NNReal Classical
open private expand_tensor_slots from KnotHolonomy.ProofExecution20261113.OriginalASDNativeWeakEndTensorsHaveTheirFullAxisCoverLp
set_option maxHeartbeats 1150000000
set_option maxRecDepth 136000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace KnotHolonomy.ProofExecution20261113.OriginalACompactSmoothMetricBoundsEveryNativeTensorByTheSameFourCoordinateDirections

universe u

theorem the_actual_positive_gram_coefficients_control_simultaneously_every_tensor_and_frame_even_at_a_regularized_axis :
  let X := EuclideanSpace ℝ (Fin 4)
    let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
    ∀ (p : ℕ) (K : Set X) (g : X → X →L[ℝ] X →L[ℝ] ℝ),
      IsCompact K → (∀ i j, ContinuousOn (fun z => g z (d i) (d j)) K) →
      (∀ z ∈ K, ∀ v, v ≠ 0 → 0 < g z v v) →
      ∃ C : ℝ, 0 < C ∧ ∀ z ∈ K, ∀ (a : Fin 4 → X),
        (∀ i, g z (a i) (a i) = 1) →
        ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
          (T : ContinuousMultilinearMap ℝ (fun _ : Fin p => X) E) (r : ℝ),
          r ^ 2 = ∑ w : Fin p → Fin 4, ‖T (fun i => a (w i))‖ ^ 2 →
          r ≤ C * ∑ w : Fin p → Fin 4, ‖T (fun i => d (w i))‖ := by
  classical
  intro X d p K g hK hg hp
  have expand (v : X) : (∑ i : Fin 4, v i • d i) = v := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, d] using
      (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v
  let S : Set (X × X) := K ×ˢ Metric.sphere (0 : X) 1
  have hc : IsCompact S := hK.prod (isCompact_sphere (0 : X) 1)
  have hq : ContinuousOn (fun y : X × X => g y.1 y.2 y.2) S := by
    have hcoord (i : Fin 4) : ContinuousOn (fun y : X × X => y.2 i) S :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_snd).continuousOn
    have hsum : ContinuousOn (fun y : X × X =>
        ∑ i : Fin 4, ∑ j : Fin 4, y.2 i * (y.2 j * g y.1 (d i) (d j))) S := by
      refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
      exact (hcoord i).mul ((hcoord j).mul ((hg i j).comp continuous_fst.continuousOn
        (show MapsTo Prod.fst S K from fun _ hy => hy.1)))
    refine hsum.congr ?_
    intro y _
    change g y.1 y.2 y.2 = ∑ i : Fin 4, ∑ j : Fin 4, y.2 i * (y.2 j * g y.1 (d i) (d j))
    calc
      _ = g y.1 (∑ i, y.2 i • d i) (∑ j, y.2 j • d j) := by simp only [expand]
      _ = _ := by
        rw [map_sum (g y.1), sum_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [map_smul, smul_apply, map_sum, smul_eq_mul]
        exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  obtain ⟨m, hm, hlow⟩ := hc.exists_forall_le' hq (a := (0 : ℝ)) (by
    intro y hy
    apply hp y.1 hy.1
    have hs : ‖y.2‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hy.2
    exact norm_ne_zero_iff.mp (ne_of_eq_of_ne hs one_ne_zero : ‖y.2‖ ≠ 0))
  let B := m⁻¹ + 1
  have hB : 0 < B := by dsimp [B]; positivity
  let n : ℝ := Fintype.card (Fin p → Fin 4)
  have hn : 0 ≤ n := by dsimp [n]; positivity
  refine ⟨(n + 1) * B ^ p, by positivity, ?_⟩
  intro z hz a ha E instE instR T r hr
  have hb (i j : Fin 4) : ‖a i j‖ ≤ B := by
    have hv : a i ≠ 0 := by
      intro he
      have hh := ha i
      simp [he] at hh
    have ht := norm_pos_iff.mpr hv
    have hs : ‖a i‖⁻¹ • a i ∈ Metric.sphere (0 : X) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr ht), inv_mul_cancel₀ ht.ne']
    have hl : m ≤ g z (‖a i‖⁻¹ • a i) (‖a i‖⁻¹ • a i) :=
      hlow (z, _) ⟨hz, hs⟩
    simp only [map_smul, smul_apply, smul_eq_mul, ha, mul_one, ← sq, inv_pow] at hl
    have hu : ‖a i‖ ^ 2 ≤ m⁻¹ := by
      simpa only [one_div, inv_inv] using (one_div_le_one_div_of_le hm hl :
        1 / (‖a i‖ ^ 2)⁻¹ ≤ 1 / m)
    refine (PiLp.norm_apply_le (a i) j).trans ?_
    dsimp [B]
    nlinarith [sq_nonneg (‖a i‖ - 1)]
  let L := ∑ w : Fin p → Fin 4, ‖T (fun i => d (w i))‖
  have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hbound (w : Fin p → Fin 4) : ‖T (fun i => a (w i))‖ ≤ B ^ p * L := by
    have hex := expand_tensor_slots T (fun i j => a (w i) j) d
    simp only [expand] at hex
    rw [hex]
    refine (norm_sum_le _ _).trans ?_
    dsimp only [L]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [norm_smul, norm_prod]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    calc
      _ ≤ ∏ _i : Fin p, B := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        (fun i _ => hb (w i) (k i))
      _ = B ^ p := by simp
  change r ≤ (n + 1) * B ^ p * L
  apply le_of_sq_le_sq _ (by positivity)
  rw [hr, mul_assoc]
  calc
    _ ≤ ∑ _w : Fin p → Fin 4, (B ^ p * L) ^ 2 :=
      Finset.sum_le_sum fun w _ => pow_le_pow_left₀ (norm_nonneg _) (hbound w) 2
    _ = n * (B ^ p * L) ^ 2 := by simp [n]
    _ ≤ ((n + 1) * (B ^ p * L)) ^ 2 := by
      rw [mul_pow (n + 1) (B ^ p * L)]
      exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg n]) (sq_nonneg _)

end KnotHolonomy.ProofExecution20261113.OriginalACompactSmoothMetricBoundsEveryNativeTensorByTheSameFourCoordinateDirections
