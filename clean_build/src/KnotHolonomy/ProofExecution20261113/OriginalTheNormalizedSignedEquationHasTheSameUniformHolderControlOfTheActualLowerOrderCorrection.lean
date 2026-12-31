import KnotHolonomy.ProofExecution20261113.OriginalTheWeakPhysicalJetsAgreeWithTheActualDerivativeAndTheTranslatedEquationOnEveryInnerOpenSet
import KnotHolonomy.ProofExecution20261113.OriginalNormalizedIncrementsControlTheRealDerivativeAndItsMixedIncrementsWithTheSameConstants

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function
open scoped Topology
set_option maxRecDepth 12000
set_option maxHeartbeats 12500000
open MeasureTheory KnotHolonomy.ProofExecution20261113
open scoped ENNReal ContDiff BigOperators
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
open OriginalPhysicalCoulombHasItsSameLocalW16 (lebesgueWeakJet coordinateDerivative)
open OriginalGoodBallCoulombHasItsSameHolderFields
set_option maxHeartbeats 54000000
set_option maxRecDepth 28000
open OriginalTheWeakPhysicalJetsAgreeWithTheActualDerivativeAndTheTranslatedEquationOnEveryInnerOpenSet
open OriginalNormalizedIncrementsControlTheRealDerivativeAndItsMixedIncrementsWithTheSameConstants
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 70000000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheNormalizedSignedEquationHasTheSameUniformHolderControlOfTheActualLowerOrderCorrection

private theorem translated_coordinate_bounds
    (Ω U : Set E4) (h : E4) (hin : ∀ x ∈ U, x + h ∈ Ω)
    (v : E4 → ℝ) (j : Fin 4) (L p : ℝ)
    (hb : ∀ x ∈ Ω, ‖fderiv ℝ v x‖ ≤ L)
    (hd : ∀ x ∈ Ω, ∀ y ∈ Ω,
      ‖fderiv ℝ v x - fderiv ℝ v y‖ ≤ L * dist x y ^ p) :
    (∀ x ∈ U, ‖coordinateDerivative v j (x + h)‖ ≤ L) ∧
    (∀ x ∈ U, ∀ y ∈ U,
      ‖coordinateDerivative v j (x + h) - coordinateDerivative v j (y + h)‖ ≤
        L * dist x y ^ p) := by
  let e := S4StereographicMetric.basis j
  have he : ‖e‖ = 1 := by
    unfold e S4StereographicMetric.basis
    exact (PiLp.norm_single 2 (fun _ : Fin 4 => ℝ) j (1 : ℝ)).trans norm_one
  have heval (T : E4 →L[ℝ] ℝ) : ‖T e‖ ≤ ‖T‖ := by
    simpa only [he, mul_one] using T.le_opNorm e
  constructor
  · intro x hx
    exact (heval (fderiv ℝ v (x + h))).trans (hb _ (hin x hx))
  · intro x hx y hy
    have hdist : dist (x + h) (y + h) = dist x y := by
      rw [dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub]
    have ht := hd _ (hin x hx) _ (hin y hy)
    rw [hdist] at ht
    exact (heval (fderiv ℝ v (x + h) - fderiv ℝ v (y + h))).trans ht

private theorem product_increment
    (a b c d L t : ℝ) (hL : 0 ≤ L)
    (ha : ‖a‖ ≤ L) (hd : ‖d‖ ≤ L)
    (hab : ‖a - b‖ ≤ L * t) (hcd : ‖c - d‖ ≤ L * t) :
    ‖a * c - b * d‖ ≤ 2 * L * L * t := by
  calc
    _ = ‖a * (c - d) + (a - b) * d‖ := by rw [show a * c - b * d = a * (c - d) + (a - b) * d by ring]
    _ ≤ ‖a * (c - d)‖ + ‖(a - b) * d‖ := norm_add_le _ _
    _ ≤ L * (L * t) + (L * t) * L := by
      rw [norm_mul, norm_mul]
      exact add_le_add
        (mul_le_mul ha hcd (norm_nonneg _) hL)
        (mul_le_mul hab hd (norm_nonneg _) ((norm_nonneg _).trans hab))
    _ = _ := by ring

private theorem sum_sixteen
    (g : Fin 4 → Fin 4 → ℝ) (C : ℝ)
    (hg : ∀ j i, ‖g j i‖ ≤ C) :
    ‖∑ j, ∑ i, g j i‖ ≤ 16 * C := by
  calc
    _ ≤ ∑ j, ‖∑ i, g j i‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin 4, ∑ _i : Fin 4, C := by
      refine Finset.sum_le_sum fun j _ => ?_
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hg j i)
    _ = _ := by simp; ring

/-- The principal matrix is absent from the bound. Both factors in each
correction are controlled independently of the inner radius. -/
private theorem corrected_rhs
    (U : Set E4) (L p : ℝ) (hL : 0 ≤ L)
    (g : E4 → ℝ) (b d : Fin 4 → Fin 4 → E4 → ℝ)
    (hg : ∀ x ∈ U, ‖g x‖ ≤ L)
    (hgg : ∀ x ∈ U, ∀ y ∈ U, ‖g x - g y‖ ≤ L * dist x y ^ p)
    (hb : ∀ j i, ∀ x ∈ U, ‖b j i x‖ ≤ L)
    (hbb : ∀ j i, ∀ x ∈ U, ∀ y ∈ U, ‖b j i x - b j i y‖ ≤ L * dist x y ^ p)
    (hd : ∀ j i, ∀ x ∈ U, ‖d j i x‖ ≤ L)
    (hdd : ∀ j i, ∀ x ∈ U, ∀ y ∈ U, ‖d j i x - d j i y‖ ≤ L * dist x y ^ p) :
    let R := fun x => g x - ∑ j, ∑ i, b j i x * d j i x
    (∀ x ∈ U, ‖R x‖ ≤ 1 + L + 32 * L * L) ∧
    (∀ x ∈ U, ∀ y ∈ U, ‖R x - R y‖ ≤ (1 + L + 32 * L * L) * dist x y ^ p) := by
  intro R
  let S := fun x => ∑ j, ∑ i, b j i x * d j i x
  have hS (x : E4) (hx : x ∈ U) : ‖S x‖ ≤ 16 * (L * L) := by
    refine sum_sixteen (fun j i => b j i x * d j i x) _ fun j i => ?_
    rw [norm_mul]
    exact mul_le_mul (hb j i x hx) (hd j i x hx) (norm_nonneg _) hL
  have hSS (x : E4) (hx : x ∈ U) (y : E4) (hy : y ∈ U) :
      ‖S x - S y‖ ≤ 16 * (2 * L * L * dist x y ^ p) := by
    unfold S
    simp only [← Finset.sum_sub_distrib]
    refine sum_sixteen
      (fun j i => b j i x * d j i x - b j i y * d j i y) _ fun j i => ?_
    exact product_increment _ _ _ _ L (dist x y ^ p) hL
      (hb j i x hx) (hd j i y hy) (hbb j i x hx y hy) (hdd j i x hx y hy)
  constructor
  · intro x hx
    calc
      _ ≤ ‖g x‖ + ‖S x‖ := norm_sub_le _ _
      _ ≤ L + 16 * (L * L) := add_le_add (hg x hx) (hS x hx)
      _ ≤ _ := by nlinarith [sq_nonneg L]
  · intro x hx y hy
    have hnonneg : 0 ≤ dist x y ^ p := Real.rpow_nonneg dist_nonneg _
    have heq : R x - R y = (g x - g y) - (S x - S y) := by
      change g x - S x - (g y - S y) = _
      ring
    rw [heq]
    calc
      _ ≤ ‖g x - g y‖ + ‖S x - S y‖ := norm_sub_le _ _
      _ ≤ L * dist x y ^ p + 16 * (2 * L * L * dist x y ^ p) :=
        add_le_add (hgg x hx y hy) (hSS x hx y hy)
      _ ≤ _ := by linarith

theorem the_normalized_system_has_the_same_coefficient_matrix_and_a_uniform_holder_bound_for_its_rhs :
  ∀ (p L : ℝ), 0 < p → 0 ≤ L → ∃ B : ℝ, 0 < B ∧
    ∀ (a : E4) (r : ℝ), 0 < r →
    let Ω := Metric.ball a (3*r)
    let U := Metric.ball a r
    let good := fun v : E4 → ℝ =>
      (∀ x ∈ Ω, HasFDerivAt v (fderiv ℝ v x) x ∧ ‖fderiv ℝ v x‖ ≤ L) ∧
      ContinuousOn (fderiv ℝ v) Ω ∧
      ∀ x ∈ Ω, ∀ y ∈ Ω, ‖fderiv ℝ v x - fderiv ℝ v y‖ ≤ L * dist x y ^ p
    ∀ (A : E4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
      (u f : Fin 4 → E4 → ℝ) (J : Fin 4 → Fin 4 → E4 → ℝ),
      let μ : Measure E4 := volume
      (∀ k j i, good (fun x => A x k j i)) → (∀ i, good (u i) ∧ good (f i)) →
      (∀ j i, MemLp (J j i) 6 (μ.restrict Ω) ∧ lebesgueWeakJet Ω (u i) (J j i) j) →
      (∀ᵐ x ∂μ.restrict Ω, ∀ k, (∑ j, ∑ i, A x k j i * J j i x) = f k x) →
      let D := fun (j i : Fin 4) (x : E4) => coordinateDerivative (u i) j x
      (∀ᵐ x ∂μ.restrict Ω, ∀ j i, J j i x = D j i x) ∧
      (∀ x ∈ Ω, ∀ k, (∑ j, ∑ i, A x k j i * D j i x) = f k x) ∧
      ∀ h : E4, ‖h‖ ≤ r →
        let Q := fun (v : E4 → ℝ) (x : E4) => ‖h‖⁻¹ * (v (x + h) - v x)
        let F := fun (k : Fin 4) (x : E4) => Q (f k) x -
          ∑ j, ∑ i, Q (fun y => A y k j i) x * D j i (x + h)
        (∀ᵐ x ∂μ.restrict U, ∀ k, (∑ j, ∑ i, A x k j i * Q (J j i) x) = F k x) ∧
        ∀ i, ContinuousOn (Q (u i)) U ∧
          (∀ x ∈ U, ‖Q (u i) x‖ ≤ B ∧ ‖F i x‖ ≤ B) ∧
          ∀ x ∈ U, ∀ y ∈ U, ‖Q (u i) x - Q (u i) y‖ ≤ B * dist x y ^ p ∧
            ‖F i x - F i y‖ ≤ B * dist x y ^ p := by
  intro p L hp hL
  let B := 1 + L + 32 * L * L
  have hB : 0 < B := by unfold B; positivity
  have hLB : L ≤ B := by unfold B; nlinarith [sq_nonneg L]
  refine ⟨B, hB, ?_⟩
  intro a r hr Ω U good A u f J μ hA huf hJ heq D
  have hΩ : IsOpen Ω := Metric.isOpen_ball
  have hU : IsOpen U := Metric.isOpen_ball
  have hsub : U ⊆ Ω :=
    Metric.ball_subset_ball (by linarith : r ≤ 3 * r)
  let V := {y : E4 | ∃ x ∈ U, ∃ z : E4, ‖z‖ ≤ 2 * r ∧ y = x + z}
  have hV : V ⊆ Ω := by
    rintro y ⟨x, hx, z, hz, rfl⟩
    have hx' : dist x a < r := Metric.mem_ball.mp hx
    have he : dist (x + z) x = ‖z‖ := by
      rw [dist_eq_norm, add_comm x z, add_sub_cancel_right]
    apply Metric.mem_ball.mpr
    exact (dist_triangle (x + z) x a).trans_lt (by linarith)
  have hcont (v : E4 → ℝ) (hv : good v) : ContinuousOn v Ω := by
    intro x hx
    exact (hv.1 x hx).1.continuousAt.continuousWithinAt
  have hu (i : Fin 4) :
      (∀ x ∈ Ω, HasFDerivAt (u i) (fderiv ℝ (u i) x) x) ∧
      ContinuousOn (fderiv ℝ (u i)) Ω :=
    ⟨fun x hx => ((huf i).1.1 x hx).1, (huf i).1.2.1⟩
  obtain ⟨hJD, hclass, htranslated⟩ :=
    the_weak_rows_are_the_same_classical_derivatives_and_satisfy_the_actual_normalized_equation
      Ω hΩ A u f J hu hJ heq
  refine ⟨hJD, hclass (fun k j i => hcont _ (hA k j i))
    (fun k => hcont _ (huf k).2), ?_⟩
  intro h hh Q F
  have hin (x : E4) (hx : x ∈ U) : x + h ∈ Ω :=
    hV ⟨x, hx, h, by linarith, rfl⟩
  refine ⟨htranslated U hU hsub h hin, ?_⟩
  have hQ (v : E4 → ℝ) (hv : good v) :
      (∀ x ∈ U, ‖Q v x‖ ≤ L) ∧
      (∀ x ∈ U, ∀ y ∈ U, ‖Q v x - Q v y‖ ≤ L * dist x y ^ p) := by
    have hder (x : E4) (hx : x ∈ V) :
        HasFDerivAt v (fderiv ℝ v x) x ∧ ‖fderiv ℝ v x‖ ≤ L :=
      hv.1 x (hV hx)
    have hinc (x : E4) (hx : x ∈ V) (y : E4) (hy : y ∈ V) :
        ‖fderiv ℝ v x - fderiv ℝ v y‖ ≤ L * dist x y ^ p :=
      hv.2.2 x (hV hx) y (hV hy)
    obtain ⟨hb, hc, _⟩ :=
      the_real_normalized_translates_give_both_the_holder_and_mixed_bounds_of_the_frechet_derivative
        U r L hr hL v hder
    exact ⟨hb h hh, hc p L hp hL hinc h hh⟩
  have hD (j i : Fin 4) :
      (∀ x ∈ U, ‖D j i (x + h)‖ ≤ L) ∧
      (∀ x ∈ U, ∀ y ∈ U,
        ‖D j i (x + h) - D j i (y + h)‖ ≤ L * dist x y ^ p) :=
    translated_coordinate_bounds Ω U h hin (u i) j L p
      (fun x hx => ((huf i).1.1 x hx).2) (huf i).1.2.2
  intro k
  have hqu := hQ (u k) (huf k).1
  have hqf := hQ (f k) (huf k).2
  have hqa (j i : Fin 4) := hQ (fun y => A y k j i) (hA k j i)
  have hF :
      (∀ x ∈ U, ‖F k x‖ ≤ B) ∧
      (∀ x ∈ U, ∀ y ∈ U, ‖F k x - F k y‖ ≤ B * dist x y ^ p) :=
    corrected_rhs U L p hL (Q (f k))
      (fun j i => Q (fun y => A y k j i))
      (fun j i x => D j i (x + h))
      hqf.1 hqf.2
      (fun j i => (hqa j i).1) (fun j i => (hqa j i).2)
      (fun j i => (hD j i).1) (fun j i => (hD j i).2)
  refine ⟨?_, ?_, ?_⟩
  · have hc := hcont (u k) (huf k).1
    have ht : ContinuousOn (fun x => x + h) U :=
      (continuous_id.add continuous_const).continuousOn
    have hshift : ContinuousOn (fun x => u k (x + h)) U :=
      hc.comp ht (fun x hx => hin x hx)
    exact continuousOn_const.mul (hshift.sub (hc.mono hsub))
  · intro x hx
    exact ⟨(hqu.1 x hx).trans hLB, hF.1 x hx⟩
  · intro x hx y hy
    have ht : 0 ≤ dist x y ^ p := Real.rpow_nonneg dist_nonneg _
    exact ⟨(hqu.2 x hx y hy).trans (mul_le_mul_of_nonneg_right hLB ht),
      hF.2 x hx y hy⟩

end KnotHolonomy.ProofExecution20261113.OriginalTheNormalizedSignedEquationHasTheSameUniformHolderControlOfTheActualLowerOrderCorrection
