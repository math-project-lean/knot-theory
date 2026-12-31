import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFixedReadWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalASDBodyChartParametrix
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalAdjointAndHigherBodyGraph

noncomputable section

open Set Filter Function MeasureTheory
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFixedReadWeakJets (OrderedWeakJets)
open scoped Classical Topology ContDiff BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.Elementwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 32768
set_option maxHeartbeats 48000000
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 8100

open private actual_compact_cutoff cutoff_smul_contDiff cutoff_compact from
  KnotHolonomy.ProofExecution20261113.OriginalASDBodyChartParametrix
open private compact_inner_integration_by_parts from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalAdjointAndHigherBodyGraph

namespace KnotHolonomy.ProofExecution20261113.OriginalACompactSmoothRightSideGivesAllReflectedWeakOrdersOnOneSmallerBall

/-- A single extension works for every order. No derivatives of the
original representative outside the larger ball enter the argument. -/
private theorem compact_extension (r : ℝ) (hr : 0 < r) (F : V → C)
    (hF : ContDiffOn ℝ ∞ F (Metric.ball (0 : V) (4 * r))) :
    ∃ W : V → C, ContDiff ℝ ∞ W ∧ HasCompactSupport W ∧
      EqOn W F (Metric.ball (0 : V) (3 * r)) := by
  have hsub : Metric.closedBall (0 : V) (3 * r) ⊆ Metric.ball (0 : V) (4 * r) :=
    Metric.closedBall_subset_ball (by linarith)
  obtain ⟨θ, hθ, hc, hs, _hrange, hone⟩ :=
    actual_compact_cutoff Metric.isOpen_ball (isCompact_closedBall _ _) hsub
  refine ⟨fun z => θ z • F z, cutoff_smul_contDiff Metric.isOpen_ball hθ hs hF,
    cutoff_compact hc F, ?_⟩
  intro z hz
  have hzθ : z ∈ {x : V | θ x = 1} :=
    interior_subset (hone (Metric.ball_subset_closedBall hz))
  have he : θ z = 1 := hzθ
  exact (congrArg (fun a : ℝ => a • F z) he).trans (one_smul ℝ (F z))

/-- Cons acts by differentiating the entire tail in the new direction.
This is the order in the compact test identity. -/
private def slot (W : V → C) : List (Fin 4) → V → C
  | [] => W
  | i :: w => fun z => fderiv ℝ (slot W w) z (EuclideanSpace.single i (1 : ℝ))

private theorem slot_regular (W : V → C) (hW : ContDiff ℝ ∞ W)
    (hc : HasCompactSupport W) (w : List (Fin 4)) :
    ContDiff ℝ ∞ (slot W w) ∧ HasCompactSupport (slot W w) := by
  induction w with
  | nil => exact ⟨hW, hc⟩
  | cons i w ih =>
    exact ⟨(ih.1.fderiv_right (by simp)).clm_apply contDiff_const,
      ih.2.fderiv_apply ℝ (EuclideanSpace.single i (1 : ℝ))⟩

/-- The test and its derivative both vanish on the complement. Hence
the same whole-space integration by parts holds on the restricted measure. -/
private theorem restricted_parts (O : Set V) (W v : V → C)
    (hW : ContDiff ℝ ∞ W) (hc : HasCompactSupport W)
    (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v)
    (hs : tsupport v ⊆ O) (d : V) :
    (∫ z in O, ⟪fderiv ℝ W z d, v z⟫_ℝ) =
      -(∫ z in O, ⟪W z, fderiv ℝ v z d⟫_ℝ) := by
  calc
    _ = ∫ z, ⟪fderiv ℝ W z d, v z⟫_ℝ := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      have hout : z ∉ tsupport v := fun h => hz (hs h)
      rw [image_eq_zero_of_notMem_tsupport hout, inner_zero_right]
    _ = -(∫ z, ⟪W z, fderiv ℝ v z d⟫_ℝ) :=
      compact_inner_integration_by_parts volume W v hW hv hc hvc d
    _ = _ := by
      apply congrArg Neg.neg
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      have hout : z ∉ tsupport v := fun h => hz (hs h)
      simp [fderiv_of_notMem_tsupport ℝ hout]

private theorem compact_slots (O : Set V) (W : V → C)
    (hW : ContDiff ℝ ∞ W) (hc : HasCompactSupport W) :
    let μ := (volume : Measure V).restrict O
    ∃ rhs : List (Fin 4) → Lp C 2 μ, (fun z => rhs [] z) =ᵐ[μ] W ∧
      ∀ n : ℕ, OrderedWeakJets O n rhs := by
  intro μ
  have hreg := slot_regular W hW hc
  have hlp (w : List (Fin 4)) : MemLp (slot W w) 2 μ :=
    by
      have hvol : MemLp (slot W w) 2 (volume : Measure V) :=
        (hreg w).1.continuous.memLp_of_hasCompactSupport (hreg w).2
      exact hvol.mono_measure Measure.restrict_le_self
  let rhs := fun w => (hlp w).toLp (slot W w)
  have hread (w : List (Fin 4)) : (fun z => rhs w z) =ᵐ[μ] slot W w :=
    (hlp w).coeFn_toLp
  refine ⟨rhs, hread [], ?_⟩
  intro _n w i _hlen v hv hvc hs
  let d := EuclideanSpace.single i (1 : ℝ)
  calc
    _ = ∫ z in O, ⟪slot W (i :: w) z, v z⟫_ℝ := by
      apply integral_congr_ae
      filter_upwards [hread (i :: w)] with z hz
      exact congrArg (fun u : C => ⟪u, v z⟫_ℝ) hz
    _ = -(∫ z in O, ⟪slot W w z, fderiv ℝ v z d⟫_ℝ) :=
      restricted_parts O (slot W w) v (hreg w).1 (hreg w).2 hv hvc hs d
    _ = _ := by
      apply congrArg Neg.neg
      apply integral_congr_ae
      filter_upwards [hread w] with z hz
      exact congrArg (fun u : C => ⟪u, fderiv ℝ v z d⟫_ℝ) hz.symm

theorem compact_smooth_right_side_gives_all_reflected_weak_orders_on_one_smaller_ball :
  ∀ r : ℝ, 0 < r →
    let O₀ := Metric.ball (0 : V) (4 * r)
    let O := Metric.ball (0 : V) (3 * r)
    let μ := (volume : Measure V).restrict O
    let H := Lp C 2 μ
    ∀ (F : V → C) (g : H), ContDiffOn ℝ ∞ F O₀ →
      ((fun z => g z) =ᵐ[μ] F) →
      ∃ rhs : List (Fin 4) → H, rhs [] = g ∧ ∀ n : ℕ, OrderedWeakJets O n rhs := by
  intro r hr O₀ O μ H F g hF hg
  obtain ⟨W, hW, hc, he⟩ := compact_extension r hr F hF
  obtain ⟨rhs, hzero, hweak⟩ := compact_slots O W hW hc
  have hWF : W =ᵐ[μ] F := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure V))
      (show MeasurableSet O from Metric.isOpen_ball.measurableSet)] with z hz
    exact he hz
  refine ⟨rhs, ?_, hweak⟩
  apply Lp.ext
  exact (hzero.trans hWF).trans hg.symm

private theorem checkedExpected :
  ∀ r : ℝ, 0 < r →
    let O₀ := Metric.ball (0 : V) (4 * r)
    let O := Metric.ball (0 : V) (3 * r)
    let μ := (volume : Measure V).restrict O
    let H := Lp C 2 μ
    ∀ (F : V → C) (g : H), ContDiffOn ℝ ∞ F O₀ →
      ((fun z => g z) =ᵐ[μ] F) →
      ∃ rhs : List (Fin 4) → H, rhs [] = g ∧ ∀ n : ℕ, OrderedWeakJets O n rhs := compact_smooth_right_side_gives_all_reflected_weak_orders_on_one_smaller_ball

end KnotHolonomy.ProofExecution20261113.OriginalACompactSmoothRightSideGivesAllReflectedWeakOrdersOnOneSmallerBall
