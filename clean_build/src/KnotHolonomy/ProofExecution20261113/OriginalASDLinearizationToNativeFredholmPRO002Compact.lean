import KnotHolonomy.ProofExecution20261113.OriginalASDNativeCompactModelDefect

noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmPRO002Compact

universe u v w

/-- The original moving-base integrals are bounded compact maps on the same
source read. The only localization hypothesis is the actual input Rellich map. -/
theorem moving_body_family
    (M : Type u) [MeasurableSpace M] (μ : Measure M) [SigmaFinite μ]
    (F : Type v) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (X : Type w) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Kbody Kinput : Set M) (hBody : MeasurableSet Kbody) (hInput : MeasurableSet Kinput)
    (φ : M → ℝ) (hφ : Measurable φ) (hφpos : ∀ p, 0 < φ p)
    (wmin wmax : ℝ) (hmin : 0 < wmin) (hmax : 0 < wmax)
    (hφmin : ∀ p ∈ Kbody, wmin ≤ φ p) (hφmax : ∀ p ∈ Kinput, φ p ≤ wmax)
    (D0 : Measure ℝ) [IsFiniteMeasure D0]
    (move : ℕ → ℝ → M → M) (b : ℕ → ℝ → M → F →L[ℝ] F)
    (moveBound matrixBound : ℕ → ℝ)
    (hBounds : ∀ j, 0 ≤ moveBound j ∧ 0 ≤ matrixBound j)
    (hSum : Summable (fun j => moveBound j * matrixBound j))
    (hMove : ∀ j, Measurable (fun y : ℝ × M => move j y.1 y.2))
    (hB : ∀ j, AEStronglyMeasurable (fun y : ℝ × M => b j y.1 y.2) (D0.prod μ))
    (hDom : ∀ j t, Measure.map (move j t) (μ.restrict Kbody) ≤
      ENNReal.ofReal ((moveBound j)^2) • μ.restrict Kinput)
    (hInside : ∀ j t p, p ∈ Kbody → move j t p ∈ Kinput ∧ ‖b j t p‖ ≤ matrixBound j)
    (value JK : X →L[ℝ] Lp F 2 μ)
    (hJK : IsCompactOperator (JK : X → Lp F 2 μ))
    (hJKval : ∀ x, (fun p => JK x p) =ᵐ[μ.restrict Kinput] fun p => value x p) :
    let body (j : ℕ) (u : Lp F 2 μ) (p : M) : F := by
      classical
      exact if p ∈ Kbody then ∫ t : ℝ, if move j t p ∈ Kinput then
        (φ (move j t p) / φ p) • b j t p (u (move j t p)) else 0 ∂D0 else 0
    ∃ Omega : ℕ → X →L[ℝ] Lp F 2 μ,
      (∀ j x, (fun p => Omega j x p) =ᵐ[μ] body j (value x)) ∧
      (∀ j, IsCompactOperator (Omega j : X → Lp F 2 μ)) ∧
      Summable (fun j => ‖Omega j‖) ∧
      IsCompactOperator ((∑' j, Omega j : X →L[ℝ] Lp F 2 μ) : X → Lp F 2 μ) := by
  classical
  intro body
  have supply (j : ℕ) :=
    OriginalASDNativeCompactModelDefect.native_weighted_moving_base_body_hessian_has_actual_bounded_localized_extension
      M μ F Kinput Kbody hInput hBody φ hφ hφpos wmin wmax hmin hmax hφmin hφmax
      ℝ D0 (move j) (b j)
      (fun t => (hMove j).comp (measurable_const.prodMk measurable_id))
      (fun t p hp => (hInside j t p hp).1)
      (moveBound j) (matrixBound j) (hBounds j).1 (hBounds j).2
      (hDom j) (fun t p hp => (hInside j t p hp).2) (hB j) (hMove j)
  choose KΩ hRead hNorm hLocal hFactor using supply
  let Omega (j : ℕ) : X →L[ℝ] Lp F 2 μ := (KΩ j).comp value
  have hCompact (j : ℕ) : IsCompactOperator (Omega j : X → Lp F 2 μ) :=
    (hFactor j X value JK hJK hJKval).2
  let C := (D0 univ).toReal * (wmax / wmin) * ‖value‖
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hNormOmega (j : ℕ) : ‖Omega j‖ ≤ C * (moveBound j * matrixBound j) := by
    calc
      ‖Omega j‖ ≤ ‖KΩ j‖ * ‖value‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ((D0 univ).toReal * moveBound j * matrixBound j * (wmax / wmin)) * ‖value‖ :=
        mul_le_mul_of_nonneg_right (hNorm j) (ContinuousLinearMap.opNorm_nonneg value)
      _ = C * (moveBound j * matrixBound j) := by dsimp [C]; ring
  have hNormSum : Summable (fun j => ‖Omega j‖) :=
    Summable.of_nonneg_of_le
      (f := fun j : ℕ => C * (moveBound j * matrixBound j))
      (g := fun j : ℕ => ‖Omega j‖)
      (fun j => ContinuousLinearMap.opNorm_nonneg (Omega j)) hNormOmega (hSum.mul_left C)
  have hOperatorSum : Summable Omega := Summable.of_norm (f := Omega) hNormSum
  refine ⟨Omega, ?_, hCompact, hNormSum, ?_⟩
  · intro j x
    filter_upwards [hRead j (value x)] with p hp
    change KΩ j (value x) p = body j (value x) p
    rw [hp]
    by_cases h : p ∈ Kbody
    · simp only [body, if_pos h, Set.indicator_of_mem h]
      apply integral_congr_ae
      exact Eventually.of_forall fun t => by
        dsimp only
        rw [if_pos (hInside j t p h).1]
    · simp only [body, if_neg h, Set.indicator_of_notMem h, integral_zero]
  · apply isCompactOperator_of_tendsto hOperatorSum.hasSum.tendsto_sum_nat
    exact Eventually.of_forall fun n =>
      (compactOperator (RingHom.id ℝ) X (Lp F 2 μ)).sum_mem fun j _ => hCompact j

theorem exact_compact_difference
    {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (P₀ Pa Dfreeze Z : X →L[ℝ] Y) (Omega : ℕ → X →L[ℝ] Y)
    (hDifference : Pa - P₀ = Dfreeze)
    (hFreeze : IsCompactOperator (Dfreeze : X → Y))
    (hZ : IsCompactOperator (Z : X → Y))
    (hOmega : ∀ j, IsCompactOperator (Omega j : X → Y))
    (hSum : Summable (fun j => ‖Omega j‖)) :
    let C := Dfreeze + Z + ∑' j, Omega j
    let Q := Pa + Z + ∑' j, Omega j
    Q - P₀ = C ∧ IsCompactOperator (C : X → Y) := by
  intro C Q
  have hsumOperators : Summable Omega := Summable.of_norm (f := Omega) hSum
  have hCompactSum : IsCompactOperator ((∑' j, Omega j : X →L[ℝ] Y) : X → Y) := by
    apply isCompactOperator_of_tendsto hsumOperators.hasSum.tendsto_sum_nat
    exact Eventually.of_forall fun n =>
      (compactOperator (RingHom.id ℝ) X Y).sum_mem fun j _ => hOmega j
  constructor
  · dsimp [C, Q]
    rw [← hDifference]
    abel
  · exact (hFreeze.add hZ).add hCompactSum

end KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmPRO002Compact
