import KnotHolonomy.ProofExecution20261113.OriginalFullAxisOverlapRellich

noncomputable section

open Set MeasureTheory
open scoped Topology ContDiff ENNReal BigOperators

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalScalarHodgeHasItsActualCompactRestriction

universe u v w

abbrev E4 := EuclideanSpace ℝ (Fin 4)
abbrev AxisSplit := E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ)

def chartMeasure (U : Set E4) (ρ : E4 → ℝ) : Measure E4 :=
  ((volume : Measure E4).withDensity (fun x => ENNReal.ofReal (ρ x))).restrict U

def axisSet (split : AxisSplit) : Set E4 :=
  {x | (WithLp.ofLp (split x)).2 = 0}

def IsScalarChartRead
    (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (split : AxisSplit) (U K : Set E4) (ρ : E4 → ℝ)
    (J : X →L[ℝ] Lp ℝ 2 (chartMeasure U ρ)) : Prop :=
  let V := (volume : Measure E4)
  let μ := chartMeasure U ρ
  let Ball := Metric.closedBall (0 : X) 1
  IsOpen U ∧ IsCompact K ∧ K ⊆ U ∧
    Measurable ρ ∧ ContinuousOn ρ U ∧ (∀ x ∈ U, 0 < ρ x) ∧
    ∃ (f : Ball → E4 → ℝ) (g : Ball → Fin 4 → E4 → ℝ),
      (∀ a, Function.support (f a) ⊆ K ∧ ∀ i, Function.support (g a i) ⊆ K) ∧
      (∀ a, MemLp (f a) 2 V ∧ ∀ i, MemLp (g a i) 2 V) ∧
      (∀ (a : Ball) (i : Fin 4) (φ : E4 → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ U \ axisSet split →
        Integrable (fun x => φ x * g a i x) V ∧
        Integrable (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1) * f a x) V ∧
        (∫ x, φ x * g a i x ∂V) =
          -(∫ x, fderiv ℝ φ x (EuclideanSpace.single i 1) * f a x ∂V)) ∧
      ∃ (hf : ∀ a, MemLp (f a) 2 μ) (hg : ∀ a i, MemLp (g a i) 2 μ) (M : ℝ),
        0 ≤ M ∧
        (∀ a, ‖(hf a).toLp (f a)‖ + ∑ i : Fin 4, ‖(hg a i).toLp (g a i)‖ ≤ M) ∧
        (∀ a, J a.1 = (hf a).toLp (f a))

def ExpectedScalarChartCompact : Prop :=
  ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (split : AxisSplit) (U K : Set E4) (ρ : E4 → ℝ)
    (J : X →L[ℝ] Lp ℝ 2 (chartMeasure U ρ)),
    IsScalarChartRead X split U K ρ J →
    IsCompactOperator (J : X → Lp ℝ 2 (chartMeasure U ρ))

def ExpectedSameFiniteRestrictionCompact : Prop :=
  ∀ (X : Type u) (Y : Type v) (I : Type w) [Fintype I]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y],
    ∀ (split : I → AxisSplit) (U K : I → Set E4) (ρ : I → E4 → ℝ),
      ∀ (J : (i : I) → Fin 3 → X →L[ℝ] Lp ℝ 2 (chartMeasure (U i) (ρ i)))
        (R : (i : I) → Fin 3 → Lp ℝ 2 (chartMeasure (U i) (ρ i)) →L[ℝ] Y)
        (restriction : X →L[ℝ] Y),
        (∀ i j, IsScalarChartRead X (split i) (U i) (K i) (ρ i) (J i j)) →
        (∀ x, restriction x = ∑ i : I, ∑ j : Fin 3, R i j (J i j x)) →
        (∀ i j, IsCompactOperator (J i j : X → Lp ℝ 2 (chartMeasure (U i) (ρ i)))) ∧
        IsCompactOperator (restriction : X → Y)

set_option maxHeartbeats 1400000

open KnotHolonomy.ProofExecution20261113.OriginalFullAxisOverlapRellich
  (original_full_axis_graph_cutoff_readout_is_compact
    actual_finite_overlap_read_multiply_return_remainder_is_compact)

private abbrev ChartCoordinates := EuclideanSpace ℂ (Fin 2 × Fin 2)

private def insertScalar : ℝ →L[ℝ] ChartCoordinates :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (0, 0) (1 : ℂ))

private def scalarCoordinate : ChartCoordinates →L[ℝ] ℂ :=
  PiLp.proj 2 (fun _ : Fin 2 × Fin 2 => ℂ) (𝕜 := ℝ) (0, 0)

private def readReal : ChartCoordinates →L[ℝ] ℝ := Complex.reCLM.comp scalarCoordinate

private def readImaginary : ChartCoordinates →L[ℝ] ℝ := Complex.imCLM.comp scalarCoordinate

private theorem insertScalar_apply (r : ℝ) :
    insertScalar r = EuclideanSpace.single (0, 0) (r : ℂ) := by
  ext1 i
  by_cases hi : i = ((0, 0) : Fin 2 × Fin 2)
  · subst i
    simp [insertScalar, ContinuousLinearMap.smulRight_apply,
      Complex.real_smul]
  · simp [insertScalar, ContinuousLinearMap.smulRight_apply, hi]

private theorem readReal_insertScalar (r : ℝ) : readReal (insertScalar r) = r := by
  rw [insertScalar_apply]
  change (EuclideanSpace.single (0, 0) (r : ℂ) (0, 0)).re = r
  simp

private theorem inner_insertScalar_real (z : ChartCoordinates) (r : ℝ) :
    RCLike.re (inner ℂ z (insertScalar r)) = readReal z * r := by
  rw [insertScalar_apply, EuclideanSpace.inner_single_right]
  change ((r : ℂ) * star (z (0, 0))).re = (z (0, 0)).re * r
  simp [Complex.mul_re, mul_comm]

private theorem inner_insertScalar_imaginary (z : ChartCoordinates) (r : ℝ) :
    RCLike.im (inner ℂ z (insertScalar r)) = -(readImaginary z * r) := by
  rw [insertScalar_apply, EuclideanSpace.inner_single_right]
  change ((r : ℂ) * star (z (0, 0))).im = -((z (0, 0)).im * r)
  simp [Complex.mul_im, mul_comm]

private theorem support_comp_linear_map {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (L : A →L[ℝ] B) (f : E4 → A) :
    Function.support (L ∘ f) ⊆ Function.support f := by
  intro x hx
  change L (f x) ≠ 0 at hx
  change f x ≠ 0
  intro hz
  exact hx (by rw [hz, map_zero])

private theorem compLpL_toLp {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {μ : Measure E4} (L : A →L[ℝ] B)
    {f : E4 → A} (hf : MemLp f 2 μ) :
    L.compLpL 2 μ (hf.toLp f) = (L.comp_memLp' hf).toLp (L ∘ f) := by
  apply Lp.ext
  filter_upwards [L.coeFn_compLpL (hf.toLp f), hf.coeFn_toLp,
    (L.comp_memLp' hf).coeFn_toLp] with x hL hf' hLf
  rw [hL, hf', hLf, Function.comp_apply]

private theorem readReal_insertScalar_Lp (μ : Measure E4) (h : Lp ℝ 2 μ) :
    readReal.compLpL 2 μ (insertScalar.compLpL 2 μ h) = h := by
  apply Lp.ext
  filter_upwards [readReal.coeFn_compLpL (insertScalar.compLpL 2 μ h),
    insertScalar.coeFn_compLpL h] with x hre hin
  rw [hre, hin, readReal_insertScalar]

private theorem integrable_inner_insertScalar {V : Measure E4} (z : E4 → ChartCoordinates)
    (f : E4 → ℝ) (hre : Integrable (fun x => readReal (z x) * f x) V)
    (him : Integrable (fun x => readImaginary (z x) * f x) V) :
    Integrable (fun x => inner ℂ (z x) (insertScalar (f x))) V := by
  apply memLp_one_iff_integrable.mp
  apply memLp_re_im_iff.mp
  constructor
  · exact memLp_one_iff_integrable.mpr (by simpa only [inner_insertScalar_real] using hre)
  · exact memLp_one_iff_integrable.mpr (by simpa only [inner_insertScalar_imaginary] using him.fun_neg)

theorem the_same_scalar_chart_read_is_actually_compact : ExpectedScalarChartCompact.{u} := by
  intro X _ _ split U K ρ J hread
  obtain ⟨hU, hK, hKU, hρ, hcρ, hpρ, f, g, hs, hv, hweak, hf, hg, M, hM, hnorm, hJ⟩ := hread
  let V := (volume : Measure E4)
  let μ := chartMeasure U ρ
  let Ball := Metric.closedBall (0 : X) 1
  let basis (i : Fin 4) := EuclideanSpace.single i (1 : ℝ)
  let F (a : Ball) : E4 → ChartCoordinates := insertScalar ∘ f a
  let G (a : Ball) (i : Fin 4) : E4 → ChartCoordinates := insertScalar ∘ g a i
  let liftedJ : X →L[ℝ] Lp ChartCoordinates 2 μ := (insertScalar.compLpL 2 μ).comp J
  have support (a : Ball) :
      Function.support (F a) ⊆ K ∧ ∀ i, Function.support (G a i) ⊆ K :=
    ⟨(support_comp_linear_map insertScalar (f a)).trans (hs a).1,
      fun i => (support_comp_linear_map insertScalar (g a i)).trans ((hs a).2 i)⟩
  have volumeLp (a : Ball) : MemLp (F a) 2 V ∧ ∀ i, MemLp (G a i) 2 V :=
    ⟨insertScalar.comp_memLp' (hv a).1, fun i => insertScalar.comp_memLp' ((hv a).2 i)⟩
  have weightedF (a : Ball) : MemLp (F a) 2 μ := insertScalar.comp_memLp' (hf a)
  have weightedG (a : Ball) (i : Fin 4) : MemLp (G a i) 2 μ := insertScalar.comp_memLp' (hg a i)

  have weak (a : Ball) (i : Fin 4) (φ : E4 → ChartCoordinates)
      (hφ : ContDiff ℝ ∞ φ) (compactφ : HasCompactSupport φ)
      (inside : tsupport φ ⊆ U \ axisSet split) :
      Integrable (fun x => inner ℂ (φ x) (G a i x)) V ∧
      Integrable (fun x => inner ℂ (fderiv ℝ φ x (basis i)) (F a x)) V ∧
      (∫ x, inner ℂ (φ x) (G a i x) ∂V) =
        -(∫ x, inner ℂ (fderiv ℝ φ x (basis i)) (F a x) ∂V) := by
    have coordinateRow (P : ChartCoordinates →L[ℝ] ℝ) :
        Integrable (fun x => P (φ x) * g a i x) V ∧
        Integrable (fun x => P (fderiv ℝ φ x (basis i)) * f a x) V ∧
        (∫ x, P (φ x) * g a i x ∂V) =
          -(∫ x, P (fderiv ℝ φ x (basis i)) * f a x ∂V) := by
      have projectedSupport : tsupport (P ∘ φ) ⊆ tsupport φ :=
        closure_mono (support_comp_linear_map P φ)
      have projectedDerivative (x : E4) :
          fderiv ℝ (P ∘ φ) x (basis i) = P (fderiv ℝ φ x (basis i)) := by
        rw [fderiv_comp x P.differentiableAt (hφ.differentiable (by simp) x),
          P.fderiv, ContinuousLinearMap.comp_apply]
      simpa only [Function.comp_apply, ← projectedDerivative] using
        hweak a i (P ∘ φ) (P.contDiff.comp hφ) (compactφ.comp_left P.map_zero)
          (projectedSupport.trans inside)
    have realRow := coordinateRow readReal
    have imaginaryRow := coordinateRow readImaginary
    have hleft : Integrable (fun x => inner ℂ (φ x) (G a i x)) V :=
      integrable_inner_insertScalar φ (g a i) realRow.1 imaginaryRow.1
    have hright : Integrable (fun x => inner ℂ (fderiv ℝ φ x (basis i)) (F a x)) V :=
      integrable_inner_insertScalar (fun x => fderiv ℝ φ x (basis i)) (f a)
        realRow.2.1 imaginaryRow.2.1
    refine ⟨hleft, hright, ?_⟩
    apply Complex.ext
    · change RCLike.re (∫ x, inner ℂ (φ x) (G a i x) ∂V) =
        RCLike.re (-(∫ x, inner ℂ (fderiv ℝ φ x (basis i)) (F a x) ∂V))
      rw [map_neg, ← integral_re hleft, ← integral_re hright]
      simpa only [F, G, Function.comp_apply, inner_insertScalar_real] using realRow.2.2
    · change RCLike.im (∫ x, inner ℂ (φ x) (G a i x) ∂V) =
        RCLike.im (-(∫ x, inner ℂ (fderiv ℝ φ x (basis i)) (F a x) ∂V))
      rw [map_neg, ← integral_im hleft, ← integral_im hright]
      simp only [F, G, Function.comp_apply, inner_insertScalar_imaginary, integral_neg]
      exact congrArg Neg.neg imaginaryRow.2.2

  have weightedBound (a : Ball) :
      ‖(weightedF a).toLp (F a)‖ + ∑ i : Fin 4, ‖(weightedG a i).toLp (G a i)‖ ≤
        ‖insertScalar‖ * M := by
    have hfBound : ‖(weightedF a).toLp (F a)‖ ≤ ‖insertScalar‖ * ‖(hf a).toLp (f a)‖ := by
      rw [← compLpL_toLp insertScalar (hf a)]
      exact insertScalar.norm_compLp_le _
    have hgBound (i : Fin 4) :
        ‖(weightedG a i).toLp (G a i)‖ ≤ ‖insertScalar‖ * ‖(hg a i).toLp (g a i)‖ := by
      rw [← compLpL_toLp insertScalar (hg a i)]
      exact insertScalar.norm_compLp_le _
    calc
      _ ≤ ‖insertScalar‖ * ‖(hf a).toLp (f a)‖ +
          ∑ i : Fin 4, ‖insertScalar‖ * ‖(hg a i).toLp (g a i)‖ :=
        add_le_add hfBound (Finset.sum_le_sum fun i _ => hgBound i)
      _ = ‖insertScalar‖ * (‖(hf a).toLp (f a)‖ + ∑ i : Fin 4, ‖(hg a i).toLp (g a i)‖) := by
        rw [mul_add, Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hnorm a) (norm_nonneg _)
  have liftedRepresentative (a : Ball) : liftedJ a.1 = (weightedF a).toLp (F a) := by
    change insertScalar.compLpL 2 μ (J a.1) = _
    rw [hJ a]
    exact compLpL_toLp insertScalar (hf a)

  have fullAxis := original_full_axis_graph_cutoff_readout_is_compact
    X split U K ρ hU hK hKU hρ hcρ hpρ liftedJ F G support volumeLp weak
    weightedF weightedG (‖insertScalar‖ * M) (mul_nonneg (norm_nonneg _) hM)
    weightedBound liftedRepresentative
  have readBack := fullAxis.2 (Lp ℝ 2 μ) (readReal.compLpL 2 μ)
  change IsCompactOperator
    (fun x : X => readReal.compLpL 2 μ (insertScalar.compLpL 2 μ (J x))) at readBack
  simpa only [readReal_insertScalar_Lp] using readBack

theorem the_same_finite_scalar_restriction_is_actually_compact :
    ExpectedSameFiniteRestrictionCompact.{u, v, w} := by
  classical
  intro X Y I _ _ _ _ _ split U K ρ J R restriction hread hreconstruct
  have chartCompact (i : I) (j : Fin 3) :
      IsCompactOperator (J i j : X → Lp ℝ 2 (chartMeasure (U i) (ρ i))) :=
    the_same_scalar_chart_read_is_actually_compact X (split i) (U i) (K i) (ρ i) (J i j) (hread i j)
  let L (k : I × Fin 3) : Type := Lp ℝ 2 (chartMeasure (U k.1) (ρ k.1))
  let read (k : I × Fin 3) : X →L[ℝ] L k := J k.1 k.2
  let returnToTarget (k : I × Fin 3) : L k →L[ℝ] Y := R k.1 k.2
  let identity (k : I × Fin 3) : L k →L[ℝ] L k := ContinuousLinearMap.id ℝ (L k)
  have sameFiniteSum (x : X) :
      restriction x = ∑ k : I × Fin 3, (1 : ℝ) •
        ((returnToTarget k).comp ((identity k).comp ((identity k).comp (read k)))) x := by
    calc
      _ = ∑ i : I, ∑ j : Fin 3, R i j (J i j x) := hreconstruct x
      _ = ∑ k : I × Fin 3, R k.1 k.2 (J k.1 k.2 x) := (Fintype.sum_prod_type (fun k : I × Fin 3 => R k.1 k.2 (J k.1 k.2 x))).symm
      _ = _ := by simp [read, returnToTarget, identity]
  refine ⟨chartCompact, ?_⟩
  exact (actual_finite_overlap_read_multiply_return_remainder_is_compact
    X Y (I × Fin 3) L read identity identity returnToTarget (fun k => chartCompact k.1 k.2)).2
      (fun _ => 1) restriction sameFiniteSum

end KnotHolonomy.ProofExecution20261113.OriginalScalarHodgeHasItsActualCompactRestriction
