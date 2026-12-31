import KnotHolonomy.ProofExecution20261113.OriginalASDRelativePhysicalHilbertFrequencyContinuation

noncomputable section
open Set Filter Function MeasureTheory
open scoped _root_.Topology MeasureTheory InnerProductSpace

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRelativePhysicalPairingAndSliceIndependence

universe u v

open OriginalASDRelativePhysicalHilbertFrequencyContinuation
  (same_spatial_graph_with_bounded_relative_zeroth_order_term_has_unique_continuation)

private theorem nonzero_at_every_slice
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {D : Type v} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (i T : D →L[ℝ] H) (B : ℝ → H →L[ℝ] H) (C : ℝ) (f df : ℝ → D)
    (hC : 0 ≤ C) (hi : Function.Injective i)
    (hT : ∀ x y : D, inner ℝ (T x) (i y) = inner ℝ (i x) (T y))
    (hBound : ∀ t, ‖B t‖ ≤ C) (hDeriv : ∀ t, HasDerivAt f (df t) t)
    (hEquation : ∀ t, i (df t) = T (f t) + B t (i (f t)))
    (hNonzero : ∃ s, f s ≠ 0) (t : ℝ) : i (f t) ≠ 0 := by
  rcases hNonzero with ⟨s, hs⟩
  intro ht
  let a := min s t - 1
  let b := max s t + 1
  have hsLeft : a < s := by dsimp [a]; linarith [min_le_left s t]
  have hsRight : s < b := by dsimp [b]; linarith [le_max_left s t]
  have htLeft : a < t := by dsimp [a]; linarith [min_le_right s t]
  have htRight : t < b := by dsimp [b]; linarith [le_max_right s t]
  have hCont : Continuous f := continuous_iff_continuousAt.mpr
    (fun r => (hDeriv r).continuousAt)
  have hZero := same_spatial_graph_with_bounded_relative_zeroth_order_term_has_unique_continuation
    H D i T B a b C f df (hsLeft.trans hsRight) hC hi hT hCont.continuousOn
    (fun r _ => ⟨hDeriv r, hBound r, hEquation r⟩)
    ⟨t, ⟨htLeft.le, htRight.le⟩, ht⟩
  exact hs (hZero s ⟨hsLeft.le, hsRight.le⟩)

private theorem constant_pairing_eq_zero
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {V Ψ : ℝ → H} {c : ℝ}
    (hConst : ∀ t, inner ℝ (Ψ t) (V t) = c)
    (hDecay : (MemLp V 2 volume ∧ MemLp Ψ 2 volume) ∨
      Tendsto (fun t => inner ℝ (Ψ t) (V t)) atTop (𝓝 0)) : c = 0 := by
  have hPair : (fun t => inner ℝ (Ψ t) (V t)) = fun _ => c := funext hConst
  rcases hDecay with ⟨hV, hΨ⟩ | hLimit
  · have hInt : Integrable (fun t => inner ℝ (Ψ t) (V t)) volume := by
      refine (L2.integrable_inner (𝕜 := ℝ) (hΨ.toLp Ψ) (hV.toLp V)).congr ?_
      filter_upwards [hΨ.coeFn_toLp, hV.coeFn_toLp] with t htΨ htV
      change inner ℝ ((hΨ.toLp Ψ) t) ((hV.toLp V) t) = _
      rw [htΨ, htV]
    rw [hPair] at hInt
    rcases integrable_const_iff.mp hInt with hc | hFinite
    · exact hc
    · let _ : IsFiniteMeasure (volume : Measure ℝ) := hFinite
      have hFiniteUniv := measure_lt_top (volume : Measure ℝ) (univ : Set ℝ)
      rw [Real.volume_univ] at hFiniteUniv
      exact (lt_irrefl _ hFiniteUniv).elim
  · rw [hPair] at hLimit
    exact tendsto_nhds_unique tendsto_const_nhds hLimit

private theorem normalized_slice_coordinates
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y : H) (hx : x ≠ 0) (hy : y ≠ 0) (hyx : inner ℝ y x = 0) :
    LinearIndependent ℝ (fun j : Fin 2 => ![x, y] j) ∧
      ∃ L : H →L[ℝ] EuclideanSpace ℝ (Fin 2),
        (∀ z : H, L z 0 = inner ℝ x z / ‖x‖ ^ 2 ∧
          L z 1 = inner ℝ y z / ‖y‖ ^ 2) ∧
        L x = EuclideanSpace.basisFun (Fin 2) ℝ 0 ∧
        L y = EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
  let coordinates : Fin 2 → H →L[ℝ] ℝ :=
    ![(‖x‖ ^ 2)⁻¹ • innerSL ℝ x, (‖y‖ ^ 2)⁻¹ • innerSL ℝ y]
  let L : H →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi coordinates)
  have hCoordinates (z : H) : L z 0 = inner ℝ x z / ‖x‖ ^ 2 ∧
      L z 1 = inner ℝ y z / ‖y‖ ^ 2 := by
    change coordinates 0 z = _ ∧ coordinates 1 z = _
    simp [coordinates, div_eq_mul_inv, mul_comm]
  have hxNorm : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hx)
  have hyNorm : ‖y‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hy)
  have hxy : inner ℝ x y = 0 := (real_inner_comm y x).trans hyx
  have hLx : L x = EuclideanSpace.basisFun (Fin 2) ℝ 0 := by
    apply PiLp.ext
    intro j
    fin_cases j
    · change L x 0 = EuclideanSpace.basisFun (Fin 2) ℝ 0 0
      rw [(hCoordinates x).1, real_inner_self_eq_norm_sq, div_self hxNorm]
      simp
    · change L x 1 = EuclideanSpace.basisFun (Fin 2) ℝ 0 1
      rw [(hCoordinates x).2, hyx, zero_div]
      simp
  have hLy : L y = EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    apply PiLp.ext
    intro j
    fin_cases j
    · change L y 0 = EuclideanSpace.basisFun (Fin 2) ℝ 1 0
      rw [(hCoordinates y).1, hxy, zero_div]
      simp
    · change L y 1 = EuclideanSpace.basisFun (Fin 2) ℝ 1 1
      rw [(hCoordinates y).2, real_inner_self_eq_norm_sq, div_self hyNorm]
      simp
  have hImages : L.toLinearMap ∘ (fun j : Fin 2 => ![x, y] j) =
      fun j => EuclideanSpace.basisFun (Fin 2) ℝ j := by
    funext j
    fin_cases j
    · exact hLx
    · exact hLy
  have hIndependent : LinearIndependent ℝ (L.toLinearMap ∘ (fun j : Fin 2 => ![x, y] j)) := by
    rw [hImages]
    exact (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.linearIndependent
  exact ⟨LinearIndependent.of_comp L.toLinearMap hIndependent, L, hCoordinates, hLx, hLy⟩

theorem physical_velocity_and_dual_have_zero_pairing_and_independent_slice_values :
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
        (D : Type v) [NormedAddCommGroup D] [NormedSpace ℝ D]
        (i T : D →L[ℝ] H) (B : ℝ → H →L[ℝ] H) (C : ℝ)
        (v w dv dw : ℝ → D),
      0 ≤ C → Function.Injective i →
      (∀ x y : D, inner ℝ (T x) (i y) = inner ℝ (i x) (T y)) →
      (∀ t x y, inner ℝ (B t x) y = inner ℝ x (B t y)) →
      (∀ t, ‖B t‖ ≤ C) →
      (∀ t, HasDerivAt v (dv t) t ∧ HasDerivAt w (dw t) t ∧
        i (dv t) = T (v t) + B t (i (v t)) ∧
        i (dw t) = -(T (w t) + B t (i (w t)))) →
      let V := fun t => i (v t);
      let Ψ := fun t => i (w t);
      let pair := fun t => inner ℝ (Ψ t) (V t);
      (∀ t, pair t = pair 0) ∧
      ((∃ a, v a ≠ 0) → (∃ a, w a ≠ 0) →
        ((MemLp V 2 volume ∧ MemLp Ψ 2 volume) ∨ Tendsto pair atTop (𝓝 0)) →
        ∀ t : ℝ,
          pair t = 0 ∧
          V t ≠ 0 ∧ Ψ t ≠ 0 ∧
          LinearIndependent ℝ (fun j : Fin 2 => ![V t, Ψ t] j) ∧
          ∃ L : H →L[ℝ] (EuclideanSpace ℝ (Fin 2)),
            (∀ x : H, L x 0 = inner ℝ (V t) x / ‖V t‖ ^ 2 ∧
              L x 1 = inner ℝ (Ψ t) x / ‖Ψ t‖ ^ 2) ∧
            L (V t) = EuclideanSpace.basisFun (Fin 2) ℝ 0 ∧
            L (Ψ t) = EuclideanSpace.basisFun (Fin 2) ℝ 1) := by
  intro H _ _ D _ _ i T B C v w dv dw hC hi hT hB hBound hGraph V Ψ pair
  have hMapDeriv {f : ℝ → D} {f' : D} {t : ℝ} (hf : HasDerivAt f f' t) :
      HasDerivAt (fun r => i (f r)) (i f') t := by
    change HasDerivAt (i ∘ f) (i f') t
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      one_smul] using (i.hasFDerivAt.comp t hf.hasFDerivAt).hasDerivAt
  have hPairDeriv (t : ℝ) : HasDerivAt pair 0 t := by
    obtain ⟨hv, hw, hV, hΨ⟩ := hGraph t
    have hDerivative := HasDerivAt.inner ℝ (hMapDeriv hw) (hMapDeriv hv)
    change HasDerivAt pair
      (inner ℝ (i (w t)) (i (dv t)) + inner ℝ (i (dw t)) (i (v t))) t at hDerivative
    -- Symmetry cancels both the fixed graph term and the time-dependent bounded term.
    rwa [hV, hΨ, inner_add_right, inner_neg_left, inner_add_left,
      hT (w t) (v t), hB t (i (w t)) (i (v t)), add_neg_cancel] at hDerivative
  have hConst (t : ℝ) : pair t = pair 0 :=
    is_const_of_deriv_eq_zero (fun r => (hPairDeriv r).differentiableAt)
      (fun r => (hPairDeriv r).deriv) t 0
  refine ⟨hConst, ?_⟩
  intro hv hw hDecay t
  have hPairZero : pair t = 0 := (hConst t).trans
    (constant_pairing_eq_zero (V := V) (Ψ := Ψ) hConst hDecay)
  have hVnz : V t ≠ 0 :=
    nonzero_at_every_slice i T B C v dv hC hi hT hBound
      (fun r => (hGraph r).1) (fun r => (hGraph r).2.2.1) hv t
  have hNegSymm (x y : D) : inner ℝ ((-T) x) (i y) = inner ℝ (i x) ((-T) y) := by
    simpa only [neg_apply, inner_neg_left, inner_neg_right] using
      congrArg Neg.neg (hT x y)
  have hΨnz : Ψ t ≠ 0 :=
    nonzero_at_every_slice i (-T) (fun r => -B r) C w dw hC hi hNegSymm
      (fun r => by simpa only [norm_neg] using hBound r) (fun r => (hGraph r).2.1)
      (fun r => by simpa only [neg_apply, neg_add] using (hGraph r).2.2.2)
      hw t
  exact ⟨hPairZero, hVnz, hΨnz, normalized_slice_coordinates (V t) (Ψ t) hVnz hΨnz hPairZero⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDRelativePhysicalPairingAndSliceIndependence
