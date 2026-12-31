import KnotHolonomy.ProofExecution20261113.OriginalOrderedProductsRecoverTheFourthJetWithFiveOddPowers

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 32768
set_option synthInstance.maxHeartbeats 6700000
set_option maxHeartbeats 1510000000
set_option synthInstance.maxSize 8100

open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.ProofExecution20261113 Module
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open private end_orders_add end_star_slots endRank frobenius_star
  original_smooth_end_tensor_star from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualGaugeGroupFromItsPositiveEndJets
open private OrderedSplit OrderedSplit.left OrderedSplit.right splits from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeBracketHasExactAllOrderOrderedLeibniz
open private originalEndMultiplication from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndProductAndBorelJets
open private blockProduct_append from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeBracketTensorHasItsLiteralFirstCovariantLeibnizRule
open private measured_limit bounded_limit measured_difference measured_product_bounded_left
  measured_linear_map bounded_linear_map from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActionEndJetLimits
open KnotHolonomy.ProofExecution20261113.OriginalOrderedProductsRecoverTheFourthJetWithFiveOddPowers
open private Section0 Smooth0 Block R mul Limits split mul_read limits_mul limits_sub from
  KnotHolonomy.ProofExecution20261113.OriginalOrderedProductsRecoverTheFourthJetWithFiveOddPowers

namespace KnotHolonomy.ProofExecution20261113.OriginalTheFiveOddProductsRecoverAllFourGaugeJetLimits

universe u

private theorem mixed_even_odd.{p₁,x₁}
    {P : Type p₁} {X : Type x₁} [MeasurableSpace P] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (μ : Measure P)
    (a : ℕ → P → ℝ) (ha : bounded_limit μ a)
    (f : ℕ → ℕ → P → X) (hf : ∀ i, measured_limit μ 2 (f (2*i+1)))
    (h : ∀ n p, f 0 n p =
      (315/128 : ℝ) • ((a n p) ^ 1 • f 1 n p) - (420/128 : ℝ) • ((a n p) ^ 3 • f 3 n p) +
      (378/128 : ℝ) • ((a n p) ^ 5 • f 5 n p) - (180/128 : ℝ) • ((a n p) ^ 7 • f 7 n p) +
      (35/128 : ℝ) • ((a n p) ^ 9 • f 9 n p)) :
    measured_limit μ 2 (f 0) := by
  have sm (c : ℝ) (i : ℕ) :
      measured_limit μ 2 (fun n q => c • ((a n q) ^ (2*i+1) • f (2*i+1) n q)) := by
    obtain ⟨C,A,hC,hA,hm,hAb,hab,hlim⟩ := ha
    have hb : bounded_limit μ (fun n q => c * (a n q) ^ (2*i+1)) := by
      refine ⟨‖c‖ * C ^ (2*i+1),fun q => c * (A q) ^ (2*i+1),by positivity,
        aestronglyMeasurable_const.mul (hA.pow _),
        fun n => aestronglyMeasurable_const.mul ((hm n).pow _),?_,?_,?_⟩
      · filter_upwards [hAb] with q hq
        rw [norm_mul,norm_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hq _) (norm_nonneg _)
      · intro n
        filter_upwards [hab n] with q hq
        rw [norm_mul,norm_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hq _) (norm_nonneg _)
      filter_upwards [hlim] with q hq
      exact tendsto_const_nhds.mul (hq.pow _)
    simp only [smul_smul]
    exact measured_product_bounded_left μ (ContinuousLinearMap.lsmul ℝ ℝ) hb (hf i)
  have add {v w : ℕ → P → X} (hv : measured_limit μ 2 v) (hw : measured_limit μ 2 w) :
      measured_limit μ 2 (fun n q => v n q + w n q) := by
    obtain ⟨v',V,hv',hvq⟩ := hv
    obtain ⟨w',W,hw',hwq⟩ := hw
    refine ⟨fun n => v' n + w' n,V+W,hv'.add hw',?_⟩
    intro n
    filter_upwards [Lp.coeFn_add (v' n) (w' n),hvq n,hwq n] with q hq h1 h2
    exact hq.trans (congrArg₂ (· + ·) h1 h2)
  have he := funext fun n => funext fun p => h n p
  rw [he]
  exact add (measured_difference μ _ _ (add (measured_difference μ _ _
    (sm (315/128) 0) (sm (420/128) 1)) (sm (378/128) 2)) (sm (180/128) 3)) (sm (35/128) 4)

section

variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk ν omega)

private theorem mul_at (x y : Section0 S) (q : ASDGeometry.Complement S.completion)
    (v : S.bundle.Fiber q) :
    ASDAdjoint.FrobeniusEnd.toEnd _ (mul S x y q 0) v =
      ASDAdjoint.FrobeniusEnd.toEnd _ (x q 0) (ASDAdjoint.FrobeniusEnd.toEnd _ (y q 0) v) := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let z : Fin 0 → TangentSpace (𝓡 4) q := 0
  have e : Fin.append z z = z := funext fun i => Fin.elim0 i
  have h := blockProduct_append (originalEndMultiplication (S.bundle.Fiber q)) (x q) (y q) z z
  rw [e] at h
  change ASDAdjoint.FrobeniusEnd.toEnd _ (mul S x y q z) v = _
  exact congrArg (fun T => ASDAdjoint.FrobeniusEnd.toEnd (S.bundle.Fiber q) T v) h

private theorem ext0 {x y : Section0 S}
    (h : ∀ q : ASDGeometry.Complement S.completion, ∀ v : S.bundle.Fiber q,
      ASDAdjoint.FrobeniusEnd.toEnd _ (x q 0) v = ASDAdjoint.FrobeniusEnd.toEnd _ (y q 0) v) :
    x = y := by
  funext q
  apply ContinuousMultilinearMap.ext
  intro z
  rw [Subsingleton.elim z 0]
  apply (ASDAdjoint.FrobeniusEnd.operatorEquiv (S.bundle.Fiber q)).injective
  apply ContinuousLinearMap.ext
  exact h q

private theorem mul_assoc0 (x y z : Section0 S) :
    mul S (mul S x y) z = mul S x (mul S y z) := by
  apply ext0 S
  intro q v
  rw [mul_at,mul_at,mul_at,mul_at]

/-- It suffices that D*L and D*D have measured limits. Neither D nor L
requires a positive-jet integrability assumption, even at a single index. -/
private theorem the_five_odd_products_control_the_same_four_normalized_slots
    (hG : S.GeometryConditions)
    (I : Section0 S) (hI : Smooth0 S I)
    (hi : ∀ x : Section0 S, mul S I x = x)
    (D L : ℕ → Section0 S)
    (hD : ∀ n, Smooth0 S (D n)) (hL : ∀ n, Smooth0 S (L n))
    (h1 : Limits S 4 (fun n => mul S (D n) (L n)))
    (h2 : Limits S 4 (fun n => mul S (D n) (D n))) :
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (a : ℕ → ASDGeometry.Complement S.completion → ℝ),
    bounded_limit S.measure a →
    (∀ n p, R S I 0 p = a n p • R S (D n) 0 p) →
    ∀ j, 0 < j → j ≤ 4 → measured_limit S.measure 2 (fun n => R S (L n) j) := by
  classical
  let _ : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro a ha h0 j hj hj4
  let T : ℕ → ℕ → Section0 S := fun m n =>
    Nat.rec (motive := fun _ => Section0 S) (L n) (fun _ x => mul S (D n) x) m
  have smooth (m n : ℕ) : Smooth0 S (T m n) := by
    induction m with
    | zero => exact hL n
    | succ m ih => exact (mul_read S _ _ (hD n) ih).1
  have odd (i : ℕ) : Limits S 4 (T (2*i+1)) := by
    induction i with
    | zero => exact h1
    | succ i ih =>
      have e : T (2*(i+1)+1) = fun n => mul S (mul S (D n) (D n)) (T (2*i+1) n) := by
        funext n
        rw [show 2*(i+1)+1 = (2*i+1)+1+1 by omega]
        exact (mul_assoc0 S (D n) (D n) (T (2*i+1) n)).symm
      rw [e]
      exact limits_mul S hG 4 (fun n => mul S (D n) (D n)) (T (2*i+1)) h2 ih
  apply mixed_even_odd S.measure a ha (fun m n => R S (T m n) j)
    (fun i => (odd i).2.2 j hj hj4)
  intro n p
  let G := fun (k m : ℕ) => R S (T m n) k p
  have hid (k m : ℕ) : G k m = ((splits k).map fun o => split k o
      (R S I (OrderedSplit.left o) p) (G (OrderedSplit.right o) m)).sum := by
    have h := (mul_read S I (T m n) hI (smooth m n)).2 k p
    rw [hi] at h
    exact h
  have hnext (k m : ℕ) : G k (m+1) = ((splits k).map fun o => split k o
      (R S (D n) (OrderedSplit.left o) p) (G (OrderedSplit.right o) m)).sum :=
    (mul_read S (D n) (T m n) (hD n) (smooth m n)).2 k p
  exact interpolation_from_ordered_products Block OrderedSplit splits
    (fun _ o => OrderedSplit.left o) (fun _ o => OrderedSplit.right o)
    (fun _ o => end_orders_add o) split (fun k => R S I k p) (fun k => R S (D n) k p)
    G (a n p) (h0 n p) hid hnext j hj4

private abbrev gauge (u : ASDConfiguration.SmoothGauge S.bundle) : Section0 S :=
  ASDWeightedGauge.gaugeTensor S.bundle (ASDWeightedGauge.ContinuousGauge.ofSmooth S.bundle u)

private abbrev star0 (x : Section0 S) : Section0 S :=
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  fun q => (frobenius_star (X := S.bundle.Fiber q)).compContinuousMultilinearMap (x q)

private theorem limits_star (m : ℕ) (x : ℕ → Section0 S) (hx : Limits S m x) :
    Limits S m (fun n => star0 S (x n)) := by
  let _ : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  let μ := S.measure
  let r := ASDWeightedGauge.endCoefficientDimension
  let b := ASDWeightedGauge.endCoefficientBasis
  have t (n : ℕ) := original_smooth_end_tensor_star S 0 (x n) (hx.1 n)
  have e (j : ℕ) : (fun n => R S (star0 S (x n)) j) =
      (fun n q => end_star_slots r (endRank j) b (R S (x n) j q)) :=
    funext fun n => funext fun q => (t n).2 j q
  refine ⟨fun n => (t n).1,?_,?_⟩
  · rw [e 0]
    exact bounded_linear_map μ (end_star_slots r (endRank 0) b) _ hx.2.1
  intro k hk hkm
  rw [e k]
  exact measured_linear_map μ 2 (end_star_slots r (endRank k) b) _ (hx.2.2 k hk hkm)

private theorem mul_zero (x y : Section0 S) (q : ASDGeometry.Complement S.completion) :
    mul S x y q 0 = originalEndMultiplication (S.bundle.Fiber q) (x q 0) (y q 0) := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let z : Fin 0 → TangentSpace (𝓡 4) q := 0
  have h := blockProduct_append (originalEndMultiplication (S.bundle.Fiber q)) (x q) (y q) z z
  rw [show Fin.append z z = z from funext fun i => Fin.elim0 i] at h
  exact h

private theorem smooth_scale (x : Section0 S) (hx : Smooth0 S x) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ f : ASDGeometry.Complement S.completion → ℝ,
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ f → Smooth0 S (fun q => f q • x q) := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.endGeometry.fiberBundle
  let _ := S.endGeometry.vectorBundle
  let _ := S.endGeometry.smoothBundle
  intro f hf
  apply (EndHigherCovariantJets.originalSmoothTensor_iff_local_evaluations
    S.bundle S.endGeometry _).mpr
  intro U hU X hX
  have h := (EndHigherCovariantJets.originalSmoothTensor_iff_local_evaluations
    S.bundle S.endGeometry x).mp hx U hU X hX
  exact hf.contMDiffOn.smul_section h

private theorem read_zero_scale (x y : Section0 S) (q : ASDGeometry.Complement S.completion)
    (a : ℝ) (h : x q 0 = a • y q 0) :
    R S x 0 q = a • R S y 0 q := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.endGeometry.fiberBundle
  let _ := S.endGeometry.vectorBundle
  let _ := S.endGeometry.smoothBundle
  have e : x q = a • y q := by
    apply ContinuousMultilinearMap.ext
    intro v
    rw [Subsingleton.elim v 0]
    exact h
  have r (z : Section0 S) := congrFun
    (EndTensorBorelReadout.weightedJet_zero_eq_original S.bundle S.endGeometry S.metricData.metric
      S.nativeEnd.val ASDWeightedGauge.endCoefficientBasis z) q
  exact (r x).trans (by rw [e,map_smul]; exact congrArg (a • ·) (r y).symm)

private theorem right_unitary (u : ASDConfiguration.SmoothGauge S.bundle)
    (q : ASDGeometry.Complement S.completion) (s : S.bundle.Fiber q) :
    ASDAdjoint.FrobeniusEnd.toEnd _ (mul S (gauge S u) (star0 S (gauge S u)) q 0) s = s := by
  let E := S.bundle
  let _ : NormedAddCommGroup (E.Fiber q) := FramedSU2Bundle.normedFiber E q
  let _ : InnerProductSpace ℂ (E.Fiber q) := FramedSU2Bundle.hermitianFiber E q
  let _ : FiniteDimensional ℂ (E.Fiber q) := ASDAdjoint.fiberFiniteDimensional E q
  let _ : CompleteSpace (E.Fiber q) := ASDAdjoint.fiberCompleteSpace E q
  have hs : ((u.map q).toContinuousLinearMap).adjoint = (u.map q).symm.toContinuousLinearMap := by
    symm
    apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
    intro t z
    have h := u.hermitian q ((u.map q).symm t) z
    change inner ℂ ((u.map q) ((u.map q).symm t)) (u.map q z) =
      inner ℂ ((u.map q).symm t) z at h
    rw [ContinuousLinearEquiv.apply_symm_apply] at h
    exact h.symm
  rw [mul_at]
  change u.map q (((u.map q).toContinuousLinearMap).adjoint s) = _
  rw [hs]
  exact (u.map q).apply_symm_apply s

end

/-- W is an arbitrary smooth unnormalized endomorphism. The actual proof of
orbifold admission is separate. No integral of the normalization derivatives,
or of any positive derivative of the resulting gauge, is assumed here. -/
theorem the_actual_gauge_normalized_by_a_bounded_scalar_has_the_same_four_positive_limits :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (hG : S.GeometryConditions) (W : ℕ → Section0 S) (hw : Limits S 4 W)
    (u : ℕ → ASDConfiguration.SmoothGauge S.bundle),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    ∀ d : ℕ → P → ℝ, (∀ n p, d n p ≠ 0) →
      (∀ n, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun p => (d n p)⁻¹)) →
      bounded_limit S.measure (fun n p => (d n p)⁻¹) →
      (∀ n p, W n p 0 = d n p • (ASDWeightedGauge.gaugeTensor S.bundle
        (ASDWeightedGauge.ContinuousGauge.ofSmooth S.bundle (u n))) p 0) →
      (∀ n, Smooth0 S ((ASDWeightedGauge.gaugeTensor S.bundle
        (ASDWeightedGauge.ContinuousGauge.ofSmooth S.bundle (u n))))) ∧
      ∀ j, 0 < j → j ≤ 4 → measured_limit S.measure 2 (fun n => R S ((ASDWeightedGauge.gaugeTensor S.bundle
        (ASDWeightedGauge.ContinuousGauge.ofSmooth S.bundle (u n)))) j) := by
  classical
  intro K disk ν omega S hG W hw u
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  intro P
  let _ : MeasurableSpace P := borel P
  intro d hd hd' hbound hW
  let L : ℕ → Section0 S := fun n => gauge S (u n)
  have hL (n : ℕ) : Smooth0 S (L n) := by
    have e : L n = (fun q => (d n q)⁻¹ • W n q) := by
      funext q
      apply ContinuousMultilinearMap.ext
      intro v
      rw [Subsingleton.elim v 0]
      change gauge S (u n) q 0 = (d n q)⁻¹ • W n q 0
      rw [hW,inv_smul_smul₀ (hd _ _)]
    rw [e]
    exact smooth_scale S _ (hw.1 n) _ (hd' n)
  have hs (n : ℕ) : Smooth0 S (star0 S (L n)) :=
    (original_smooth_end_tensor_star S 0 (L n) (hL n)).1
  let I := mul S (L 0) (star0 S (L 0))
  have hI : Smooth0 S I := (mul_read S _ _ (hL 0) (hs 0)).1
  have hi (x : Section0 S) : mul S I x = x := by
    apply ext0 S
    intro q v
    rw [mul_at]
    exact right_unitary S (u 0) q _
  have hId (n : ℕ) : mul S (L n) (star0 S (L n)) = I := by
    apply ext0 S
    intro q s
    exact (right_unitary S (u n) q s).trans (right_unitary S (u 0) q s).symm
  let D (n : ℕ) := mul S (W n) (star0 S (L n))
  have hD (n : ℕ) : Smooth0 S (D n) := (mul_read S _ _ (hw.1 n) (hs n)).1
  have hDl (n : ℕ) (q : P) : D n q 0 = d n q • I q 0 := by
    change mul S (W n) (star0 S (L n)) q 0 = d n q • I q 0
    rw [← hId n,mul_zero S (W n),mul_zero S (L n),hW,map_smul,_root_.smul_apply]
  have h1 : (fun n => mul S (D n) (L n)) = W := by
    funext n
    apply ext0 S
    intro q s
    rw [mul_zero,hDl,map_smul,_root_.smul_apply,← mul_zero S I (L n) q,hi,hW]
  have h2 : (fun n => mul S (D n) (D n)) =
      (fun n => mul S (W n) (star0 S (W n))) := by
    funext n
    apply ext0 S
    intro q s
    have hz : star0 S (W n) q 0 = d n q • star0 S (L n) q 0 := by
      change frobenius_star (W n q 0) = d n q • frobenius_star (L n q 0)
      rw [hW,map_smul]
    have left : mul S (D n) (D n) q 0 = d n q • D n q 0 := by
      calc
        _ = originalEndMultiplication _ (d n q • I q 0) (D n q 0) := by
          rw [mul_zero,hDl]
        _ = d n q • D n q 0 := by
          rw [map_smul,_root_.smul_apply,← mul_zero S I (D n) q,hi]
    have right : mul S (W n) (star0 S (W n)) q 0 = d n q • D n q 0 := by
      rw [mul_zero,hz,map_smul]
      exact congrArg (d n q • ·) (mul_zero S (W n) (star0 S (L n)) q).symm
    rw [left,right]
  refine ⟨hL,the_five_odd_products_control_the_same_four_normalized_slots
    S hG I hI hi D L hD hL ?_ ?_ _ hbound ?_⟩
  · rw [h1]
    exact hw
  · rw [h2]
    exact limits_mul S hG 4 W (fun n => star0 S (W n)) hw (limits_star S 4 W hw)
  intro n p
  rw [read_zero_scale S _ _ _ _ (hDl n p),inv_smul_smul₀ (hd n p)]

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (hG : S.GeometryConditions) (W : ℕ → Section0 S) (hw : Limits S 4 W)
    (u : ℕ → ASDConfiguration.SmoothGauge S.bundle),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    ∀ d : ℕ → P → ℝ, (∀ n p, d n p ≠ 0) →
      (∀ n, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun p => (d n p)⁻¹)) →
      bounded_limit S.measure (fun n p => (d n p)⁻¹) →
      (∀ n p, W n p 0 = d n p • (ASDWeightedGauge.gaugeTensor S.bundle
        (ASDWeightedGauge.ContinuousGauge.ofSmooth S.bundle (u n))) p 0) →
      (∀ n, Smooth0 S ((ASDWeightedGauge.gaugeTensor S.bundle
        (ASDWeightedGauge.ContinuousGauge.ofSmooth S.bundle (u n))))) ∧
      ∀ j, 0 < j → j ≤ 4 → measured_limit S.measure 2 (fun n => R S ((ASDWeightedGauge.gaugeTensor S.bundle
        (ASDWeightedGauge.ContinuousGauge.ofSmooth S.bundle (u n)))) j) := the_actual_gauge_normalized_by_a_bounded_scalar_has_the_same_four_positive_limits.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheFiveOddProductsRecoverAllFourGaugeJetLimits
