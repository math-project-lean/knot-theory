import KnotHolonomy.ProofExecution20261113.OriginalOrderedProductsRecoverTheFourthJetWithFiveOddPowers
import KnotHolonomy.ProofExecution20261113.OriginalTheFiveOddProductsRecoverAllFourGaugeJetLimits
import KnotHolonomy.ProofExecution20261113.OriginalTheActualReferenceCutFollowsFromTwoUnnormalizedBands
import KnotHolonomy.ProofExecution20261113.OriginalOneSmoothReferenceCutGivesActualCauchyRelabelling

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.ProofExecution20261113 Module
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open KnotHolonomy.ProofExecution20261113.OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
set_option maxHeartbeats 1510000000
set_option synthInstance.maxHeartbeats 6700000
set_option synthInstance.maxSize 8100
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency.types false

open ASDWeightedGauge
open private measured_limit from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActionEndJetLimits
open private R from
  KnotHolonomy.ProofExecution20261113.OriginalOrderedProductsRecoverTheFourthJetWithFiveOddPowers
open private gauge from
  KnotHolonomy.ProofExecution20261113.OriginalTheFiveOddProductsRecoverAllFourGaugeJetLimits
open private unit0 from
  KnotHolonomy.ProofExecution20261113.OriginalTheActualReferenceCutFollowsFromTwoUnnormalizedBands
open private bounded_limit from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActionEndJetLimits
open private actual_same_core_has_native_slot_limits from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualGaugeGroupFromItsPositiveEndJets
open private Section0 Limits limits_mul limits_sub mul bounded_two from
  KnotHolonomy.ProofExecution20261113.OriginalOrderedProductsRecoverTheFourthJetWithFiveOddPowers
open private star0 limits_star mul_zero smooth_scale read_zero_scale mul_at ext0 right_unitary from
  KnotHolonomy.ProofExecution20261113.OriginalTheFiveOddProductsRecoverAllFourGaugeJetLimits
open private SmoothReferenceCut
  the_same_zero_link_has_compact_output_iff_its_derivative_has_compact_support from
  KnotHolonomy.ProofExecution20261113.OriginalOneSmoothReferenceCutGivesActualCauchyRelabelling

namespace KnotHolonomy.ProofExecution20261113.OriginalTwoRealStaircasesGiveTheSameHighCauchyReturn

universe u

section

variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk ν omega)

private abbrev scalar (x : ASDGeometry.Complement S.completion → ℝ) : Section0 S :=
  fun q => x q • unit0 S q

private theorem limits_fixed_core (hG : S.GeometryConditions) (hM : Measured S)
    (k : ArrowCore S) : Limits S 4 (fun _ => gauge S k.val) := by
  obtain ⟨lift4,_,_,_,h4,_,_,_,_⟩ :=
    OriginalASDActualGaugeGroupFromItsPositiveEndJets.the_original_gauge_has_its_positive_jet_products_and_literal_group_operations
      S hG (fun q => (hM.1 q).2.2.2) hM.2
  obtain ⟨h0,h2,_⟩ := actual_same_core_has_native_slot_limits S
    (fun q => (hM.1 q).2.2.2) hM.2 lift4 h4 (arrowCorePoint S k)
    (fun _ => k) tendsto_const_nhds
  exact ⟨fun _ => k.property.2.1,h0,fun j hj hm => h2 j hj (hm.trans hG.order_admissible)⟩

private theorem limits_unit (hG : S.GeometryConditions) (hM : Measured S)
    (k : ArrowCore S) : Limits S 4 (fun _ => unit0 S) := by
  have he : mul S (gauge S k.val) (star0 S (gauge S k.val)) = unit0 S :=
    ext0 S fun q s => right_unitary S k.val q s
  have hc := limits_fixed_core S hG hM k
  rw [← he]
  exact limits_mul S hG 4 _ _ hc (limits_star S 4 _ hc)

/-- For a slowly moving scalar, only its positive derivatives need integral
control. Eventual equality on any fixed compact set gives the zero slot. -/
private theorem scalar_limits (hG : S.GeometryConditions) (hM : Measured S)
    (k : ArrowCore S) :
    let P := ASDGeometry.Complement S.completion
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace P := borel P
    ∀ (x : ℕ → P → ℝ) (c : ℝ), |c| ≤ 1 →
      (∀ n, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (x n)) →
      (∀ n q, |x n q| ≤ 1) →
      (∀ q, ∀ᶠ n in atTop, x n q = c) →
      (∀ j, 0 < j → j ≤ 4 → measured_limit S.measure 2 (fun n => R S (scalar S (x n)) j)) →
      Limits S 4 (fun n => scalar S (x n)) := by
  intro P
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ : MeasurableSpace P := borel P
  let _ : BorelSpace P := ⟨rfl⟩
  intro x c hc hs hb he h2
  have hi := limits_unit S hG hM k
  refine ⟨fun n => smooth_scale S _ (hi.1 0) _ (hs n),?_,h2⟩
  have hx : bounded_limit S.measure x :=
    ⟨1,fun _ => c,zero_le_one,aestronglyMeasurable_const,
      fun n => (hs n).continuous.aestronglyMeasurable,
      Eventually.of_forall fun _ => hc,fun n => Eventually.of_forall (hb n),
      Eventually.of_forall fun q => tendsto_const_nhds.congr' ((he q).mono fun _ h => h.symm)⟩
  have h0 : (fun n => R S (scalar S (x n)) 0) =
      (fun n q => x n q • R S (unit0 S) 0 q) :=
    funext fun n => funext fun q => read_zero_scale S (scalar S (x n)) (unit0 S) q (x n q) rfl
  rw [h0]
  exact bounded_two S.measure (ContinuousLinearMap.lsmul ℝ ℝ) hx hi.2.1

private def Bands (k : ArrowCore S) : Prop :=
  let P := ASDGeometry.Complement S.completion
  ∃ x y : ℕ → P → ℝ,
    Limits S 4 (fun n => scalar S (x n)) ∧ Limits S 4 (fun n => scalar S (y n)) ∧
    (∀ n, ASDDomains.OrbifoldScalar S.bundle S.atlas (x n)) ∧
    (∀ n, ASDDomains.OrbifoldScalar S.bundle S.atlas (y n)) ∧
    (∀ n q, (1/2 : ℝ) ≤ ‖x n q • gauge S k.val q 0 + y n q • unit0 S q 0‖) ∧
    (∀ Q : Set P, IsCompact Q → ∀ᶠ n in atTop, ∀ q ∈ Q, x n q = 1 ∧ y n q = 0) ∧
    (∀ n, ∃ Q : Set (Completion.Ambient disk), IsCompact Q ∧
      ∀ q : P, q.val ∉ Q → ∃ c : ℝ, |c| = 1 ∧ ∀ᶠ p in 𝓝 q, x n p = 0 ∧ y n p = c)

/-- On each of the two ends the final sign can be chosen separately for every
index. No common limiting gauge on either end is required. -/
private theorem two_real_bands_supply_the_actual_smooth_reference_cut
    (hG : S.GeometryConditions) (hM : Measured S) (hk : S.order = 4)
    (hband : ∀ k : ArrowCore S, Bands S k) : SmoothReferenceCut S := by
  classical
  let P := ASDGeometry.Complement S.completion
  let E := S.bundle
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ : MeasurableSpace P := borel P
  let _ : BorelSpace P := ⟨rfl⟩
  obtain ⟨normalize_the_actual_two_scalar_combination_in_every_original_chart,
    the_unnormalized_affine_bands_give_the_exact_reference_test⟩ :=
      OriginalTheActualReferenceCutFollowsFromTwoUnnormalizedBands.normalize_and_recover S
  apply the_unnormalized_affine_bands_give_the_exact_reference_test hG hM hk
  intro k
  obtain ⟨x,y,hx,hy,hox,hoy,hbound,hfix,hend⟩ := hband k
  let B := gauge S k.val
  let Z : ℕ → Section0 S := fun _ => B - B
  let W : ℕ → Section0 S := fun n =>
    mul S (scalar S (x n)) B - (Z n - scalar S (y n))
  have hI (z : Section0 S) : mul S (unit0 S) z = z := by
    apply ext0 S
    intro q v
    exact mul_at S (unit0 S) z q v
  have hW (n : ℕ) (q : P) : W n q 0 = x n q • B q 0 + y n q • unit0 S q 0 := by
    change mul S (scalar S (x n)) B q 0 - ((B q 0 - B q 0) - y n q • unit0 S q 0) = _
    rw [sub_self,zero_sub,sub_neg_eq_add,mul_zero S (scalar S (x n)) B q]
    have e : scalar S (x n) q 0 = x n q • unit0 S q 0 := rfl
    rw [e,map_smul,_root_.smul_apply,← mul_zero S (unit0 S) B q,hI]
  have hb := limits_fixed_core S hG hM k
  have hw : Limits S 4 W :=
    limits_sub S _ _ _ (limits_mul S hG _ _ _ hx hb)
      (limits_sub S _ _ _ (limits_sub S _ _ _ hb hb) hy)
  let d (n : ℕ) (q : P) := ‖W n q 0‖
  have low (n : ℕ) (q : P) : (1/2 : ℝ) ≤ d n q := by
    unfold d
    rw [hW]
    exact hbound n q
  have actual (n : ℕ) := normalize_the_actual_two_scalar_combination_in_every_original_chart
    k (W n) (hw.1 n) (x n) (y n) (hox n) (hoy n) (hW n) (low n)
  choose u ho hu using fun n => (actual n).2
  have hB (q : P) : ‖B q 0‖ = 1 :=
    GaugeZeroJetCompactLimit.gauge_frobenius_norm_one E S.endGeometry
      (ContinuousGauge.ofSmooth E k.val) q
  have hU (q : P) : ‖unit0 S q 0‖ = 1 :=
    GaugeZeroJetCompactLimit.gauge_frobenius_norm_one E S.endGeometry (ContinuousGauge.identity E) q
  have e (n : ℕ) (q : P) (h : x n q = 1 ∧ y n q = 0) : W n q 0 = B q 0 := by
    rw [hW,h.1,h.2,one_smul,zero_smul,add_zero]
  have hpos (n : ℕ) (q : P) : 0 < d n q := (by norm_num : (0:ℝ) < 1/2).trans_le (low n q)
  refine ⟨W,u,d,hw,fun n q => (hpos n q).ne',fun n => (actual n).1,?_,hu,ho,?_,?_⟩
  · refine ⟨2,fun _ => 1,by norm_num,aestronglyMeasurable_const,
      fun n => (actual n).1.continuous.aestronglyMeasurable,
      Eventually.of_forall (fun q => by norm_num),?_,?_⟩
    · intro n
      refine Eventually.of_forall fun q => ?_
      rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hpos n q))]
      have := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1/2) (low n q)
      simpa using this
    refine Eventually.of_forall fun q => tendsto_const_nhds.congr' ?_
    filter_upwards [hfix {q} isCompact_singleton] with n hn
    unfold d
    rw [e n q (hn q rfl),hB,inv_one]
  · intro Q hQ
    filter_upwards [hfix Q hQ] with n hn q hq
    have he := hu n q
    rw [e n q (hn q hq),hB,one_smul] at he
    apply ContinuousLinearEquiv.ext
    funext v
    exact congrArg (fun a => ASDAdjoint.FrobeniusEnd.toEnd _ a v) he.symm
  intro n
  obtain ⟨Q,hQ,hlocal⟩ := hend n
  refine ⟨Q,hQ,?_⟩
  intro q hq
  obtain ⟨c,hc,he⟩ := hlocal q hq
  refine ⟨c,?_⟩
  filter_upwards [he] with p hp v
  have eq := hu n p
  rw [hW,hp.1,hp.2,zero_smul,zero_add,norm_smul,Real.norm_eq_abs,hc,hU,one_mul,one_smul] at eq
  let ev : EndFiber S.bundle p →ₗ[ℝ] S.bundle.Fiber p :=
    ((ContinuousLinearMap.apply ℂ (S.bundle.Fiber p) v).comp
      (ASDAdjoint.FrobeniusEnd.operatorEquiv (S.bundle.Fiber p)).toContinuousLinearMap).toLinearMap.restrictScalars ℝ
  exact (congrArg ev eq.symm).trans (map_smul ev c (unit0 S p 0))

end

private theorem segment_lower_bound {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (B I : V) (hb : ‖B‖ = 1) (hi : ‖I‖ = 1)
    (t δ : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (hd : |δ| = 1)
    (hclose : 0 < t → t < 1 → ‖B - δ • I‖ ^ 2 ≤ 3) :
    (1 / 2 : ℝ) ≤ ‖(1 - t) • B + (δ * t) • I‖ := by
  have hsign : ‖δ • I‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, hd, hi, one_mul]
  rcases ht.1.eq_or_lt with h0 | h0
  · subst t
    rw [sub_zero, one_smul, show δ * (0 : ℝ) = 0 by ring, zero_smul, add_zero, hb]
    norm_num
  rcases ht.2.eq_or_lt with h1 | h1
  · subst t
    rw [sub_self, zero_smul, zero_add, mul_one, hsign]
    norm_num
  rw [mul_comm δ t, mul_smul]
  have he :
      ‖(1 - t) • B + t • δ • I‖ ^ 2 =
        1 - t * (1 - t) * ‖B - δ • I‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
      norm_smul, norm_smul, norm_sub_sq_real, hb, hsign,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos h0, abs_of_pos (sub_pos.mpr h1)]
    ring
  have hm := mul_le_mul_of_nonneg_left (hclose h0 h1)
    (mul_nonneg h0.le (sub_nonneg.mpr h1.le))
  have hl : (1 / 4 : ℝ) ≤ ‖(1 - t) • B + t • δ • I‖ ^ 2 := by
    rw [he]
    nlinarith only [hm, sq_nonneg (2*t-1)]
  nlinarith only [hl, norm_nonneg ((1 - t) • B + t • δ • I)]

theorem two_real_staircases :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    letI : MeasurableSpace P := borel P
    let g := S.metricData.metric
    S.GeometryConditions → Measured S → S.order = 4 →
    (∀ k : ArrowCore S, ∃ x y : ℕ → P → ℝ,
      (∀ n, ASDDomains.OrbifoldScalar S.bundle S.atlas (x n)) ∧
      (∀ n, ASDDomains.OrbifoldScalar S.bundle S.atlas (y n)) ∧
      (∀ Q : Set P, IsCompact Q → ∀ᶠ n in atTop, ∀ q ∈ Q, x n q = 1 ∧ y n q = 0) ∧
      (∀ n, ∃ Q : Set (Completion.Ambient disk), IsCompact Q ∧
        ∀ q : P, q.val ∉ Q → ∃ c : ℝ, |c| = 1 ∧ ∀ᶠ p in 𝓝 q, x n p = 0 ∧ y n p = c) ∧
      (∀ n, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (x n)) ∧
      (∀ n, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (y n)) ∧
      (∀ n q, |x n q| ≤ 1) ∧
      (∀ n q, |y n q| ≤ 1) ∧
      (∀ j, 0 < j → j ≤ 4 → measured_limit S.measure 2
        (fun n => R S (fun q => x n q • unit0 S q) j)) ∧
      (∀ j, 0 < j → j ≤ 4 → measured_limit S.measure 2
        (fun n => R S (fun q => y n q • unit0 S q) j)) ∧
      (∀ n q, ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ δ : ℝ, |δ| = 1 ∧
        x n q = 1 - t ∧ y n q = δ * t ∧
        (0 < t → t < 1 → ‖gauge S k.val q 0 - δ • unit0 S q 0‖ ^ 2 ≤ 3))) →
    SmoothReferenceCut S ∧
    let H := S.endGeometry
    letI := H.fiberBundle
    letI := H.vectorBundle
    letI := H.smoothBundle
    let compactDerivative := fun l : ArrowCore S =>
      let T := ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E l.val)
      let DT := EndHigherCovariantJets.endFirstTensor E H g S.nativeEnd.val T l.property.2.1
      ∃ Q : Set (Completion.Ambient disk), IsCompact Q ∧
        ∀ q : P, q.val ∉ Q → ∀ v : TangentSpace (𝓡 4) q, ∀ w : E.Fiber q,
          ASDAdjoint.FrobeniusEnd.toEnd _ (DT q (fun _ => v)) w = 0
    (∀ z : ConnCore S, z.val.val = 0 →
      ∀ (k : ArrowCore S) (b : ConnCore S), coreArrow S k z b →
        ∀ ε : ℝ, 0 < ε → ∃ (l : ArrowCore S) (c : ConnCore S),
          coreArrow S l z c ∧ compactDerivative l ∧ dist (connRead S b) (connRead S c) < ε) := by
  classical
  intro K disk ν omega S G P E g hG hM hk hsteps
  have hband : ∀ k : ArrowCore S, Bands S k := by
    intro k
    obtain ⟨x,y,hox,hoy,hfix,hend,hsx,hsy,hbx,hby,hjx,hjy,hseg⟩ := hsteps k
    have hx (q : P) : ∀ᶠ n in atTop, x n q = 1 := by
      filter_upwards [hfix {q} isCompact_singleton] with n hn
      exact (hn q rfl).1
    have hy (q : P) : ∀ᶠ n in atTop, y n q = 0 := by
      filter_upwards [hfix {q} isCompact_singleton] with n hn
      exact (hn q rfl).2
    have lx := scalar_limits S hG hM k x 1 (by norm_num) hsx hbx hx hjx
    have ly := scalar_limits S hG hM k y 0 (by norm_num) hsy hby hy hjy
    refine ⟨x,y,lx,ly,hox,hoy,?_,hfix,hend⟩
    intro n q
    obtain ⟨t,ht,δ,hd,ex,ey,hclose⟩ := hseg n q
    have hb : ‖gauge S k.val q 0‖ = 1 :=
      GaugeZeroJetCompactLimit.gauge_frobenius_norm_one E S.endGeometry
        (ContinuousGauge.ofSmooth E k.val) q
    have hi : ‖unit0 S q 0‖ = 1 :=
      GaugeZeroJetCompactLimit.gauge_frobenius_norm_one E S.endGeometry
        (ContinuousGauge.identity E) q
    rw [ex,ey]
    exact segment_lower_bound _ _ hb hi t δ ht hd hclose
  have hc := two_real_bands_supply_the_actual_smooth_reference_cut S hG hM hk hband
  refine ⟨hc,?_⟩
  intro H compactDerivative z hz k b hkb ε hε
  obtain ⟨l,c,hlc,hcpt,hd⟩ := hc z hz k b hkb ε hε
  exact ⟨l,c,hlc,
    (the_same_zero_link_has_compact_output_iff_its_derivative_has_compact_support
      S z hz l c hlc).mp hcpt,hd⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    letI : MeasurableSpace P := borel P
    let g := S.metricData.metric
    S.GeometryConditions → Measured S → S.order = 4 →
    (∀ k : ArrowCore S, ∃ x y : ℕ → P → ℝ,
      (∀ n, ASDDomains.OrbifoldScalar S.bundle S.atlas (x n)) ∧
      (∀ n, ASDDomains.OrbifoldScalar S.bundle S.atlas (y n)) ∧
      (∀ Q : Set P, IsCompact Q → ∀ᶠ n in atTop, ∀ q ∈ Q, x n q = 1 ∧ y n q = 0) ∧
      (∀ n, ∃ Q : Set (Completion.Ambient disk), IsCompact Q ∧
        ∀ q : P, q.val ∉ Q → ∃ c : ℝ, |c| = 1 ∧ ∀ᶠ p in 𝓝 q, x n p = 0 ∧ y n p = c) ∧
      (∀ n, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (x n)) ∧
      (∀ n, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (y n)) ∧
      (∀ n q, |x n q| ≤ 1) ∧
      (∀ n q, |y n q| ≤ 1) ∧
      (∀ j, 0 < j → j ≤ 4 → measured_limit S.measure 2
        (fun n => R S (fun q => x n q • unit0 S q) j)) ∧
      (∀ j, 0 < j → j ≤ 4 → measured_limit S.measure 2
        (fun n => R S (fun q => y n q • unit0 S q) j)) ∧
      (∀ n q, ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ δ : ℝ, |δ| = 1 ∧
        x n q = 1 - t ∧ y n q = δ * t ∧
        (0 < t → t < 1 → ‖gauge S k.val q 0 - δ • unit0 S q 0‖ ^ 2 ≤ 3))) →
    SmoothReferenceCut S ∧
    let H := S.endGeometry
    letI := H.fiberBundle
    letI := H.vectorBundle
    letI := H.smoothBundle
    let compactDerivative := fun l : ArrowCore S =>
      let T := ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E l.val)
      let DT := EndHigherCovariantJets.endFirstTensor E H g S.nativeEnd.val T l.property.2.1
      ∃ Q : Set (Completion.Ambient disk), IsCompact Q ∧
        ∀ q : P, q.val ∉ Q → ∀ v : TangentSpace (𝓡 4) q, ∀ w : E.Fiber q,
          ASDAdjoint.FrobeniusEnd.toEnd _ (DT q (fun _ => v)) w = 0
    (∀ z : ConnCore S, z.val.val = 0 →
      ∀ (k : ArrowCore S) (b : ConnCore S), coreArrow S k z b →
        ∀ ε : ℝ, 0 < ε → ∃ (l : ArrowCore S) (c : ConnCore S),
          coreArrow S l z c ∧ compactDerivative l ∧ dist (connRead S b) (connRead S c) < ε) := two_real_staircases.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTwoRealStaircasesGiveTheSameHighCauchyReturn
