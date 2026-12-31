import KnotHolonomy.ProofExecution20261113.OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
import KnotHolonomy.ProofExecution20261113.OriginalGaugeTopJetAbsorbsItsActualCriticalCoefficients
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActionEndJetLimits
import KnotHolonomy.ProofExecution20261113.OriginalASDActualGaugeGroupFromItsPositiveEndJets
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeBracketHasExactAllOrderOrderedLeibniz
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeMeasuredAdmission
import KnotHolonomy.ProofExecution20261113.GaugeZeroJetCompactLimit
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndProductAndBorelJets
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeBracketTensorHasItsLiteralFirstCovariantLeibnizRule
noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6700000
set_option synthInstance.maxHeartbeats 500000
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
open private originalEndMultiplication from KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndProductAndBorelJets
open private blockProduct from KnotHolonomy.ProofExecution20261113.OriginalASDNativeBracketTensorHasItsLiteralFirstCovariantLeibnizRule
open KnotHolonomy.ProofExecution20261113.OriginalGaugeTopJetAbsorbsItsActualCriticalCoefficients
open KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActionEndJetLimits (same_adjoint_end_measured_slots)
open private measured_limit bounded_limit measured_product_bounded_left measured_product_bounded_right
  measured_product_four_four measured_difference measured_list_sum ordered_product_reads split_product
  actual_end_measured_l4 measured_linear_map cast_block degree_one_rank_shift shift_native_end_jet_readout
  native_end_subtract_reads from KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActionEndJetLimits
open private CFCWord CFCFiber CFCBlock endModelProduct end_orders_add
  same_original_scalar_regional_windows_glue original_scalar_compact_chart_estimate
  actual_native_end_tensor_regional_sobolev from KnotHolonomy.ProofExecution20261113.OriginalASDActualGaugeGroupFromItsPositiveEndJets
open private OrderedSplit OrderedSplit.left OrderedSplit.right splits from KnotHolonomy.ProofExecution20261113.OriginalASDNativeBracketHasExactAllOrderOrderedLeibniz

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeWeakGaugeArrowsRecoverAllPositiveJets
universe u
private abbrev Rank := CovariantSobolev.tensorRank

section Algebra
variable {P X Y Z W : Type} [MeasurableSpace P] (μ : Measure P)
  [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedAddCommGroup Z] [NormedAddCommGroup W]
  [NormedSpace ℝ X] [NormedSpace ℝ Y] [NormedSpace ℝ Z] [NormedSpace ℝ W]

private theorem read_zero : measured_limit μ 2 (fun _ _ => (0 : W)) := by
  refine ⟨fun _ => 0,0,tendsto_const_nhds,fun n => ?_⟩
  exact Lp.coeFn_zero _ _ _

private theorem read_add (s t : ℕ → P → W)
    (hs : measured_limit μ 2 s) (ht : measured_limit μ 2 t) :
    measured_limit μ 2 (fun n q => s n q + t n q) := by
  obtain ⟨v,V,hv,hvs⟩ := hs
  obtain ⟨w,W',hw,hwt⟩ := ht
  refine ⟨fun n => v n + w n,V + W',hv.add hw,?_⟩
  intro n
  filter_upwards [Lp.coeFn_add (v n) (w n),hvs n,hwt n] with q h h₁ h₂
  exact h.trans (congrArg₂ (· + ·) h₁ h₂)

private def SeparatedRead (f : ℕ → P → X) (a : ℕ → P → Y) (v : ℕ → P → W) : Prop :=
  ∃ (r : ℕ → P → W) (L : X →L[ℝ] Y →L[ℝ] W), measured_limit μ 2 r ∧
    ∀ n q, v n q = r n q + L (f n q) (a n q)

private theorem pure_read (f : ℕ → P → X) (a : ℕ → P → Y) (v : ℕ → P → W)
    (hv : measured_limit μ 2 v) : SeparatedRead μ f a v :=
  ⟨v,0,hv,fun _ _ => by simp⟩

private theorem top_read (f : ℕ → P → X) (a : ℕ → P → Y) (L : X →L[ℝ] Y →L[ℝ] W) :
    SeparatedRead μ f a (fun n q => L (f n q) (a n q)) :=
  ⟨fun _ _ => 0,L,read_zero μ,fun _ _ => (zero_add _).symm⟩

private theorem sum_read {A : Type} (f : ℕ → P → X) (a : ℕ → P → Y)
    (l : List A) (v : A → ℕ → P → W) (hv : ∀ i, SeparatedRead μ f a (v i)) :
    SeparatedRead μ f a (fun n q => (l.map fun i => v i n q).sum) := by
  choose r L hr hl using hv
  refine ⟨fun n q => (l.map fun i => r i n q).sum,(l.map L).sum,
    measured_list_sum μ l r hr,?_⟩
  intro n q
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons,ContinuousLinearMap.add_apply]
    change (l.map fun j => v j n q).sum =
      (l.map fun j => r j n q).sum + (l.map L).sum (f n q) (a n q) at ih
    rw [hl i n q,ih]
    abel

private theorem residual_bound (r : ℕ → P → W) (hr : measured_limit μ 2 r) :
    (∀ n, MemLp (r n) 2 μ) ∧ ∃ R : ℝ, ∀ n, (eLpNorm (r n) 2 μ).toReal ≤ R := by
  obtain ⟨v,V,hv,hRead⟩ := hr
  refine ⟨fun n => MemLp.ae_eq (hRead n) (Lp.memLp (v n)),?_⟩
  obtain ⟨R,hR⟩ := hv.norm.bddAbove_range
  refine ⟨R,fun n => ?_⟩
  have h : ‖v n‖ ≤ R := hR (Set.mem_range_self n)
  rwa [Lp.norm_def,eLpNorm_congr_ae (hRead n)] at h

private theorem estimate_parts (L K : X →L[ℝ] Y →L[ℝ] W) (r s : W) (x : X) (y z : Y) :
    ‖(r + L x y) - (s + K x z)‖ ≤
      ‖r - s‖ + (‖L‖ + ‖K‖) * ‖x‖ * (‖y‖ + ‖z‖) := by
  rw [show r + L x y - (s + K x z) = r - s + (L x y - K x z) by abel]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sub_le _ _).trans ?_))
  have h (T : X →L[ℝ] Y →L[ℝ] W) (a : Y) :
      ‖T x a‖ ≤ ‖T‖ * ‖x‖ * ‖a‖ :=
    ((T x).le_opNorm a).trans (mul_le_mul_of_nonneg_right (T.le_opNorm x) (norm_nonneg _))
  rw [mul_add ((‖L‖ + ‖K‖) * ‖x‖)]
  exact add_le_add ((h L y).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (norm_nonneg K)) (norm_nonneg _))
    (norm_nonneg _))) ((h K z).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (norm_nonneg L)) (norm_nonneg _))
    (norm_nonneg _)))

private theorem absorb_separated [CompleteSpace W]
    (f : ℕ → P → X) (a c : ℕ → P → Y) (H : ℕ → P → Z) (l w : ℕ → P → W)
    (hf : measured_limit μ 2 f) (ha : measured_limit μ 4 a) (hc : measured_limit μ 4 c)
    (hf4 : ∀ n, MemLp (f n) 4 μ) (hH : ∀ n, MemLp (H n) 2 μ)
    (C : ℝ) (hC : 0 ≤ C)
    (hs : ∀ n, (eLpNorm (f n) 4 μ).toReal ≤ C *
      ((eLpNorm (f n) 2 μ).toReal + (eLpNorm (H n) 2 μ).toReal))
    (he : ∀ n q, ‖H n q‖ = ‖l n q - w n q‖)
    (hl : SeparatedRead μ f a l) (hw : SeparatedRead μ f c w) :
    measured_limit μ 2 (fun n q => l n q - w n q) := by
  obtain ⟨r,L,hr,hL⟩ := hl
  obtain ⟨s,K,ht,hK⟩ := hw
  let v n q := r n q - s n q
  obtain ⟨hv,R,hR⟩ := residual_bound μ v (measured_difference μ _ _ hr ht)
  have hp (n : ℕ) : ∀ᵐ q ∂μ, ‖H n q‖ ≤
      ‖v n q‖ + (‖L‖ + ‖K‖) * ‖f n q‖ * (‖a n q‖ + ‖c n q‖) := by
    apply Eventually.of_forall
    intro q
    rw [he,hL,hK]
    exact estimate_parts L K _ _ _ _ _
  obtain ⟨_,hleft,hright⟩ := the_same_top_jet_absorbs_its_actual_critical_coefficients
    μ f a c H v C (‖L‖ + ‖K‖) R hC (by positivity) hf ha hc hf4 hH hv hR hs hp
  apply measured_difference μ
  · rw [show l = fun n q => r n q + L (f n q) (a n q) from funext fun n => funext (hL n)]
    exact read_add μ _ _ hr (hleft L)
  · rw [show w = fun n q => s n q + K (f n q) (c n q) from funext fun n => funext (hK n)]
    exact read_add μ _ _ ht (hright K.flip)
end Algebra

private abbrev JetBlocks (r p : ℕ) (P : Type) :=
  ℕ → (j : ℕ) → P → CFCBlock r (Rank p j)

private theorem split_read {P : Type} [MeasurableSpace P] (μ : Measure P)
    (r m j : ℕ) (hj : j < m)
    (U : JetBlocks r 0 P) (A : JetBlocks r 1 P)
    (hu : bounded_limit μ (fun n => U n 0))
    (hu4 : ∀ k, 0 < k → k < j → measured_limit μ 4 (fun n => U n k))
    (ha2 : ∀ t, t < m → measured_limit μ 2 (fun n => A n t))
    (ha4 : ∀ t, t+1 < m → measured_limit μ 4 (fun n => A n t))
    (k t : ℕ) (h : k+t=j)
    (L : CFCBlock r (Rank 0 k) →L[ℝ]
      CFCBlock r (Rank 1 t) →L[ℝ] CFCBlock r (Rank 1 j)) :
    SeparatedRead μ (fun n => U n j) (fun n => A n 0)
      (fun n q => L (U n k q) (A n t q)) := by
  by_cases h₀ : k = 0
  · subst k
    exact pure_read μ _ _ _ (measured_product_bounded_left μ L hu (ha2 t (by omega)))
  by_cases ht : t = 0
  · subst t
    have hk : k = j := h
    subst k
    exact top_read μ _ _ L
  exact pure_read μ _ _ _ (measured_product_four_four μ L
    (hu4 k (by omega) (by omega)) (ha4 t (by omega)))

private theorem block_iso {p t : ℕ} (r : ℕ) (e : p = t) (v : CFCBlock r p) :
    ‖cast_block r e v‖ = ‖v‖ ∧ cast_block r e.symm (cast_block r e v) = v := by
  subst t
  exact ⟨rfl,rfl⟩

private theorem all_jets {P : Type} [MeasurableSpace P] (μ : Measure P)
    (r m : ℕ) (B : CFCFiber r →L[ℝ] CFCFiber r →L[ℝ] CFCFiber r)
    (U : JetBlocks r 0 P) (A C : JetBlocks r 1 P)
    (h0 : bounded_limit μ (fun n => U n 0))
    (hu : ∀ j, 0 < j → j ≤ m → ∀ n, MemLp (U n j) 2 μ)
    (hu4 : ∀ j, 0 < j → j < m → measured_limit μ 2 (fun n => U n j) →
      measured_limit μ 2 (fun n => U n (j+1)) → measured_limit μ 4 (fun n => U n j))
    (ha2 : ∀ j, j < m → measured_limit μ 2 (fun n => A n j))
    (ha4 : ∀ j, j+1 < m → measured_limit μ 4 (fun n => A n j))
    (hc2 : ∀ j, j < m → measured_limit μ 2 (fun n => C n j))
    (hc4 : ∀ j, j+1 < m → measured_limit μ 4 (fun n => C n j))
    (hs : ∀ j, 0 < j → j < m → ∃ K : ℝ, 0 ≤ K ∧
      (∀ n, MemLp (U n j) 4 μ) ∧ ∀ n, (eLpNorm (U n j) 4 μ).toReal ≤ K *
        ((eLpNorm (U n j) 2 μ).toReal + (eLpNorm (U n (j+1)) 2 μ).toReal))
    (he : ∀ j n q,
      cast_block r (degree_one_rank_shift j).symm (U n (j+1) q) =
        ((splits j).map fun o => split_product r 0 1 o B
          (U n (OrderedSplit.left o) q) (A n (OrderedSplit.right o) q)).sum -
        ((splits j).map fun o => split_product r 1 0 o B
          (C n (OrderedSplit.left o) q) (U n (OrderedSplit.right o) q)).sum) :
    ∀ k, 0 < k → k ≤ m → measured_limit μ 2 (fun n => U n k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk hkm
    cases k with
    | zero => omega
    | succ j =>
      have hj : j < m := hkm
      let l (o : OrderedSplit j) (n : ℕ) (q : P) :=
        split_product r 0 1 o B (U n (OrderedSplit.left o) q) (A n (OrderedSplit.right o) q)
      let w (o : OrderedSplit j) (n : ℕ) (q : P) :=
        split_product r 1 0 o B (C n (OrderedSplit.left o) q) (U n (OrderedSplit.right o) q)
      let L (n : ℕ) (q : P) := ((splits j).map fun o => l o n q).sum
      let W (n : ℕ) (q : P) := ((splits j).map fun o => w o n q).sum
      have heq (n : ℕ) (q : P) :
          cast_block r (degree_one_rank_shift j).symm (U n (j+1) q) = L n q - W n q := he j n q
      have hprod : measured_limit μ 2 (fun n q => L n q - W n q) := by
        by_cases hj₀ : j = 0
        · have l0 (o : OrderedSplit j) : measured_limit μ 2 (l o) := by
            have hot := end_orders_add o
            have hleft : bounded_limit μ (fun n => U n (OrderedSplit.left o)) := by
              rw [show OrderedSplit.left o = 0 by omega]
              exact h0
            exact measured_product_bounded_left μ (split_product r 0 1 o B) hleft
              (ha2 _ (by omega))
          have w0 (o : OrderedSplit j) : measured_limit μ 2 (w o) := by
            have hot := end_orders_add o
            have hright : bounded_limit μ (fun n => U n (OrderedSplit.right o)) := by
              rw [show OrderedSplit.right o = 0 by omega]
              exact h0
            exact measured_product_bounded_right μ (split_product r 1 0 o B) (hc2 _ (by omega)) hright
          exact measured_difference μ L W (measured_list_sum μ _ l l0) (measured_list_sum μ _ w w0)
        have hlow (i : ℕ) (hi : 0 < i) (hij : i < j) :
            measured_limit μ 4 (fun n => U n i) :=
          hu4 i hi (by omega) (ih i (by omega) hi (by omega))
            (ih (i+1) (by omega) (by omega) (by omega))
        have hL : SeparatedRead μ (fun n => U n j) (fun n => A n 0) L := by
          apply sum_read μ _ _ (splits j) l
          intro o
          exact split_read μ r m j hj U A h0 hlow ha2 ha4 _ _ (end_orders_add o)
            (split_product r 0 1 o B)
        have hW : SeparatedRead μ (fun n => U n j) (fun n => C n 0) W := by
          apply sum_read μ _ _ (splits j) w
          intro o
          exact split_read μ r m j hj U C h0 hlow hc2 hc4 (OrderedSplit.right o)
            (OrderedSplit.left o) ((Nat.add_comm _ _).trans (end_orders_add o))
            (split_product r 1 0 o B).flip
        obtain ⟨K,hK,h4,hEst⟩ := hs j (by omega) hj
        refine absorb_separated μ (fun n => U n j) (fun n => A n 0) (fun n => C n 0)
          (fun n => U n (j+1)) L W (ih j (by omega) (by omega) (by omega))
          (ha4 0 (by omega)) (hc4 0 (by omega)) h4 (hu _ hk hkm) K hK hEst ?_ hL hW
        intro n q
        rw [← heq]
        exact (block_iso _ _ _).1.symm
      have h := measured_linear_map μ 2 (cast_block r (degree_one_rank_shift j))
        (fun n q => L n q - W n q) hprod
      have hid (n : ℕ) (q : P) :
          cast_block r (degree_one_rank_shift j) (L n q - W n q) = U n (j+1) q := by
        rw [← heq]
        exact (block_iso r (degree_one_rank_shift j).symm _).2
      simpa only [hid] using h

section Zero
open ASDWeightedGauge
private theorem gauge_eval
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G)
    (v : ℕ → ContinuousGauge E) (x : ContinuousGauge E)
    (hv : Tendsto v atTop (𝓝 x)) (q : ASDGeometry.Complement G) :
    Tendsto (fun n => (show EndFiber E q from (v n).map q |>.toContinuousLinearMap))
      atTop (𝓝 (show EndFiber E q from x.map q |>.toContinuousLinearMap)) := by
  have hforward : Continuous (ContinuousGauge.forward E) :=
    continuous_fst.comp (continuous_induced_dom (f := fun u : ContinuousGauge E =>
      (ContinuousGauge.forward E u, ContinuousGauge.backward E u)))
  have hmaps := (hforward.tendsto x).comp hv
  have hw (w : E.Fiber q) : Tendsto (fun n => (v n).map q w) atTop (𝓝 (x.map q w)) := by
    apply (FiberBundle.totalSpaceMk_isEmbedding SU2Model E.Fiber q).tendsto_nhds_iff.mpr
    have h := ((continuous_eval_const (show OriginalTotal E from ⟨q,w⟩)).tendsto
      (ContinuousGauge.forward E x)).comp hmaps
    simpa [Function.comp_def,ContinuousGauge.forward] using h
  let b := stdOrthonormalBasis ℂ (E.Fiber q)
  have hb : Tendsto (fun n i => (v n).map q (b i))
      atTop (𝓝 (fun i => x.map q (b i))) := by
    apply tendsto_pi_nhds.mpr
    intro i
    exact hw (b i)
  have heval := ((PiLp.continuous_toLp 2 _).tendsto
    (fun i => x.map q (b i))).comp hb
  have hscaled := heval.const_smul (Real.sqrt (1 / 2) : ℂ)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hnorm := (tendsto_iff_norm_sub_tendsto_zero.mp hscaled)
  change Tendsto (fun n => ‖ASDAdjoint.FrobeniusEnd.evaluation (E.Fiber q)
    ((show EndFiber E q from (v n).map q |>.toContinuousLinearMap) -
      (show EndFiber E q from x.map q |>.toContinuousLinearMap))‖) atTop (𝓝 0)
  simpa [ASDAdjoint.FrobeniusEnd.evaluation, ASDAdjoint.FrobeniusEnd.unscaledEvaluation,
    ASDAdjoint.FrobeniusEnd.toEnd, b, Function.comp_def, map_sub] using hnorm
end Zero

private theorem zero_read :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let g := S.metricData.metric;
  let A := S.reference.val.val;
  let D := S.nativeEnd;
  let μ := S.measure;
  let H := S.endGeometry;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  let F := ASDWeightedGauge.EndModel;
  let V := ASDWeightedGauge.EndFiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let TanMap := Model 4 →L[ℝ] Model 4;
  let EndMap := F →L[ℝ] F;
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  (∀ a : P, @Measurable P EndMap (borel P) (borel EndMap)
    (fun q => ((trivializationAt F V q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt F V a).symmL ℝ q))) →
  let m := S.order;
  let r := ASDWeightedGauge.endCoefficientDimension;
  let b := ASDWeightedGauge.endCoefficientBasis;
  let Core := ASDWeightedGauge.SmoothCore E H S.atlas g μ A D m;
  ∀ (u : ℕ → Core) (w : ASDWeightedGauge.ContinuousGauge E),
    Tendsto (fun n => ASDWeightedGauge.ContinuousGauge.ofSmooth E (u n).val) atTop (𝓝 w) →
    bounded_limit μ (fun n => CovariantSobolev.weightedJet F g D.val b (fun _ => 1)
      (ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E (u n).val)) 0) := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientSecondCountable
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro E g A D μ H
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro F W _Tan TanMap EndMap hTan hEnd m r b Core u w hw
  let J (k : ℕ) := CFCBlock r (Rank 0 k)
  let Gc := ASDWeightedGauge.ContinuousGauge E
  let R (a : Gc) (k : ℕ) := CovariantSobolev.weightedJet F g D.val b (fun _ => 1)
    (ASDWeightedGauge.gaugeTensor E a) k
  let RA (a : Core) := R (ASDWeightedGauge.ContinuousGauge.ofSmooth E a.val)
  let f (n : ℕ) := RA (u n)
  let CF (q : P) := CFCMetricReadout.originalFiberIsometry F (V := W) q b
  let W0 (q : P) (v : W q) : J 0 := WithLp.toLp 2 (fun a => CF q v a.2)
  have hRead0 (a : Gc) (q : P) :
      R a 0 q = W0 q (show W q from (a.map q).toContinuousLinearMap) := by
    apply PiLp.ext
    intro l
    simp only [R,CovariantSobolev.weightedJet,one_mul]
    rfl
  have hCont (q : P) : Continuous (W0 q) :=
    (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun a => (PiLp.continuous_apply 2 _ a.2).comp (CF q).continuous)
  have hNorm (q : P) (v : W q) : ‖W0 q v‖ = ‖v‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [show ‖v‖ = ‖CF q v‖ by rw [(CF q).norm_map],
      EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
    simp [W0,Fintype.sum_prod_type,Rank,CovariantSobolev.tensorRank] <;> rfl
  have hb (a : Gc) (q : P) : ‖R a 0 q‖ ≤ 1 := by
    rw [hRead0,hNorm,GaugeZeroJetCompactLimit.gauge_frobenius_norm_one E H a q]
  have hMeas (n : ℕ) : AEStronglyMeasurable (f n 0) μ :=
    (OriginalASDNativeEndProductAndBorelJets.originalEnd_smoothJet_is_measurable_inItsPreferredSlots S hTan hEnd
      _ (u n).property.2.1 0).aestronglyMeasurable
  have hLim : ∀ᵐ q ∂μ, Tendsto (fun n => f n 0 q) atTop (𝓝 (R w 0 q)) := by
    apply Eventually.of_forall
    intro q
    simp_rw [show ∀ n, f n 0 q = RA (u n) 0 q from fun _ => rfl,RA,hRead0]
    exact ((hCont q).tendsto _).comp
      (gauge_eval E (fun n => ASDWeightedGauge.ContinuousGauge.ofSmooth E (u n).val) w hw q)
  exact ⟨1,R w 0,zero_le_one,aestronglyMeasurable_of_tendsto_ae atTop hMeas hLim,
    hMeas,Eventually.of_forall (hb w),
    fun n => Eventually.of_forall (hb (ASDWeightedGauge.ContinuousGauge.ofSmooth E (u n).val)),
    hLim⟩

private theorem pointwise_sobolev :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let μ := S.measure;
  let H := S.endGeometry;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  let F := ASDWeightedGauge.EndModel;
  let V := ASDWeightedGauge.EndFiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let TanMap := Model 4 →L[ℝ] Model 4;
  let EndMap := F →L[ℝ] F;
  let T := CovariantSobolev.Tensor (n := 4) (V := V);
  let b := ASDWeightedGauge.endCoefficientBasis;
  let R {p : ℕ} (a : T p) := CovariantSobolev.weightedJet F g S.nativeEnd.val b (fun _ => 1) a;
  S.GeometryConditions →
    ∀ (p : ℕ) (a : ℕ → T p) (ha : ∀ n, CovariantSobolev.SmoothTensor F (a n))
      (k : ℕ),
    (∀ n, MemLp (R (a n) k) 2 μ) →
    (∀ n, MemLp (R (a n) (k+1)) 2 μ) →
    ∃ K : ℝ, 0 ≤ K ∧ (∀ n, MemLp (R (a n) k) 4 μ) ∧
      ∀ n, (eLpNorm (R (a n) k) 4 μ).toReal ≤
        K * ((eLpNorm (R (a n) k) 2 μ).toReal + (eLpNorm (R (a n) (k+1)) 2 μ).toReal) := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) := FramedSU2Bundle.normedFiber S.bundle
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) := FramedSU2Bundle.hermitianFiber S.bundle
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) := FramedSU2Bundle.realNormedFiber S.bundle
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) := FramedSU2Bundle.scalarTower S.bundle
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) := ASDAdjoint.fiberFiniteDimensional S.bundle
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) := ASDAdjoint.fiberCompleteSpace S.bundle
  letI : MeasurableSpace P := borel P
  intro E J g Aref Dref μ H
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro F V Tan _ _ T b R hGeom p a ha k hlo hhi
  let read {p : ℕ} (U : T p) (q : P) := CFCMetricReadout.originalTensorReadout F g q b (U q)
  let Jat (n l : ℕ) := EndHigherCovariantJets.smoothEndJetTensor E H g Aref S.nativeEnd (a n) (ha n) l
  have hJ (n l : ℕ) : CovariantSobolev.SmoothTensor F (Jat n l) :=
    EndHigherCovariantJets.smoothEndJetTensor_smooth E H g Aref S.nativeEnd (a n) (ha n) l
  have hRead (n l : ℕ) : read (Jat n l) = R (a n) l := by
    funext q
    apply PiLp.ext
    intro i
    have e := congrFun (EndHigherCovariantJets.smoothEndJetTensor_full_value E H g Aref S.nativeEnd
      (a n) (ha n) l q) (fun a => CovariantSobolev.metricFrame g q (i.1 a))
    change CovariantSobolev.metricFiberCoefficient F b q
        ((Jat n l) q (fun j => CovariantSobolev.metricFrame g q (i.1 j))) i.2 =
      1 * CovariantSobolev.metricFiberCoefficient F b q
        (CovariantSobolev.jetAt F g S.nativeEnd.val (a n) l q
          (fun j => CovariantSobolev.metricFrame g q (i.1 j))) i.2
    rw [e,one_mul]
  let next (n : ℕ) := EndHigherCovariantJets.endFirstTensor E H g S.nativeEnd.val
    (Jat n k) (hJ n k)
  have hNext (n : ℕ) : next n = Jat n (k+1) :=
    (EndHigherCovariantJets.smoothEndJetTensor_succ E H g Aref S.nativeEnd (a n) (ha n) k).symm
  have hNextRead (n : ℕ) : read (next n) = R (a n) (k+1) :=
    (congrArg (fun a : T (Rank p (k+1)) => read a) (hNext n)).trans (hRead n (k+1))
  obtain ⟨C,hC,_,hEst⟩ := actual_native_end_tensor_regional_sobolev S
    (same_original_scalar_regional_windows_glue S hGeom (original_scalar_compact_chart_estimate S hGeom))
  have hs (n : ℕ) : eLpNorm (R (a n) k) 4 μ ≤ C *
      (eLpNorm (R (a n) k) 2 μ + eLpNorm (R (a n) (k+1)) 2 μ) := by
    have h := hEst (Rank p k) (Jat n k) (hJ n k)
    change MemLp (read (Jat n k)) 2 μ → MemLp (read (next n)) 2 μ →
      eLpNorm (read (Jat n k)) 4 μ ≤ C * (eLpNorm (read (Jat n k)) 2 μ +
      eLpNorm (read (next n)) 2 μ) at h
    rw [hRead n k,hNextRead n] at h
    exact h (hlo n) (hhi n)
  have hFin (n : ℕ) : C * (eLpNorm (R (a n) k) 2 μ +
      eLpNorm (R (a n) (k+1)) 2 μ) ≠ ⊤ :=
    ENNReal.mul_ne_top hC (ENNReal.add_ne_top.mpr
      ⟨(hlo n).eLpNorm_ne_top,(hhi n).eLpNorm_ne_top⟩)
  refine ⟨C.toReal, ENNReal.toReal_nonneg, ?_,?_⟩
  · intro n
    exact (hs n).trans_lt (lt_top_iff_ne_top.mpr (hFin n))
  · intro n
    have hh := ENNReal.toReal_mono (hFin n) (hs n)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_add (hlo n).eLpNorm_ne_top
      (hhi n).eLpNorm_ne_top] at hh

theorem the_same_original_compact_open_arrows_recover_every_positive_jet :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    S.GeometryConditions → Measured S →
    ∀ (un : ℕ → ArrowCore S) (an bn : ℕ → ConnCore S) (a b : S.Configuration)
      (g : ASDWeightedGauge.ContinuousGauge S.bundle),
    (∀ n,
      let G := S.completion
      let P := ASDGeometry.Complement G
      let E := S.bundle
      let H := S.endGeometry
      letI := G.ambientCharts
      letI := G.ambientManifold
      letI := H.fiberBundle
      letI := H.vectorBundle
      letI := H.smoothBundle
      let T := CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E)
      let U : T 0 := ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E (un n).val)
      let δ : T 1 := EndHigherCovariantJets.endFirstTensor E H S.metricData.metric
        S.nativeEnd.val U (un n).property.2.1
      let incl (q : P) := (ASDAdjoint.adjointSubmodule (E.Fiber q)).subtypeL
      let Gc : T 1 := fun q => (incl q).compContinuousMultilinearMap ((an n).val.val q)
      let Bc : T 1 := fun q => (incl q).compContinuousMultilinearMap ((bn n).val.val q)
      let Mul (q : P) := originalEndMultiplication (E.Fiber q)
      δ = (fun q => blockProduct (Mul q) (U q) (Gc q)) -
          (fun q => blockProduct (Mul q) (Bc q) (U q))) →
    Tendsto (connRead S ∘ an) atTop (𝓝 a.val) →
    Tendsto (connRead S ∘ bn) atTop (𝓝 b.val) →
    Tendsto (fun n => (arrowRead S (un n)).1) atTop (𝓝 g) →
    ∃ v : ASDWeightedGauge.PositiveJetSpace S.measure S.order,
      Tendsto (fun n => (arrowRead S (un n)).2) atTop (𝓝 v) := by
  classical
  intro K disk ν omega S hGeom hM un an bn a c w he ha hc hw
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  let E := S.bundle
  let J := S.adjoint
  let H := S.endGeometry
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (E.Fiber q) := FramedSU2Bundle.normedFiber E
  letI : ∀ q : P, InnerProductSpace ℂ (E.Fiber q) := FramedSU2Bundle.hermitianFiber E
  letI : ∀ q : P, NormedSpace ℝ (E.Fiber q) := FramedSU2Bundle.realNormedFiber E
  letI : ∀ q : P, IsScalarTower ℝ ℂ (E.Fiber q) := FramedSU2Bundle.scalarTower E
  letI : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) := ASDAdjoint.fiberFiniteDimensional E
  letI : ∀ q : P, CompleteSpace (E.Fiber q) := ASDAdjoint.fiberCompleteSpace E
  letI : MeasurableSpace P := borel P
  let g := S.metricData.metric
  let μ := S.measure
  let Aref := S.reference.val.val
  let Dref := S.nativeAdjoint
  let DE := S.nativeEnd
  let m := S.order
  let F := ASDWeightedGauge.EndModel
  let V := ASDWeightedGauge.EndFiber E
  let T := CovariantSobolev.Tensor (n := 4) (V := V)
  let A := Aref
  let D := DE
  let read {p : ℕ} (a : T p) := CovariantSobolev.weightedJet F g D.val
    ASDWeightedGauge.endCoefficientBasis (fun _ => 1) a
  have hTan := fun q : P => (hM.1 q).2.2.2
  have hAdj := fun q : P => (hM.1 q).1
  have hEnd := hM.2
  let r := ASDWeightedGauge.endCoefficientDimension
  let b := ASDWeightedGauge.endCoefficientBasis
  let U (n : ℕ) : T 0 := ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E (un n).val)
  have hU (n : ℕ) : CovariantSobolev.SmoothTensor F (U n) := (un n).property.2.1
  let δ (n : ℕ) : T 1 := EndHigherCovariantJets.endFirstTensor E H g D.val (U n) (hU n)
  let incl (q : P) := (ASDAdjoint.adjointSubmodule (E.Fiber q)).subtypeL
  let Gc (n : ℕ) : T 1 := fun q => (incl q).compContinuousMultilinearMap ((an n).val.val q)
  have hGc (n : ℕ) : CovariantSobolev.SmoothTensor F (Gc n) :=
    (OriginalASDPhysicalSmallGaugeAndCoulombSlice.originalAdjointEnd_inclusion_commutesWithNativeJets
      S 1 (an n).val.val (an n).val.property.1).1
  have hG2 (j : ℕ) (hj : j < m) : measured_limit μ 2 (fun n => read (Gc n) j) := by
    apply (same_adjoint_end_measured_slots S hTan hEnd hAdj 1
      (fun n => (an n).val.val) (fun n => (an n).val.property.1) j).mpr
    let i : Fin ((m-1)+1) := ⟨j,by omega⟩
    let graph := ASDDomains.jetMap E J S.atlas g μ A Dref 1 (m-1)
    have lim : Tendsto (fun n => (graph (an n)).ofLp i) atTop (𝓝 (a.val.ofLp i)) :=
      ((PiLp.continuous_apply 2 _ i).tendsto a.val).comp ha
    exact ⟨fun n => (graph (an n)).ofLp i,a.val.ofLp i,lim,
      fun n => ((an n).val.property.2 i).coeFn_toLp⟩
  have hG4 (j : ℕ) (hj : j+1 < m) : measured_limit μ 4 (fun n => read (Gc n) j) :=
    actual_end_measured_l4 S hGeom 1 Gc hGc j (hG2 j (by omega)) (hG2 (j+1) hj)
  let Bc (n : ℕ) : T 1 := fun q => (incl q).compContinuousMultilinearMap ((bn n).val.val q)
  have hBc (n : ℕ) : CovariantSobolev.SmoothTensor F (Bc n) :=
    (OriginalASDPhysicalSmallGaugeAndCoulombSlice.originalAdjointEnd_inclusion_commutesWithNativeJets
      S 1 (bn n).val.val (bn n).val.property.1).1
  have hB2 (j : ℕ) (hj : j < m) : measured_limit μ 2 (fun n => read (Bc n) j) := by
    apply (same_adjoint_end_measured_slots S hTan hEnd hAdj 1
      (fun n => (bn n).val.val) (fun n => (bn n).val.property.1) j).mpr
    let i : Fin ((m-1)+1) := ⟨j,by omega⟩
    let graph := ASDDomains.jetMap E J S.atlas g μ A Dref 1 (m-1)
    have lim : Tendsto (fun n => (graph (bn n)).ofLp i) atTop (𝓝 (c.val.ofLp i)) :=
      ((PiLp.continuous_apply 2 _ i).tendsto c.val).comp hc
    exact ⟨fun n => (graph (bn n)).ofLp i,c.val.ofLp i,lim,
      fun n => ((bn n).val.property.2 i).coeFn_toLp⟩
  have hB4 (j : ℕ) (hj : j+1 < m) : measured_limit μ 4 (fun n => read (Bc n) j) :=
    actual_end_measured_l4 S hGeom 1 Bc hBc j (hB2 j (by omega)) (hB2 (j+1) hj)
  have hU0 : bounded_limit μ (fun n => read (U n) 0) := zero_read S hTan hEnd un w hw
  have hUMem (j : ℕ) (hj : 0 < j) (hk : j ≤ m) (n : ℕ) :
      MemLp (read (U n) j) 2 μ := by
    let i : Fin m := ⟨j-1,by omega⟩
    have hi : i.val+1 = j := by dsimp [i]; omega
    rw [← hi]
    exact (un n).property.2.2 i
  let Mul (q : P) := originalEndMultiplication (E.Fiber q)
  let p₁ (n : ℕ) : T 1 := fun q => blockProduct (Mul q) (U n q) (Gc n q)
  have hp₁ (n : ℕ) := ordered_product_reads S 0 1 (U n) (Gc n) (hU n) (hGc n)
  let p₂ (n : ℕ) : T 1 := fun q => blockProduct (Mul q) (Bc n q) (U n q)
  have hp₂ (n : ℕ) := ordered_product_reads S 1 0 (Bc n) (U n) (hBc n) (hU n)
  have hδ (n : ℕ) : δ n = p₁ n - p₂ n := he n
  have hshift (j n : ℕ) (q : P) :
      cast_block r (degree_one_rank_shift j).symm (read (U n) (j+1) q) =
        ((splits j).map fun o => split_product r 0 1 o (endModelProduct r b)
          (read (U n) (OrderedSplit.left o) q) (read (Gc n) (OrderedSplit.right o) q)).sum -
        ((splits j).map fun o => split_product r 1 0 o (endModelProduct r b)
          (read (Bc n) (OrderedSplit.left o) q) (read (U n) (OrderedSplit.right o) q)).sum := by
    have hstep : read (δ n) j q =
        cast_block r (degree_one_rank_shift j).symm (read (U n) (j+1) q) :=
      shift_native_end_jet_readout S (U n) (hU n) j q
    rw [← hstep,hδ]
    have hs := (native_end_subtract_reads S 1 (p₁ n) (p₂ n) (hp₁ n).1 (hp₂ n).1).2 j q
    exact hs.trans (congrArg₂ (· - ·) ((hp₁ n).2 j q) ((hp₂ n).2 j q))
  have hAll := all_jets μ r m (endModelProduct r b) (fun n => read (U n))
    (fun n => read (Gc n)) (fun n => read (Bc n)) hU0 hUMem
    (fun j _ _ => actual_end_measured_l4 S hGeom 0 U hU j)
    hG2 hG4 hB2 hB4 (fun j hj hk => pointwise_sobolev S hGeom 0 U hU j
      (hUMem j hj hk.le) (hUMem (j+1) (Nat.succ_pos _) hk)) hshift
  have hPos (i : Fin m) : measured_limit μ 2 (fun n => read (U n) (i.val + 1)) :=
    hAll _ (Nat.succ_pos _) i.isLt
  choose v L hL hRead using hPos
  have hslot (n : ℕ) (i : Fin m) : (arrowRead S (un n)).2.ofLp i = v i n :=
    Lp.ext (((un n).property.2.2 i).coeFn_toLp.trans (hRead i n).symm)
  refine ⟨WithLp.toLp 2 L,?_⟩
  apply (PiLp.continuous_toLp 2 _ |>.tendsto L).comp
  apply tendsto_pi_nhds.mpr
  intro i
  exact (hL i).congr (fun n => (hslot n i).symm)

end KnotHolonomy.ProofExecution20261113.OriginalNativeWeakGaugeArrowsRecoverAllPositiveJets
