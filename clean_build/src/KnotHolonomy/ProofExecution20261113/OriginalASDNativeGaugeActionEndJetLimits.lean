import KnotHolonomy.ProofExecution20261113.OriginalASDActualGaugeGroupFromItsPositiveEndJets
import KnotHolonomy.ProofExecution20261113.OriginalASDSmoothPhysicalReadoutDeterminesAllItsActualJets
import KnotHolonomy.ProofExecution20261113.OriginalASDSelectedEndGeometryPreservesItsPhysicalNativeConnection
import KnotHolonomy.ProofExecution20261113.OriginalASDSmoothPhysicalRepresentativeIdentifiesItsActualFirstNativeJet

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 17000000

open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.ProofExecution20261113 Module
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActionEndJetLimits
universe u


open private originalGauge_closureHasItsWeakJets from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeightedCore
open private actual_same_core_has_native_slot_limits
  bounded_factor_l2 bounded_factor_read bounded_factor_tendsto same_four_bilinear_limit
  finite_list_lp_sum_ae finite_list_lp_sum_tendsto from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualGaugeGroupFromItsPositiveEndJets

private theorem measured_tensor_readout_injective
    {n r p : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
    [IsManifold (𝓡 n) ∞ M]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : M → Type*} [∀ q, NormedAddCommGroup (V q)] [∀ q, InnerProductSpace ℝ (V q)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
    [ContMDiffVectorBundle ∞ F V (𝓡 n)]
    (g : SmoothMetric (n := n) M) (b : Module.Basis (Fin r) ℝ F) (q : M) :
    Function.Injective (CFCMetricReadout.originalTensorReadout (V := V) (p := p) F g q b) := by
  let B : Module.Basis (Fin n) ℝ (TangentSpace (𝓡 n) q) :=
    (CFCMetricReadout.originalMetricONB g q).toBasis.map (PhysicalTangentMetric.PhysicalTangent.toNative g q)
  have hB (i : Fin n) : B i = CovariantSobolev.metricFrame g q i := by
    simp [B,CFCMetricReadout.originalMetricONB_full_value]
  let f := CFCMetricReadout.originalFiberIsometry (V := V) F q b
  intro T U h
  apply ContinuousMultilinearMap.toMultilinearMap_injective
  apply Module.Basis.ext_multilinear (fun _ : Fin p => B)
  intro v
  apply f.injective
  apply PiLp.ext
  intro i
  have hi := congrArg (fun z : EuclideanSpace ℝ ((Fin p → Fin n) × Fin r) => z (v,i)) h
  change CovariantSobolev.metricFiberCoefficient F b q (T fun j => B (v j)) i =
    CovariantSobolev.metricFiberCoefficient F b q (U fun j => B (v j)) i
  simpa only [CFCMetricReadout.originalTensorReadout_full_value,hB] using hi

private theorem same_measured_tensor
    {n r p : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
    [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : M → Type*} [∀ q, NormedAddCommGroup (V q)] [∀ q, InnerProductSpace ℝ (V q)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
    [ContMDiffVectorBundle ∞ F V (𝓡 n)]
    (g : SmoothMetric (n := n) M) (b : Module.Basis (Fin r) ℝ F)
    (μ : Measure M) (T U : CovariantSobolev.Tensor (n := n) (V := V) p)
    (h : CovariantWeakSobolev.weightedTensor F g b (fun _ => 1) T =ᵐ[μ]
      CovariantWeakSobolev.weightedTensor F g b (fun _ => 1) U) :
    ∀ᵐ q ∂μ, T q = U q := by
  filter_upwards [h] with q hq
  apply measured_tensor_readout_injective F g b q
  simpa [CovariantWeakSobolev.weightedTensor, CFCMetricReadout.originalTensorReadout] using hq

set_option maxHeartbeats 2600000 in
theorem literal_action_of_existence :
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
  S.GeometryConditions →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  (∀ a : P, @Measurable P EndMap (borel P) (borel EndMap)
    (fun q => ((trivializationAt F V q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt F V a).symmL ℝ q))) →
  let m := S.order;
  let Config := ASDClosedGraph.Configuration E J S.atlas g μ S.reference S.nativeAdjoint m;
  let Gauge := S.Gauge;
  let W := ASDWeightedGauge.WeakJets E m;
  let Realizes := fun (a : Config) (aa : ASDAdjoint.CovariantTensor E 1) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref S.nativeAdjoint 1 (m - 1)
      (fun _ => 1) a aa;
  (∀ (u : Gauge) (a : Config), ∃ b : Config,
    ASDWeightedGauge.Intertwines E H S.atlas g μ m J S.reference S.nativeAdjoint
      S.nativeEnd (fun _ => 1) u a b) →
  ∃ act : Gauge → Config → Config,
    (∀ u a, ASDWeightedGauge.Intertwines E H S.atlas g μ m J S.reference S.nativeAdjoint
      S.nativeEnd (fun _ => 1) u a (act u a)) ∧
    (∀ (u : Gauge) (a b : Config),
      ASDWeightedGauge.Intertwines E H S.atlas g μ m J S.reference S.nativeAdjoint
        S.nativeEnd (fun _ => 1) u a b → b = act u a) ∧
    (∀ (u : Gauge) (a : Config) (aa bb : ASDAdjoint.CovariantTensor E 1) (T : W),
      Realizes a aa → Realizes (act u a) bb →
      ASDWeightedGauge.WeakJetRealization E H g μ Aref S.nativeEnd m u.val.1 u.val.2 T →
      ∀ hm : 0 < m, ∀ᵐ q ∂μ, ∀ (v : Tan q) (s : E.Fiber q),
        ASDAdjoint.AdjointFiber.toEnd _ (bb q (fun _ => v)) s =
          u.val.1.map q
            (ASDAdjoint.AdjointFiber.toEnd _ (aa q (fun _ => v)) ((u.val.1.map q).symm s)) -
          ASDAdjoint.FrobeniusEnd.toEnd _ (T ⟨1,by omega⟩ q (fun _ => v)) ((u.val.1.map q).symm s)) ∧
    ASDWeightedGauge.OriginalActionGoal E H S.atlas g μ m J S.reference S.nativeAdjoint S.nativeEnd
 := by
  classical
  intro K disk ν omega S
  dsimp only
  intro hGeom _hTan _hEnd existsAction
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
  let A := S.reference.val.val
  let m := S.order
  let Config := S.Configuration
  let Weak := ASDWeightedGauge.WeakJets E m
  let Ad := ASDAdjoint.AdjointModel
  let End := ASDWeightedGauge.EndModel
  let Read := ASDDomains.zeroJet E J S.atlas g μ A S.nativeAdjoint 1 (m - 1)
  let Realizes := fun (a : Config) (aa : ASDAdjoint.CovariantTensor E 1) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ A S.nativeAdjoint 1 (m - 1) (fun _ => 1) a aa
  let RealizesGauge := fun (u : S.Gauge) (T : Weak) =>
    ASDWeightedGauge.WeakJetRealization E H g μ A S.nativeEnd m u.val.1 u.val.2 T
  let Rel := ASDWeightedGauge.Intertwines E H S.atlas g μ m J S.reference S.nativeAdjoint
    S.nativeEnd (fun _ => 1)
  have hm : 0 < m := lt_of_lt_of_le (by decide : 0 < 4) hGeom.order_admissible
  let i : Fin (m + 1) := ⟨1, by omega⟩
  have hSamePhys (a : Config) (aa aa' : ASDAdjoint.CovariantTensor E 1)
      (ha : Realizes a aa) (ha' : Realizes a aa') : ∀ᵐ q ∂μ, aa q = aa' q :=
    same_measured_tensor Ad g ASDDomains.coefficientBasis μ aa aa' (ha.trans ha'.symm)
  have hSameWeak (u : S.Gauge) (T T' : Weak)
      (h : RealizesGauge u T) (h' : RealizesGauge u T') : ∀ᵐ q ∂μ, T i q = T' i q := by
    let z : Fin m := ⟨0,hm⟩
    have hi : z.succ = i := Fin.ext rfl
    have he := same_measured_tensor End g ASDWeightedGauge.endCoefficientBasis μ
      (T z.succ) (T' z.succ) ((h.2.2 z).trans (h'.2.2 z).symm)
    exact he
  have hFormula (u : S.Gauge) (a b : Config) (hab : Rel u a b)
      (aa bb : ASDAdjoint.CovariantTensor E 1) (T : Weak)
      (ha : Realizes a aa) (hb : Realizes b bb) (hT : RealizesGauge u T) :
      ∀ᵐ q ∂μ, ∀ (v : TangentSpace (𝓡 4) q) (s : E.Fiber q),
        ASDAdjoint.AdjointFiber.toEnd _ (bb q (fun _ => v)) s =
          u.val.1.map q
            (ASDAdjoint.AdjointFiber.toEnd _ (aa q (fun _ => v)) ((u.val.1.map q).symm s)) -
          ASDAdjoint.FrobeniusEnd.toEnd _ (T i q (fun _ => v)) ((u.val.1.map q).symm s) := by
    obtain ⟨a₀,b₀,T₀,ha₀,hb₀,hT₀,_hm,hrel⟩ := hab
    filter_upwards [hrel hm,hSamePhys a aa a₀ ha ha₀,hSamePhys b bb b₀ hb hb₀,
      hSameWeak u T T₀ hT hT₀] with q hq hA hB hW
    intro v s
    rw [hA,hB,hW]
    have h := hq v ((u.val.1.map q).symm s)
    rw [ContinuousLinearEquiv.apply_symm_apply] at h
    apply eq_sub_iff_add_eq.mpr
    rw [add_comm]
    exact h
  choose act hAct using existsAction
  have hUnique (u : S.Gauge) (a b : Config) (hb : Rel u a b) : b = act u a := by
    have hb' := hb
    obtain ⟨aa,bb,T,ha,hbb,hT,_,_⟩ := hb'
    obtain ⟨_,cc,_,_,hcc,_,_,_⟩ := hAct u a
    have hL := hFormula u a b hb aa bb T ha hbb hT
    have hR := hFormula u a (act u a) (hAct u a) aa cc T ha hcc hT
    apply AdjointZeroJetFaithfulness.zeroJetFaithfulGoal E J S.atlas g μ A
      S.nativeAdjoint 1 (m - 1) hGeom.volume
    apply Lp.ext
    filter_upwards [hL,hR,hbb,hcc] with q hqL hqR hbq hcq
    have tensorEq : bb q = cc q := by
      apply ContinuousMultilinearMap.ext
      intro args
      apply Subtype.ext
      apply ContinuousLinearMap.ext
      intro s
      have hargs : (fun _ : Fin 1 => args 0) = args := funext fun j =>
        congrArg args (Subsingleton.elim 0 j)
      have h := (hqL (args 0) s).trans (hqR (args 0) s).symm
      rw [hargs] at h
      exact h
    change CovariantWeakSobolev.weightedTensor Ad g ASDDomains.coefficientBasis
      (fun _ => 1) bb q = (1 : ℝ) • Read b q at hbq
    change CovariantWeakSobolev.weightedTensor Ad g ASDDomains.coefficientBasis
      (fun _ => 1) cc q = (1 : ℝ) • Read (act u a) q at hcq
    rw [one_smul] at hbq hcq
    refine hbq.symm.trans (?_ : _ = Read (act u a) q)
    rw [← hcq]
    simpa [CovariantWeakSobolev.weightedTensor, CFCMetricReadout.originalTensorReadout] using
      congrArg (CFCMetricReadout.originalTensorReadout
        (V := ASDAdjoint.Fiber E) Ad g q ASDDomains.coefficientBasis) tensorEq
  refine ⟨act,hAct,hUnique,?_,?_⟩
  · intro u a aa bb T ha hb hT h
    exact hFormula u a (act u a) (hAct u a) aa bb T ha hb hT
  · intro _ u a
    exact ⟨act u a,hAct u a,fun b hb => hUnique u a b hb⟩


open private CFCWord CFCBlock CFCFiber end_block_slot end_block_product end_block_product_apply
  endModelProduct preferred_end_coefficient_product end_orders_add
  MeasuredEndSlotConvergence BoundedEndZeroConvergence
  actual_native_end_tensor_regional_sobolev actual_end_tensor_subtracts_smoothly from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualGaugeGroupFromItsPositiveEndJets
open private OrderedSplit OrderedSplit.left OrderedSplit.right rank_normal
  pack splits leftDirections rightDirections parts list_splits list_get_eval from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeBracketHasExactAllOrderOrderedLeibniz
open private pack_directionMap from
  KnotHolonomy.ProofExecution20261113.OriginalASDWeightConjugatedConnectionDifferenceHasItsSameHigherClosedAction
open private originalEndMultiplication originalNativeEndTensorProduct_allOrderedJets from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndProductAndBorelJets

private def measured_limit {P X : Type*} [MeasurableSpace P] [NormedAddCommGroup X]
    (μ : Measure P) (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : ℕ → P → X) : Prop :=
  ∃ (v : ℕ → Lp X p μ) (V : Lp X p μ),
    Tendsto v atTop (𝓝 V) ∧ ∀ n, (v n : P → X) =ᵐ[μ] f n

private def bounded_limit {P X : Type*} [MeasurableSpace P] [NormedAddCommGroup X]
    (μ : Measure P) (f : ℕ → P → X) : Prop :=
  ∃ (C : ℝ) (F : P → X), 0 ≤ C ∧ AEStronglyMeasurable F μ ∧
    (∀ n, AEStronglyMeasurable (f n) μ) ∧ (∀ᵐ q ∂μ, ‖F q‖ ≤ C) ∧
    (∀ n, ∀ᵐ q ∂μ, ‖f n q‖ ≤ C) ∧ (∀ᵐ q ∂μ, Tendsto (fun n => f n q) atTop (𝓝 (F q)))

section MeasuredProducts

variable {P X Y Z : Type*} [MeasurableSpace P]
  [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedAddCommGroup Z]
  [NormedSpace ℝ X] [NormedSpace ℝ Y] [NormedSpace ℝ Z]
  (μ : Measure P) (B : X →L[ℝ] Y →L[ℝ] Z) {f : ℕ → P → X} {g : ℕ → P → Y}

private theorem measured_product_bounded_left
    (hf : bounded_limit μ f) (hg : measured_limit μ 2 g) :
    measured_limit μ 2 (fun n q => B (f n q) (g n q)) := by
  obtain ⟨C,U,hC,hU,hm,hUbd,hfbd,hfLim⟩ := hf
  obtain ⟨v,V,hv,hRead⟩ := hg
  refine ⟨fun n => bounded_factor_l2 μ B (f n) (hm n) C hC (hfbd n) (v n),
    bounded_factor_l2 μ B U hU C hC hUbd V,
    bounded_factor_tendsto μ B f U hm hU C hC hfbd hUbd hfLim v V hv,?_⟩
  intro n
  filter_upwards [bounded_factor_read μ B (f n) (hm n) C hC (hfbd n) (v n),hRead n]
    with q hq hReadq
  exact hq.trans (congrArg (B (f n q)) hReadq)

private theorem measured_product_bounded_right
    (hf : measured_limit μ 2 f) (hg : bounded_limit μ g) :
    measured_limit μ 2 (fun n q => B (f n q) (g n q)) := by
  simpa only [ContinuousLinearMap.flip_apply] using measured_product_bounded_left μ B.flip hg hf

private theorem measured_product_four_four
    (hf : measured_limit μ 4 f) (hg : measured_limit μ 4 g) :
    measured_limit μ 2 (fun n q => B (f n q) (g n q)) := by
  obtain ⟨v,V,hv,hvRead⟩ := hf
  obtain ⟨w,W,hw,hwRead⟩ := hg
  obtain ⟨z,Z₀,hz,hRead⟩ := same_four_bilinear_limit μ B v V hv w W hw
  refine ⟨z,Z₀,hz,?_⟩
  intro n
  filter_upwards [hRead n,hvRead n,hwRead n] with q hq hvq hwq
  exact hq.trans (congrArg₂ (fun x y => B x y) hvq hwq)

end MeasuredProducts

private theorem measured_difference {P X : Type*} [MeasurableSpace P] [NormedAddCommGroup X]
    (μ : Measure P) (f g : ℕ → P → X)
    (hf : measured_limit μ 2 f) (hg : measured_limit μ 2 g) :
    measured_limit μ 2 (fun n q => f n q - g n q) := by
  obtain ⟨v,V,hv,hvRead⟩ := hf
  obtain ⟨w,W,hw,hwRead⟩ := hg
  refine ⟨fun n => v n - w n,V - W,hv.sub hw,?_⟩
  intro n
  filter_upwards [Lp.coeFn_sub (v n) (w n),hvRead n,hwRead n] with q hq hvq hwq
  exact hq.trans (congrArg₂ (· - ·) hvq hwq)

private theorem measured_list_sum {P X A : Type*} [MeasurableSpace P] [NormedAddCommGroup X]
    (μ : Measure P) (l : List A) (f : A → ℕ → P → X)
    (h : ∀ a, measured_limit μ 2 (f a)) :
    measured_limit μ 2 (fun n q => (l.map fun a => f a n q).sum) := by
  choose v V hv hRead using h
  refine ⟨fun n => (l.map fun a => v a n).sum,(l.map V).sum,
    finite_list_lp_sum_tendsto μ l v V hv,?_⟩
  intro n
  have hEach (l : List A) : ∀ᵐ q ∂μ, ∀ a ∈ l, v a n q = f a n q := by
    induction l with
    | nil => exact Eventually.of_forall (by simp)
    | cons a l ih =>
      filter_upwards [hRead a n,ih] with q hq hAll x hx
      rcases List.mem_cons.mp hx with hxa | hxl
      · subst x
        exact hq
      · exact hAll x hxl
  filter_upwards [finite_list_lp_sum_ae μ l (fun a => v a n),hEach l] with q hq hAll
  exact hq.trans (congrArg List.sum (List.map_congr_left hAll))

private theorem readout_transfer {P X Y : Type*} [MeasurableSpace P]
    [NormedAddCommGroup X] [NormedAddCommGroup Y] [CompleteSpace Y] (μ : Measure P)
    (f : ℕ → P → X) (g : ℕ → P → Y) (hf : measured_limit μ 2 f)
    (hmg : ∀ n, AEStronglyMeasurable (g n) μ)
    (hzero : ∀ n q, ‖f n q‖ = ‖g n q‖)
    (hdist : ∀ n m q, ‖f n q - f m q‖ = ‖g n q - g m q‖) :
    measured_limit μ 2 g := by
  obtain ⟨v,V,hv,hRead⟩ := hf
  have hmf (n : ℕ) : MemLp (f n) 2 μ := MemLp.ae_eq (hRead n) (Lp.memLp (v n))
  have hg (n : ℕ) : MemLp (g n) 2 μ :=
    (hmf n).congr_norm (hmg n) (Eventually.of_forall (hzero n))
  let w n := (hg n).toLp (g n)
  have hfLp (n : ℕ) : (hmf n).toLp (f n) = v n :=
    Lp.ext (((hmf n).coeFn_toLp).trans (hRead n).symm)
  have hD (n m : ℕ) : dist (w n) (w m) = dist (v n) (v m) := by
    rw [← hfLp n,← hfLp m]
    exact (EndPositiveJetLimitRecovery.lp_distance_of_point_norm
      (hmf n) (hmf m) (hg n) (hg m) (hdist n m)).symm
  have hw : CauchySeq w := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (hv.cauchySeq) ε hε
    exact ⟨N,fun n hn m hm => (hD n m).trans_lt (hN n hn m hm)⟩
  obtain ⟨W,hW⟩ := cauchySeq_tendsto_of_complete hw
  exact ⟨w,W,hW,fun n => (hg n).coeFn_toLp⟩

private abbrev Rank := CovariantSobolev.tensorRank

private def derivative_word {X : Type*} (p j : ℕ) (x : Fin (Rank p j) → X) : Fin j → X :=
  fun i => x (Fin.cast (rank_normal p j).symm (i.castAdd p))

private def tensor_word {X : Type*} (p j : ℕ) (x : Fin (Rank p j) → X) : Fin p → X :=
  fun i => x (Fin.cast (rank_normal p j).symm (i.natAdd j))

private theorem pack_words {X : Type*} (p j : ℕ) (x : Fin (Rank p j) → X) :
    pack p j (derivative_word p j x) (tensor_word p j x) = x := by
  funext l
  let i := Fin.cast (rank_normal p j) l
  change Fin.append (derivative_word p j x) (tensor_word p j x) i =
    x (Fin.cast (rank_normal p j).symm i)
  refine Fin.addCases ?_ ?_ i
  · intro i
    rw [Fin.append_left]
    rfl
  · intro i
    rw [Fin.append_right]
    rfl

private def split_product (r p t : ℕ) {j : ℕ} (s : OrderedSplit j)
    (B : CFCFiber r →L[ℝ] CFCFiber r →L[ℝ] CFCFiber r) :
    CFCBlock r (Rank p (OrderedSplit.left s)) →L[ℝ]
      CFCBlock r (Rank t (OrderedSplit.right s)) →L[ℝ] CFCBlock r (Rank (p + t) j) :=
  end_block_product r _ _ _ B
    (fun x => pack p _ (leftDirections s (derivative_word (p + t) j x))
      (fun i => tensor_word (p + t) j x (i.castAdd t)))
    (fun x => pack t _ (rightDirections s (derivative_word (p + t) j x))
      (fun i => tensor_word (p + t) j x (i.natAdd p)))

private theorem mixed_rank_product_measured {P : Type*} [MeasurableSpace P]
    (μ : Measure P) (r p t m j : ℕ) (s : OrderedSplit j)
    (htotal : 0 < p + t + j) (hmax : p + t + j ≤ m)
    (B : CFCFiber r →L[ℝ] CFCFiber r →L[ℝ] CFCFiber r)
    (f : ℕ → (k : ℕ) → P → CFCBlock r (Rank p k))
    (g : ℕ → (k : ℕ) → P → CFCBlock r (Rank t k))
    (hf0 : ∀ k, p + k = 0 → bounded_limit μ (fun n => f n k))
    (hg0 : ∀ k, t + k = 0 → bounded_limit μ (fun n => g n k))
    (hf2 : ∀ k, 0 < p + k → p + k ≤ m → measured_limit μ 2 (fun n => f n k))
    (hg2 : ∀ k, 0 < t + k → t + k ≤ m → measured_limit μ 2 (fun n => g n k))
    (hf4 : ∀ k, 0 < p + k → p + k < m → measured_limit μ 4 (fun n => f n k))
    (hg4 : ∀ k, 0 < t + k → t + k < m → measured_limit μ 4 (fun n => g n k)) :
    measured_limit μ 2 (fun n x => split_product r p t s B
      (f n (OrderedSplit.left s) x) (g n (OrderedSplit.right s) x)) := by
  have horder := end_orders_add s
  by_cases hleft : p + OrderedSplit.left s = 0
  · exact measured_product_bounded_left μ _ (hf0 _ hleft) (hg2 _ (by omega) (by omega))
  by_cases hright : t + OrderedSplit.right s = 0
  · exact measured_product_bounded_right μ _ (hf2 _ (by omega) (by omega)) (hg0 _ hright)
  exact measured_product_four_four μ _ (hf4 _ (by omega) (by omega))
    (hg4 _ (by omega) (by omega))



open private append_restrictions apply_append blockProduct blockProduct_append from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeBracketTensorHasItsLiteralFirstCovariantLeibnizRule
open private directionMap from
  KnotHolonomy.ProofExecution20261113.OriginalASDWeightConjugatedConnectionDifferenceHasItsSameHigherClosedAction
open private pack_zero from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeBracketHasExactAllOrderOrderedLeibniz

private theorem ordered_product_reads :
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
  let r := ASDWeightedGauge.endCoefficientDimension;
  let R {p : ℕ} (a : T p) := CovariantSobolev.weightedJet F g S.nativeEnd.val b (fun _ => 1) a;
  ∀ (p t : ℕ) (a : T p) (c : T t),
    CovariantSobolev.SmoothTensor F a → CovariantSobolev.SmoothTensor F c →
    let w : T (p + t) := fun q =>
      blockProduct (originalEndMultiplication (E.Fiber q)) (a q) (c q);
    CovariantSobolev.SmoothTensor F w ∧ ∀ (j : ℕ) (q : P),
      R w j q = ((splits j).map fun o =>
        split_product r p t o (endModelProduct r b)
          (R a (OrderedSplit.left o) q) (R c (OrderedSplit.right o) q)).sum := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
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
  intro F V Tan _ _ T b r R p t a c ha hc w
  let D := S.nativeEnd
  let M (q : P) := originalEndMultiplication (E.Fiber q)
  let JAt {p : ℕ} (z : T p) (j : ℕ) (q : P) :=
    CovariantSobolev.jetAt F g D.val z j q
  have hJ0 {p : ℕ} (z : T p) (q : P) (v : Fin p → Tan q) :
      JAt z 0 q v = z q v := by
    change z q (fun i => FiberBundle.extend (Model 4) (v i) q) = z q v
    simp only [FiberBundle.extend_apply_self]
  obtain ⟨x,hx,hJets⟩ := originalNativeEndTensorProduct_allOrderedJets S p t a c ha hc
  have hOrder (q : P) (j : ℕ) (d : Fin j → Tan q) (v : Fin p → Tan q) (u : Fin t → Tan q) :
      JAt x j q (pack (p + t) j d (Fin.append v u)) =
      ((splits j).map fun o =>
        M q (JAt a (OrderedSplit.left o) q (pack p _ (leftDirections o d) v))
          (JAt c (OrderedSplit.right o) q (pack t _ (rightDirections o d) u))).sum := by
    have h := hJets q j d v u
    rw [← list_splits j d,List.map_map] at h
    refine h.trans (congrArg List.sum ?_)
    apply List.map_congr_left
    intro o _
    exact congrArg₂ (fun x y => M q x y)
      (list_get_eval (JAt a · q) (leftDirections o d) v)
      (list_get_eval (JAt c · q) (rightDirections o d) u)
  have hw : x = w := by
    funext q
    apply ContinuousMultilinearMap.ext
    intro args
    let v (j : Fin p) := args (j.castAdd t)
    let u (j : Fin t) := args (j.natAdd p)
    rw [← append_restrictions args]
    have h := hJets q 0 Fin.elim0 v u
    change JAt x 0 q (pack (p+t) 0 Fin.elim0 (Fin.append v u)) =
      M q (JAt a 0 q (pack p 0 Fin.elim0 v)) (JAt c 0 q (pack t 0 Fin.elim0 u)) + 0 at h
    simp only [pack_zero,hJ0,add_zero] at h
    exact h.trans (blockProduct_append (M q) (a q) (c q) v u).symm
  refine ⟨hw ▸ hx,?_⟩
  intro j q
  apply PiLp.ext
  intro i
  let ζ : CFCWord (Rank (p+t) j) := i.1
  let d := derivative_word (p+t) j ζ
  let v (i : Fin p) := tensor_word (p+t) j ζ (i.castAdd t)
  let u (i : Fin t) := tensor_word (p+t) j ζ (i.natAdd p)
  let Z := CovariantSobolev.metricFrame g q
  have hvu : Fin.append v u = tensor_word (p+t) j ζ := append_restrictions _
  have hArg : pack (p+t) j (Z ∘ d) (Fin.append (Z ∘ v) (Z ∘ u)) = Z ∘ ζ := by
    change pack (p+t) j (Z ∘ d) (Fin.append (fun i => Z (v i)) (fun i => Z (u i))) = _
    rw [← apply_append Z v u]
    exact (pack_directionMap Z (p+t) j d (Fin.append v u)).symm.trans
      (congrArg (fun y => Z ∘ y) (by rw [hvu]; exact pack_words _ _ ζ))
  have hEq := hOrder q j (Z ∘ d) (Z ∘ v) (Z ∘ u)
  rw [hArg,hw] at hEq
  let CF := CFCMetricReadout.originalFiberIsometry F (V := V) q b
  have hSlot {p : ℕ} (z : T p) (k : ℕ) (η : CFCWord (Rank p k)) :
      end_block_slot r (Rank p k) η (R z k q) = CF (JAt z k q (Z ∘ η)) := by
    apply PiLp.ext
    intro i
    simp only [R,CovariantSobolev.weightedJet,one_mul]
    rfl
  let coord : V q →L[ℝ] ℝ :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin r => ℝ) i.2).comp CF.toContinuousLinearMap
  let proj := PiLp.proj (𝕜 := ℝ) 2 (fun _ : (CFCWord (Rank (p+t) j) × Fin r) => ℝ) i
  have hRead : (R w j q) i = coord (JAt w j q (Z ∘ ζ)) := by
    simp only [R,CovariantSobolev.weightedJet,one_mul]
    rfl
  rw [hRead, hEq, map_list_sum, List.map_map]
  change _ = proj (((splits j).map (fun o => split_product r p t o (endModelProduct r b)
    (R a (OrderedSplit.left o) q) (R c (OrderedSplit.right o) q))).sum)
  rw [map_list_sum,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro o _
  have hL : pack p (OrderedSplit.left o) (leftDirections o (Z ∘ d)) (Z ∘ v) =
      Z ∘ pack p (OrderedSplit.left o) (leftDirections o d) v :=
    (pack_directionMap Z p (OrderedSplit.left o) (leftDirections o d) v).symm
  have hR : pack t (OrderedSplit.right o) (rightDirections o (Z ∘ d)) (Z ∘ u) =
      Z ∘ pack t (OrderedSplit.right o) (rightDirections o d) u :=
    (pack_directionMap Z t (OrderedSplit.right o) (rightDirections o d) u).symm
  simp only [Function.comp_apply]
  rw [hL,hR]
  let η := pack p _ (leftDirections o d) v
  let θ := pack t _ (rightDirections o d) u
  change (CF (M q (JAt a (OrderedSplit.left o) q (Z ∘ η))
    (JAt c (OrderedSplit.right o) q (Z ∘ θ)))).ofLp i.2 =
    end_block_product r _ _ _ (endModelProduct r b)
      (fun x => pack p _ (leftDirections o (derivative_word (p+t) j x))
        (fun l => tensor_word (p+t) j x (l.castAdd t)))
      (fun x => pack t _ (rightDirections o (derivative_word (p+t) j x))
        (fun l => tensor_word (p+t) j x (l.natAdd p)))
      (R a (OrderedSplit.left o) q) (R c (OrderedSplit.right o) q) i
  rw [end_block_product_apply,hSlot,hSlot]
  exact congrArg (fun y : CFCFiber r => y i.2)
    (preferred_end_coefficient_product S q _ _)



private theorem measured_four_of_adjacent_two {P X Y : Type*} [MeasurableSpace P]
    [NormedAddCommGroup X] [NormedAddCommGroup Y] [CompleteSpace X] (μ : Measure P)
    (f : ℕ → P → X) (g : ℕ → P → Y)
    (hf : measured_limit μ 2 f) (hg : measured_limit μ 2 g)
    (hFour : ∀ n, MemLp (f n) 4 μ)
    (C : ℝ≥0∞) (hC : C ≠ ⊤)
    (hBound : ∀ n m, eLpNorm (f n - f m) 4 μ ≤
      C * (eLpNorm (f n - f m) 2 μ + eLpNorm (g n - g m) 2 μ)) :
    measured_limit μ 4 f := by
  obtain ⟨a,A,ha,hA⟩ := hf
  obtain ⟨b,B,hb,hB⟩ := hg
  let v (n : ℕ) := (hFour n).toLp (f n)
  have hLip (n m : ℕ) : ‖v n - v m‖ ≤ C.toReal * (‖a n - a m‖ + ‖b n - b m‖) := by
    have h := hBound n m
    have hV : (fun q => (v n - v m) q) =ᵐ[μ] f n - f m := by
      filter_upwards [Lp.coeFn_sub (v n) (v m),(hFour n).coeFn_toLp,(hFour m).coeFn_toLp]
        with q hq hn hm
      exact hq.trans (congrArg₂ (· - ·) hn hm)
    have hA' : (fun q => (a n - a m) q) =ᵐ[μ] f n - f m := by
      filter_upwards [Lp.coeFn_sub (a n) (a m),hA n,hA m] with q hq hn hm
      exact hq.trans (congrArg₂ (· - ·) hn hm)
    have hB' : (fun q => (b n - b m) q) =ᵐ[μ] g n - g m := by
      filter_upwards [Lp.coeFn_sub (b n) (b m),hB n,hB m] with q hq hn hm
      exact hq.trans (congrArg₂ (· - ·) hn hm)
    rw [← eLpNorm_congr_ae hV,← eLpNorm_congr_ae hA',
      ← eLpNorm_congr_ae hB'] at h
    have ha' := (Lp.memLp (a n - a m)).eLpNorm_ne_top
    have hb' := (Lp.memLp (b n - b m)).eLpNorm_ne_top
    have hR := ENNReal.toReal_mono (ENNReal.mul_ne_top hC
      (ENNReal.add_ne_top.mpr ⟨ha',hb'⟩)) h
    rw [ENNReal.toReal_mul,ENNReal.toReal_add ha' hb',
      ← Lp.norm_def,← Lp.norm_def,← Lp.norm_def] at hR
    exact hR
  have hCauchy : CauchySeq v := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let δ := ε / (2 * (C.toReal + 1))
    have hδ : 0 < δ := by dsimp [δ]; positivity
    obtain ⟨nA,hnA⟩ := Metric.cauchySeq_iff.mp (ha.cauchySeq) δ hδ
    obtain ⟨nB,hnB⟩ := Metric.cauchySeq_iff.mp (hb.cauchySeq) δ hδ
    refine ⟨max nA nB,fun n hn m hm => ?_⟩
    rw [dist_eq_norm]
    have hA' := hnA n ((le_max_left _ _).trans hn) m ((le_max_left _ _).trans hm)
    have hB' := hnB n ((le_max_right _ _).trans hn) m ((le_max_right _ _).trans hm)
    rw [dist_eq_norm] at hA' hB'
    have hδ' : C.toReal * (δ + δ) < ε := by
      have hS : (δ + δ) * (C.toReal + 1) = ε := by
        dsimp [δ]
        field_simp [show C.toReal + 1 ≠ 0 by positivity]
        ring
      nlinarith [ENNReal.toReal_nonneg (a := C)]
    exact (hLip n m).trans_lt ((mul_le_mul_of_nonneg_left
      (add_le_add hA'.le hB'.le) ENNReal.toReal_nonneg).trans_lt hδ')
  obtain ⟨V,hV⟩ := cauchySeq_tendsto_of_complete hCauchy
  exact ⟨v,V,hV,fun n => (hFour n).coeFn_toLp⟩

section DeterminantPairs

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

private theorem determinant_pair_add_left (D₀ : X [⋀^Fin 2]→L[ℂ] ℂ)
    (x y z : X) :
    D₀ ![x + y, z] =
      D₀ ![x, z] + D₀ ![y, z] := by
  let D := D₀.toAlternatingMap
  have h := D.map_update_add ![x, z] 0 x y
  have hxy : Function.update ![x, z] 0 (x + y) = ![x + y, z] := by
    funext i; fin_cases i <;> simp
  have hx : Function.update ![x, z] 0 x = ![x, z] := by
    funext i; fin_cases i <;> simp
  have hy : Function.update ![x, z] 0 y = ![y, z] := by
    funext i; fin_cases i <;> simp
  simpa [D, hxy, hx, hy] using h

private theorem determinant_pair_add_right (D₀ : X [⋀^Fin 2]→L[ℂ] ℂ)
    (x y z : X) :
    D₀ ![x, y + z] =
      D₀ ![x, y] + D₀ ![x, z] := by
  let D := D₀.toAlternatingMap
  have h := D.map_update_add ![x, y] 1 y z
  have hyz : Function.update ![x, y] 1 (y + z) = ![x, y + z] := by
    funext i; fin_cases i <;> simp
  have hy : Function.update ![x, y] 1 y = ![x, y] := by
    funext i; fin_cases i <;> simp
  have hz : Function.update ![x, y] 1 z = ![x, z] := by
    funext i; fin_cases i <;> simp
  simpa [D, hyz, hy, hz] using h

private theorem determinant_pair_smul_left (D₀ : X [⋀^Fin 2]→L[ℂ] ℂ)
    (c : ℂ) (x y : X) :
    D₀ ![c • x, y] = c * D₀ ![x, y] := by
  let D := D₀.toAlternatingMap
  have h := D.map_update_smul ![x, y] 0 c x
  have hc : Function.update ![x, y] 0 (c • x) = ![c • x, y] := by
    funext i; fin_cases i <;> simp
  have hx : Function.update ![x, y] 0 x = ![x, y] := by
    funext i; fin_cases i <;> simp
  simpa [D, hc, hx, smul_eq_mul] using h

private theorem determinant_pair_smul_right (D₀ : X [⋀^Fin 2]→L[ℂ] ℂ)
    (c : ℂ) (x y : X) :
    D₀ ![x, c • y] = c * D₀ ![x, y] := by
  let D := D₀.toAlternatingMap
  have h := D.map_update_smul ![x, y] 1 c y
  have hc : Function.update ![x, y] 1 (c • y) = ![x, c • y] := by
    funext i; fin_cases i <;> simp
  have hy : Function.update ![x, y] 1 y = ![x, y] := by
    funext i; fin_cases i <;> simp
  simpa [D, hc, hy, smul_eq_mul] using h

private theorem determinant_pair_self (D₀ : X [⋀^Fin 2]→L[ℂ] ℂ) (x : X) :
    D₀ ![x, x] = 0 := by
  exact D₀.map_eq_zero_of_eq ![x, x] (by simp) Fin.zero_ne_one

end DeterminantPairs

theorem derivative_of_smooth_gauge_is_adjoint :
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
  ∀ (u : ASDConfiguration.SmoothGauge E),
    let U : ASDWeightedGauge.EndSection E := fun q => (u.map q).toContinuousLinearMap;
    ASDWeightedGauge.SmoothEndSection E H U →
    ∀ (q : P) (v : Tan q),
      (show V q from
        (ASDAdjoint.FrobeniusEnd.toEnd _ (S.nativeEnd.val U q v)).comp
          ((u.map q).symm.toContinuousLinearMap)) ∈ ASDAdjoint.adjointSubmodule (E.Fiber q) := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) := FramedSU2Bundle.normedFiber S.bundle
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) := FramedSU2Bundle.hermitianFiber S.bundle
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) := FramedSU2Bundle.realNormedFiber S.bundle
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) := FramedSU2Bundle.scalarTower S.bundle
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) := ASDAdjoint.fiberFiniteDimensional S.bundle
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) := ASDAdjoint.fiberCompleteSpace S.bundle
  letI : MeasurableSpace P := borel P
  intro E J g A D μ H
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro F V Tan _ _ u U hU q v
  let K : E.Fiber q →L[ℂ] E.Fiber q :=
    (ASDAdjoint.FrobeniusEnd.toEnd _ (S.nativeEnd.val U q v)).comp
      ((u.map q).symm.toContinuousLinearMap)
  have hInf (x y : E.Fiber q) :
      (inner ℂ (K x) y + inner ℂ x (K y) = 0) ∧
      (E.Determinant q (K x) y + E.Determinant q x (K y) = 0) := by
    obtain ⟨s,hs,hsq⟩ := original_global_smooth_rank_two_section_with_value E q ((u.map q).symm x)
    obtain ⟨t,ht,htq⟩ := original_global_smooth_rank_two_section_with_value E q ((u.map q).symm y)
    let us (p : P) := u.map p (s p)
    let ut (p : P) := u.map p (t p)
    have hus : ASDAdjoint.SmoothOriginalSection E us := u.smooth.comp hs
    have hut : ASDAdjoint.SmoothOriginalSection E ut := u.smooth.comp ht
    have hx : us q = x := by simp only [us,hsq,ContinuousLinearEquiv.apply_symm_apply]
    have hy : ut q = y := by simp only [ut,htq,ContinuousLinearEquiv.apply_symm_apply]
    have hx' : u.map q (s q) = x := hx
    have hy' : u.map q (t q) = y := hy
    let Det := E.bundle.determinant q.val
    let a := A us q v
    let b := A ut q v
    let c := u.map q (A s q v)
    let d := u.map q (A t q v)
    have hKx : K x = a - c := by
      have e := S.nativeEnd.property.2 U s hU hs q v
      change (ASDAdjoint.FrobeniusEnd.toEnd _ (S.nativeEnd.val U q v)) ((u.map q).symm x) = _
      rw [← hsq]
      exact e
    have hKy : K y = b - d := by
      have e := S.nativeEnd.property.2 U t hU ht q v
      change (ASDAdjoint.FrobeniusEnd.toEnd _ (S.nativeEnd.val U q v)) ((u.map q).symm y) = _
      rw [← htq]
      exact e
    constructor
    · have h1 := S.reference.property.2.1 us ut hus hut q v
      have h2 := S.reference.property.2.1 s t hs ht q v
      rw [show (fun p => E.Hermitian p (us p) (ut p)) =
        (fun p => E.Hermitian p (s p) (t p)) from funext fun p => u.hermitian p (s p) (t p)] at h1
      have h := h1.symm.trans h2
      change E.Hermitian q a (ut q) + E.Hermitian q (us q) b = _ at h
      rw [← u.hermitian q (A s q v) (t q), ← u.hermitian q (s q) (A t q v),
        hx,hy,hx',hy'] at h
      change inner ℂ a y + inner ℂ x b = inner ℂ c y + inner ℂ x d at h
      rw [hKx,hKy,inner_sub_left,inner_sub_right]
      linear_combination h
    · have h1 := S.reference.property.2.2 us ut hus hut q v
      have h2 := S.reference.property.2.2 s t hs ht q v
      rw [show (fun p => E.Determinant p (us p) (ut p)) =
        (fun p => E.Determinant p (s p) (t p)) from funext fun p => u.determinant p (s p) (t p)] at h1
      have h := h1.symm.trans h2
      change E.Determinant q a (ut q) + E.Determinant q (us q) b = _ at h
      rw [← u.determinant q (A s q v) (t q), ← u.determinant q (s q) (A t q v),
        hx,hy,hx',hy'] at h
      change E.Determinant q a y + E.Determinant q x b =
        E.Determinant q c y + E.Determinant q x d at h
      have hl : E.Determinant q (a - c) y + E.Determinant q c y = E.Determinant q a y := by
        change Det ![a - c, y] + Det ![c,y] = Det ![a,y]
        rw [← determinant_pair_add_left Det,sub_add_cancel]
      have hr : E.Determinant q x (b - d) + E.Determinant q x d = E.Determinant q x b := by
        change Det ![x, b - d] + Det ![x,d] = Det ![x,b]
        rw [← determinant_pair_add_right Det,sub_add_cancel]
      rw [hKx,hKy]
      linear_combination h + hl + hr
  refine ⟨?_,?_⟩
  · apply skewAdjoint.mem_iff.mpr
    change K.adjoint = -K
    symm
    apply (ContinuousLinearMap.eq_adjoint_iff (-K) K).mpr
    intro x y
    rw [neg_apply,inner_neg_left]
    linear_combination -(hInf x y).1
  · apply LinearMap.mem_ker.mpr
    let f := H.unitaryFrame q q (mem_baseSet_trivializationAt F V q)
    let b := (EuclideanSpace.basisFun (Fin 2) ℂ).map f.symm
    let D₀ := E.bundle.determinant q.val
    let ell := D₀ ![b 0,b 1]
    have hEll : ell ≠ 0 := by
      intro h
      have hNorm := E.bundle.determinant_normalized q.val (b 0) (b 1)
      change ‖ell‖ ^ 2 = ‖b 0‖ ^ 2 * ‖b 1‖ ^ 2 - ‖inner ℂ (b 0) (b 1)‖ ^ 2 at hNorm
      rw [h,b.orthonormal.norm_eq_one,b.orthonormal.norm_eq_one,
        b.orthonormal.inner_eq_zero Fin.zero_ne_one] at hNorm
      norm_num at hNorm
    have hExpand (w : E.Fiber q) :
        w = inner ℂ (b 0) w • b 0 + inner ℂ (b 1) w • b 1 := by
      have h := b.toBasis.sum_repr w
      rw [Fin.sum_univ_two] at h
      simpa only [OrthonormalBasis.coe_toBasis,OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.repr_apply_apply] using h.symm
    have hL : D₀ ![K (b 0),b 1] = inner ℂ (b 0) (K (b 0)) * ell := by
      nth_rw 1 [hExpand (K (b 0))]
      rw [determinant_pair_add_left,determinant_pair_smul_left,
        determinant_pair_smul_left,determinant_pair_self,mul_zero,add_zero]
    have hR : D₀ ![b 0,K (b 1)] = inner ℂ (b 1) (K (b 1)) * ell := by
      nth_rw 1 [hExpand (K (b 1))]
      rw [determinant_pair_add_right,determinant_pair_smul_right,
        determinant_pair_smul_right,determinant_pair_self,mul_zero,zero_add]
    have h := (hInf (b 0) (b 1)).2
    change D₀ ![K (b 0),b 1] + D₀ ![b 0,K (b 1)] = 0 at h
    rw [hL,hR,← add_mul] at h
    change LinearMap.trace ℂ (E.Fiber q) K.toLinearMap = 0
    rw [LinearMap.trace_eq_sum_inner _ b,Fin.sum_univ_two]
    exact (mul_eq_zero.mp h).resolve_right hEll

open private same_original_scalar_regional_windows_glue original_scalar_compact_chart_estimate
  from KnotHolonomy.ProofExecution20261113.OriginalASDActualGaugeGroupFromItsPositiveEndJets

private theorem actual_end_measured_l4 :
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
    measured_limit μ 2 (fun n => R (a n) k) →
    measured_limit μ 2 (fun n => R (a n) (k+1)) →
    measured_limit μ 4 (fun n => R (a n) k) := by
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
  have hLin {p : ℕ} (a b : T p) : read (a - b) = read a - read b := by
    funext q
    exact map_sub (CFCMetricReadout.originalTensorReadout F g q ASDWeightedGauge.endCoefficientBasis)
      (a q) (b q)
  let next (n : ℕ) := EndHigherCovariantJets.endFirstTensor E H g S.nativeEnd.val
    (Jat n k) (hJ n k)
  have hNext (n : ℕ) : next n = Jat n (k+1) :=
    (EndHigherCovariantJets.smoothEndJetTensor_succ E H g Aref S.nativeEnd (a n) (ha n) k).symm
  have hNextRead (n : ℕ) : read (next n) = R (a n) (k+1) :=
    (congrArg (fun a : T (Rank p (k+1)) => read a) (hNext n)).trans (hRead n (k+1))
  obtain ⟨C,hC,_,hEst⟩ := actual_native_end_tensor_regional_sobolev S
    (same_original_scalar_regional_windows_glue S hGeom (original_scalar_compact_chart_estimate S hGeom))
  have hMem {X : Type} [NormedAddCommGroup X] (f : ℕ → P → X)
      (h : measured_limit μ 2 f) (n : ℕ) : MemLp (f n) 2 μ := by
    obtain ⟨v,V,hv,hRead⟩ := h
    exact MemLp.ae_eq (hRead n) (Lp.memLp (v n))
  have hMemLo (n : ℕ) := hMem (fun n => R (a n) k) hlo n
  have hMemHi (n : ℕ) := hMem (fun n => R (a n) (k+1)) hhi n
  refine measured_four_of_adjacent_two μ _ _ hlo hhi ?_ C hC ?_
  · intro n
    have h := hEst (Rank p k) (Jat n k) (hJ n k)
    change MemLp (read (Jat n k)) 2 μ → MemLp (read (next n)) 2 μ →
      eLpNorm (read (Jat n k)) 4 μ ≤ C * (eLpNorm (read (Jat n k)) 2 μ +
      eLpNorm (read (next n)) 2 μ) at h
    rw [hRead n k,hNextRead n] at h
    exact (h (hMemLo n) (hMemHi n)).trans_lt
      (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top hC (ENNReal.add_ne_top.mpr
        ⟨(hMemLo n).eLpNorm_ne_top,(hMemHi n).eLpNorm_ne_top⟩)))
  · intro n m
    obtain ⟨hs,hstep⟩ := actual_end_tensor_subtracts_smoothly S (Rank p k)
      (Jat n k) (Jat m k) (hJ n k) (hJ m k)
    let diff := Jat n k - Jat m k
    let diffNext := EndHigherCovariantJets.endFirstTensor E H g S.nativeEnd.val diff hs
    have hL : read diff = R (a n) k - R (a m) k := by
      rw [show diff = Jat n k - Jat m k from rfl,hLin,hRead,hRead]
    have hN : read diffNext = R (a n) (k+1) - R (a m) (k+1) := by
      have h := congrArg (fun z : T (Rank p (k+1)) => read z) hstep
      change read diffNext = read (next n - next m) at h
      rw [h,hLin,hNextRead,hNextRead]
    have h := hEst (Rank p k) diff hs
    change MemLp (read diff) 2 μ → MemLp (read diffNext) 2 μ →
      eLpNorm (read diff) 4 μ ≤ C * (eLpNorm (read diff) 2 μ + eLpNorm (read diffNext) 2 μ) at h
    rw [hL,hN] at h
    exact h ((hMemLo n).sub (hMemLo m)) ((hMemHi n).sub (hMemHi m))



private theorem measured_linear_map
    {P X Y : Type*} [MeasurableSpace P] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (μ : Measure P) (p : ℝ≥0∞) [Fact (1 ≤ p)] (L : X →L[ℝ] Y)
    (f : ℕ → P → X) (hf : measured_limit μ p f) :
    measured_limit μ p (fun n q => L (f n q)) := by
  obtain ⟨v,V,hv,hRead⟩ := hf
  let M := L.compLpL p μ
  refine ⟨fun n => M (v n),M V,(M.continuous.tendsto V).comp hv,?_⟩
  intro n
  filter_upwards [L.coeFn_compLpL (v n),hRead n] with q hq hq'
  exact hq.trans (congrArg L hq')

private theorem bounded_linear_map
    {P X Y : Type*} [MeasurableSpace P] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (μ : Measure P) (L : X →L[ℝ] Y)
    (f : ℕ → P → X) (hf : bounded_limit μ f) :
    bounded_limit μ (fun n q => L (f n q)) := by
  obtain ⟨C,U,hC,hU,hfm,hUb,hfb,hLim⟩ := hf
  have hOp (x : X) (hx : ‖x‖ ≤ C) : ‖L x‖ ≤ ‖L‖ * C :=
    (L.le_opNorm x).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg L))
  refine ⟨‖L‖ * C,(L ∘ U),mul_nonneg (norm_nonneg L) hC,
    L.continuous.comp_aestronglyMeasurable hU,
    fun n => L.continuous.comp_aestronglyMeasurable (hfm n),hUb.mono (fun q => hOp _),
    fun n => (hfb n).mono (fun q => hOp _),?_⟩
  filter_upwards [hLim] with q hq
  exact (L.continuous.tendsto (U q)).comp hq

private def cast_block {p t : ℕ} (r : ℕ) (e : p = t) :
    CFCBlock r p →L[ℝ] CFCBlock r t := by
  subst t
  exact ContinuousLinearMap.id ℝ _

private theorem degree_one_rank_shift (k : ℕ) : Rank 1 k = Rank 0 (k+1) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (· + 1) ih

set_option maxHeartbeats 2100000 in
private theorem shift_native_end_jet_readout :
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
  ∀ (a : T 0) (ha : CovariantSobolev.SmoothTensor F a) (k : ℕ) (q : P),
    let da := EndHigherCovariantJets.endFirstTensor E H g S.nativeEnd.val a ha;
    R da k q = cast_block ASDWeightedGauge.endCoefficientDimension (degree_one_rank_shift k).symm
      (R a (k+1) q) := by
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
  intro E J g A D μ H
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro F V Tan _ _ T b R a ha k q da
  let Jt {p : ℕ} (a : T p) (ha : CovariantSobolev.SmoothTensor F a) (k : ℕ) :=
    EndHigherCovariantJets.smoothEndJetTensor E H g A S.nativeEnd a ha k
  let First {p : ℕ} (z : T p) (hz : CovariantSobolev.SmoothTensor F z) :=
    EndHigherCovariantJets.endFirstTensor E H g S.nativeEnd.val z hz
  have hda : CovariantSobolev.SmoothTensor F da :=
    EndHigherCovariantJets.endFirstTensor_smooth E H g S.nativeEnd.val a ha
      (EndHigherCovariantJets.nativeEndConnection_contMDiffOn E H A S.nativeEnd)
  have hCast {p t : ℕ} (e : p = t) (z : T p) (hz : CovariantSobolev.SmoothTensor F z)
      (hzw : CovariantSobolev.SmoothTensor F (cast (congrArg T e) z)) :
      cast (congrArg T (congrArg (· + 1) e)) (First z hz) =
        First (cast (congrArg T e) z) hzw := by
    subst t
    rfl
  have hCongr {p : ℕ} (x y : T p) (e : x = y)
      (hx : CovariantSobolev.SmoothTensor F x) (hy : CovariantSobolev.SmoothTensor F y) :
      First x hx = First y hy := by
    subst y
    rfl
  have hJ (l : ℕ) : cast (congrArg T (degree_one_rank_shift l)) (Jt da hda l) =
      Jt a ha (l+1) := by
    induction l with
    | zero => rfl
    | succ l ih =>
      have hL := EndHigherCovariantJets.smoothEndJetTensor_succ E H g A S.nativeEnd da hda l
      have hR := EndHigherCovariantJets.smoothEndJetTensor_succ E H g A S.nativeEnd a ha (l+1)
      have hSm := EndHigherCovariantJets.smoothEndJetTensor_smooth E H g A S.nativeEnd da hda l
      have hSn := EndHigherCovariantJets.smoothEndJetTensor_smooth E H g A S.nativeEnd a ha (l+1)
      change cast (congrArg T (congrArg (· + 1) (degree_one_rank_shift l))) (Jt da hda (l+1)) =
        Jt a ha ((l+1)+1)
      change Jt da hda (l+1) = First (Jt da hda l) hSm at hL
      change Jt a ha ((l+1)+1) = First (Jt a ha (l+1)) hSn at hR
      have hs : CovariantSobolev.SmoothTensor F
          (cast (congrArg T (degree_one_rank_shift l)) (Jt da hda l)) := ih ▸ hSn
      rw [hL,hR,hCast (degree_one_rank_shift l) _ hSm hs]
      exact hCongr (cast (congrArg T (degree_one_rank_shift l)) (Jt da hda l))
        (Jt a ha (l+1)) ih hs hSn
  let read {p : ℕ} (z : T p) := CFCMetricReadout.originalTensorReadout F g q b (z q)
  have hRead {p : ℕ} (a : T p) (ha : CovariantSobolev.SmoothTensor F a) (k : ℕ) :
      read (Jt a ha k) = R a k q := by
    apply PiLp.ext
    intro i
    have h := congrFun (EndHigherCovariantJets.smoothEndJetTensor_full_value E H g A
      S.nativeEnd a ha k q) (fun j => CovariantSobolev.metricFrame g q (i.1 j))
    change CovariantSobolev.metricFiberCoefficient F b q
        ((Jt a ha k) q (fun j => CovariantSobolev.metricFrame g q (i.1 j))) i.2 =
      1 * CovariantSobolev.metricFiberCoefficient F b q
        (CovariantSobolev.jetAt F g S.nativeEnd.val a k q
          (fun j => CovariantSobolev.metricFrame g q (i.1 j))) i.2
    rw [h,one_mul]
  have hRev {p t : ℕ} (e : p = t) (z : T p) (w : T t)
      (he : cast (congrArg T e) z = w) :
      read z = cast_block ASDWeightedGauge.endCoefficientDimension e.symm (read w) := by
    subst t
    subst w
    rfl
  rw [← hRead da hda k,← hRead a ha (k+1)]
  exact hRev (degree_one_rank_shift k) _ _ (hJ k)



private theorem coefficient_block_dist_sq
    {I W V : Type*} [Fintype I] [Fintype W] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : V →ₗᵢ[ℝ] EuclideanSpace ℝ I) (x y : W → V) :
    ‖(WithLp.toLp 2 (fun a : W × I => F (x a.1) a.2) : EuclideanSpace ℝ (W × I)) -
      WithLp.toLp 2 (fun a : W × I => F (y a.1) a.2)‖ ^ 2 =
      ∑ a : W, ‖x a - y a‖ ^ 2 := by
  classical
  rw [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [← F.norm_map (x a - y a),EuclideanSpace.real_norm_sq_eq,F.map_sub]
  rfl

private theorem coefficient_block_norm_sq
    {I W V : Type*} [Fintype I] [Fintype W] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : V →ₗᵢ[ℝ] EuclideanSpace ℝ I) (x : W → V) :
    ‖(WithLp.toLp 2 (fun a : W × I => F (x a.1) a.2) : EuclideanSpace ℝ (W × I))‖ ^ 2 =
      ∑ a : W, ‖x a‖ ^ 2 := by
  classical
  rw [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [← F.norm_map (x a),EuclideanSpace.real_norm_sq_eq]

theorem same_adjoint_end_measured_slots :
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
  let Ad := ASDAdjoint.AdjointModel;
  let AV := ASDAdjoint.Fiber E;
  let AMap := Ad →L[ℝ] Ad;
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  (∀ a : P, @Measurable P EndMap (borel P) (borel EndMap)
    (fun q => ((trivializationAt F V q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt F V a).symmL ℝ q))) →
  (∀ a : P, @Measurable P AMap (borel P) (borel AMap)
    (fun q => ((trivializationAt Ad AV q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt Ad AV a).symmL ℝ q))) →
  let T := CovariantSobolev.Tensor (n := 4) (V := V);
  let I (q : P) := (ASDAdjoint.adjointSubmodule (E.Fiber q)).subtypeL;
  let incl {p : ℕ} (a : ASDAdjoint.CovariantTensor E p) : T p :=
    fun q => (I q).compContinuousMultilinearMap (a q);
  let ERead {p : ℕ} (a : T p) := CovariantSobolev.weightedJet F g S.nativeEnd.val
    ASDWeightedGauge.endCoefficientBasis (fun _ => 1) a;
  let ARead {p : ℕ} (a : ASDAdjoint.CovariantTensor E p) :=
    CovariantSobolev.weightedJet Ad g Dref.val ASDDomains.coefficientBasis (fun _ => 1) a;
  ∀ (p : ℕ) (a : ℕ → ASDAdjoint.CovariantTensor E p),
    (∀ n, CovariantSobolev.SmoothTensor Ad (a n)) →
    ∀ k : ℕ, measured_limit μ 2 (fun n => ERead (incl (a n)) k) ↔
      measured_limit μ 2 (fun n => ARead (a n) k) := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) := FramedSU2Bundle.normedFiber S.bundle
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) := FramedSU2Bundle.hermitianFiber S.bundle
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) := FramedSU2Bundle.realNormedFiber S.bundle
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) := FramedSU2Bundle.scalarTower S.bundle
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) := ASDAdjoint.fiberFiniteDimensional S.bundle
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) := ASDAdjoint.fiberCompleteSpace S.bundle
  letI : MeasurableSpace P := borel P
  intro E J g A D μ H
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro F V Tan _ _ Ad AV AMap hTan hEnd hAdj T I incl ERead ARead p a ha k
  let rE := ASDWeightedGauge.endCoefficientDimension
  let rA := ASDDomains.coefficientDimension
  let bE := ASDWeightedGauge.endCoefficientBasis
  let bA := ASDDomains.coefficientBasis
  let B (q : P) := CFCMetricReadout.originalFiberIsometry F (V := V) q bE
  let C (q : P) := CFCMetricReadout.originalFiberIsometry Ad (V := AV) q bA
  let α (n : ℕ) (q : P) (x : Fin (Rank p k) → Fin 4) := CovariantSobolev.jetAt
    Ad g D.val (a n) k q (fun j => CovariantSobolev.metricFrame g q (x j))
  have hIncl (n : ℕ) := OriginalASDPhysicalSmallGaugeAndCoulombSlice.originalAdjointEnd_inclusion_commutesWithNativeJets S p (a n) (ha n)
  have hE (n : ℕ) (q : P) : ERead (incl (a n)) k q =
      WithLp.toLp 2 (fun z : (Fin (Rank p k) → Fin 4) × Fin rE => B q (I q (α n q z.1)) z.2) := by
    apply PiLp.ext
    intro z
    change 1 * CovariantSobolev.metricFiberCoefficient F bE q (CovariantSobolev.jetAt
      F g S.nativeEnd.val (incl (a n)) k q (fun j => CovariantSobolev.metricFrame g q (z.1 j))) z.2 = _
    rw [one_mul,(hIncl n).2]
    rfl
  have hA (n : ℕ) (q : P) : ARead (a n) k q =
      WithLp.toLp 2 (fun z : (Fin (Rank p k) → Fin 4) × Fin rA => C q (α n q z.1) z.2) := by
    apply PiLp.ext
    intro z
    change 1 * CovariantSobolev.metricFiberCoefficient Ad bA q (α n q z.1) z.2 = _
    rw [one_mul]
    rfl
  have hNorm (n : ℕ) (q : P) : ‖ERead (incl (a n)) k q‖ = ‖ARead (a n) k q‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [hE,hA]
    rw [coefficient_block_norm_sq (B q) (fun z => I q (α n q z)),
      coefficient_block_norm_sq (C q) (α n q)]
    rfl
  have hDist (n t : ℕ) (q : P) :
      ‖ERead (incl (a n)) k q - ERead (incl (a t)) k q‖ =
        ‖ARead (a n) k q - ARead (a t) k q‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [hE,hE,hA,hA,coefficient_block_dist_sq (B q) (fun z => I q (α n q z))
      (fun z => I q (α t q z)),coefficient_block_dist_sq (C q) (α n q) (α t q)]
    apply Finset.sum_congr rfl
    intro i _
    rw [← (I q).map_sub]
    rfl
  have hEM (n : ℕ) : AEStronglyMeasurable (ERead (incl (a n)) k) μ :=
    (OriginalASDNativeEndProductAndBorelJets.originalEnd_smoothJet_is_measurable_inItsPreferredSlots
      S hTan hEnd (incl (a n)) (hIncl n).1 k).aestronglyMeasurable
  have hAM (n : ℕ) : AEStronglyMeasurable (ARead (a n) k) μ := by
    let Value := CovariantSobolev.JetValue (n := 4) (r := rA) p k
    letI : MeasurableSpace Value := borel Value
    letI : BorelSpace Value := ⟨rfl⟩
    have hMeas : @Measurable P Value (borel P) (borel Value) (ARead (a n) k) :=
      OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel.the_same_smooth_native_tensor_has_borel_original_weighted_CFC_jets
        S hAdj hTan p (a n) (ha n) (fun _ => 1) measurable_const k
    exact hMeas.aestronglyMeasurable
  exact ⟨fun h => readout_transfer μ _ _ h hAM hNorm hDist,
    fun h => readout_transfer μ _ _ h hEM (fun n q => (hNorm n q).symm)
      (fun n t q => (hDist n t q).symm)⟩



private theorem native_end_subtract_reads :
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
  let R {p : ℕ} (a : T p) := CovariantSobolev.weightedJet F g S.nativeEnd.val
    ASDWeightedGauge.endCoefficientBasis (fun _ => 1) a;
  ∀ (p : ℕ) (a c : T p) (ha : CovariantSobolev.SmoothTensor F a)
    (hc : CovariantSobolev.SmoothTensor F c),
    CovariantSobolev.SmoothTensor F (a - c) ∧
      ∀ (j : ℕ) (q : P), R (a - c) j q = R a j q - R c j q := by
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
  intro E J g A D μ H
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro F V Tan _ _ T R p a c ha hc
  let First {p : ℕ} (a : T p) (ha : CovariantSobolev.SmoothTensor F a) :=
    EndHigherCovariantJets.endFirstTensor E H g S.nativeEnd.val a ha
  let Jet {p : ℕ} (a : T p) (ha : CovariantSobolev.SmoothTensor F a) (j : ℕ) :=
    EndHigherCovariantJets.smoothEndJetTensor E H g A S.nativeEnd a ha j
  have hSmooth {p : ℕ} (a : T p) (ha : CovariantSobolev.SmoothTensor F a) (j : ℕ) :
      CovariantSobolev.SmoothTensor F (Jet a ha j) :=
    EndHigherCovariantJets.smoothEndJetTensor_smooth E H g A S.nativeEnd a ha j
  have hStep {p : ℕ} (a : T p) (ha : CovariantSobolev.SmoothTensor F a) (j : ℕ) :
      Jet a ha (j+1) = First (Jet a ha j) (hSmooth a ha j) :=
    EndHigherCovariantJets.smoothEndJetTensor_succ E H g A S.nativeEnd a ha j
  obtain ⟨hs,_⟩ := actual_end_tensor_subtracts_smoothly S p a c ha hc
  have hJet (j : ℕ) : Jet (a - c) hs j = Jet a ha j - Jet c hc j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      let aJ := Jet a ha j
      let cJ := Jet c hc j
      let sJ := Jet (a - c) hs j
      obtain ⟨hDiff,hFirst⟩ := actual_end_tensor_subtracts_smoothly S (Rank p j)
        aJ cJ (hSmooth a ha j) (hSmooth c hc j)
      rw [hStep _ hs j,hStep _ ha j,hStep _ hc j]
      exact (congrArg (fun x : {t : T (Rank p j) // CovariantSobolev.SmoothTensor F t} =>
        First x.val x.property) (Subtype.ext ih :
          (⟨sJ,hSmooth _ hs j⟩ : {t : T (Rank p j) // CovariantSobolev.SmoothTensor F t}) =
            ⟨aJ - cJ,hDiff⟩)).trans hFirst
  have hR (a : T p) (ha : CovariantSobolev.SmoothTensor F a) (j : ℕ) (q : P) :
      R a j q = CFCMetricReadout.originalTensorReadout F g q
        ASDWeightedGauge.endCoefficientBasis (Jet a ha j q) := by
    simpa only [one_smul] using LiteralJetReadout.weightedJet_eq_smul_originalTensorReadout
      F g S.nativeEnd.val ASDWeightedGauge.endCoefficientBasis (fun _ => 1) a j q (Jet a ha j q)
      (EndHigherCovariantJets.smoothEndJetTensor_full_value E H g A S.nativeEnd a ha j q).symm
  refine ⟨hs,fun j q => ?_⟩
  rw [hR _ hs j q,hR _ ha j q,hR _ hc j q,hJet j]
  exact map_sub _ _ _

open private end_star_slots endRank frobenius_star original_smooth_end_tensor_star
  from KnotHolonomy.ProofExecution20261113.OriginalASDActualGaugeGroupFromItsPositiveEndJets



set_option maxHeartbeats 3200000 in
theorem same_core_end_action_converges :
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
  let Ad := ASDAdjoint.AdjointModel;
  let AV := ASDAdjoint.Fiber E;
  let AdjMap := Ad →L[ℝ] Ad;
  S.GeometryConditions →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  (∀ a : P, @Measurable P EndMap (borel P) (borel EndMap)
    (fun q => ((trivializationAt F V q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt F V a).symmL ℝ q))) →
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt Ad AV q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt Ad AV a).symmL ℝ q))) →
  let m := S.order;
  let T := CovariantSobolev.Tensor (n := 4) (V := V);
  let D := S.nativeEnd;
  let GCore := ASDWeightedGauge.SmoothCore E H S.atlas g μ Aref D m;
  let CCore := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 1 (m-1);
  let read {p : ℕ} (a : T p) := CovariantSobolev.weightedJet F g D.val
    ASDWeightedGauge.endCoefficientBasis (fun _ => 1) a;
  ∀ (u : S.Gauge) (un : ℕ → GCore),
    Tendsto (fun n => ASDWeightedGauge.coreGraphMap E H S.atlas g μ Aref D m (un n))
      atTop (𝓝 u.val) →
    ∀ (a : S.Configuration) (an : ℕ → CCore),
    Tendsto (fun n => ASDDomains.jetMap E J S.atlas g μ Aref Dref 1 (m-1) (an n))
      atTop (𝓝 a.val) →
    ∃ bn : ℕ → T 1,
      (∀ n, CovariantSobolev.SmoothTensor F (bn n)) ∧
      (∀ j, j < m → measured_limit μ 2 (fun n => read (bn n) j)) ∧
      ∀ (n : ℕ) (q : P) (v : Tan q) (s : E.Fiber q),
        let w := (un n).val;
        let U : ASDWeightedGauge.EndSection E := fun p => (w.map p).toContinuousLinearMap;
        ASDAdjoint.FrobeniusEnd.toEnd _ (bn n q (fun _ => v)) s =
          w.map q (ASDAdjoint.AdjointFiber.toEnd _ ((an n).val.val q (fun _ => v)) ((w.map q).symm s)) -
          ASDAdjoint.FrobeniusEnd.toEnd _ (D.val U q v) ((w.map q).symm s) := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) := FramedSU2Bundle.normedFiber S.bundle
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) := FramedSU2Bundle.hermitianFiber S.bundle
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) := FramedSU2Bundle.realNormedFiber S.bundle
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) := FramedSU2Bundle.scalarTower S.bundle
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) := ASDAdjoint.fiberFiniteDimensional S.bundle
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) := ASDAdjoint.fiberCompleteSpace S.bundle
  letI : MeasurableSpace P := borel P
  intro E J g A Dref μ H
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro F V Tan _ _ Ad AV _ hGeom hTan hEnd hAdj m T D GCore CCore read u un hu a an ha
  let r := ASDWeightedGauge.endCoefficientDimension
  let b := ASDWeightedGauge.endCoefficientBasis
  let U (n : ℕ) : T 0 := ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E (un n).val)
  have hU (n : ℕ) : CovariantSobolev.SmoothTensor F (U n) := (un n).property.2.1
  let inv (n : ℕ) : T 0 := fun q =>
    (frobenius_star (X := E.Fiber q)).compContinuousMultilinearMap (U n q)
  have hInv (n : ℕ) := original_smooth_end_tensor_star S 0 (U n) (hU n)
  let δ (n : ℕ) : T 1 := EndHigherCovariantJets.endFirstTensor E H g D.val (U n) (hU n)
  have hδ (n : ℕ) : CovariantSobolev.SmoothTensor F (δ n) :=
    EndHigherCovariantJets.endFirstTensor_smooth E H g D.val (U n) (hU n)
      (EndHigherCovariantJets.nativeEndConnection_contMDiffOn E H A D)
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
  obtain ⟨lift4,_,_,_,hLift4,_,_,_,_⟩ :=
    OriginalASDActualGaugeGroupFromItsPositiveEndJets.the_original_gauge_has_its_positive_jet_products_and_literal_group_operations S hGeom hTan hEnd
  obtain ⟨hU0,hU2,hU4⟩ :=
    actual_same_core_has_native_slot_limits S hTan hEnd lift4 hLift4 u un hu
  have hInv0 : bounded_limit μ (fun n => read (inv n) 0) := by
    have hf := bounded_linear_map μ (end_star_slots r (endRank 0) b)
      (fun n => read (U n) 0) (show bounded_limit μ (fun n => read (U n) 0) from hU0)
    have he : (fun n => read (inv n) 0) =
        (fun n q => end_star_slots r (endRank 0) b (read (U n) 0 q)) :=
      funext fun n => funext fun q => (hInv n).2 0 q
    rwa [he]
  have hInv2 (k : ℕ) (hk : 0 < k) (hkm : k ≤ m) :
      measured_limit μ 2 (fun n => read (inv n) k) := by
    have hf := measured_linear_map μ 2 (end_star_slots r (endRank k) b)
      (fun n => read (U n) k) (show measured_limit μ 2 (fun n => read (U n) k) from hU2 k hk hkm)
    have he : (fun n => read (inv n) k) =
        (fun n q => end_star_slots r (endRank k) b (read (U n) k q)) :=
      funext fun n => funext fun q => (hInv n).2 k q
    rwa [he]
  have hInv4 (k : ℕ) (hk : 0 < k) (hkm : k < m) :
      measured_limit μ 4 (fun n => read (inv n) k) := by
    have hf := measured_linear_map μ 4 (end_star_slots r (endRank k) b)
      (fun n => read (U n) k) (show measured_limit μ 4 (fun n => read (U n) k) from hU4 k hk hkm)
    have he : (fun n => read (inv n) k) =
        (fun n q => end_star_slots r (endRank k) b (read (U n) k q)) :=
      funext fun n => funext fun q => (hInv n).2 k q
    rwa [he]
  have hδ2 (k : ℕ) (hk : k < m) : measured_limit μ 2 (fun n => read (δ n) k) := by
    have hf := measured_linear_map μ 2 (cast_block r (degree_one_rank_shift k).symm)
      (fun n => read (U n) (k+1))
      (show measured_limit μ 2 (fun n => read (U n) (k+1)) from hU2 (k+1) (by omega) (by omega))
    have he : (fun n => read (δ n) k) =
        (fun n q => cast_block r (degree_one_rank_shift k).symm (read (U n) (k+1) q)) :=
      funext fun n => funext fun q => shift_native_end_jet_readout S (U n) (hU n) k q
    rwa [he]
  let Mul (q : P) := originalEndMultiplication (E.Fiber q)
  let p₁ (n : ℕ) : T 1 := fun q => blockProduct (Mul q) (U n q) (Gc n q)
  have hp₁ (n : ℕ) := ordered_product_reads S 0 1 (U n) (Gc n) (hU n) (hGc n)
  have hp₂ (j : ℕ) (hj : j < m) : measured_limit μ 2 (fun n => read (p₁ n) j) := by
    have he : (fun n => read (p₁ n) j) =
      (fun n q => ((splits j).map fun o => split_product r 0 1 o (endModelProduct r b)
        (read (U n) (OrderedSplit.left o) q) (read (Gc n) (OrderedSplit.right o) q)).sum) :=
      funext fun n => funext fun q => (hp₁ n).2 j q
    rw [he]
    apply measured_list_sum μ _ _
    intro o
    apply mixed_rank_product_measured μ r 0 1 m j o (by omega) (by omega) (endModelProduct r b)
      (fun n k => read (U n) k) (fun n k => read (Gc n) k)
    · intro k hk
      have e : k = 0 := by omega
      subst k
      exact hU0
    · intro k hk
      omega
    · intro k hk hkm
      exact hU2 k (by omega) (by omega)
    · intro k _ hkm
      exact hG2 k (by omega)
    · intro k hk hkm
      exact hU4 k (by omega) (by omega)
    · intro k _ hkm
      exact hG4 k (by omega)
  let p (n : ℕ) : T 1 := p₁ n - δ n
  have hp (n : ℕ) := native_end_subtract_reads S 1 (p₁ n) (δ n) (hp₁ n).1 (hδ n)
  have hpL (j : ℕ) (hj : j < m) : measured_limit μ 2 (fun n => read (p n) j) := by
    have he : (fun n => read (p n) j) = (fun n q => read (p₁ n) j q - read (δ n) j q) :=
      funext fun n => funext fun q => (hp n).2 j q
    rw [he]
    exact measured_difference μ _ _ (hp₂ j hj) (hδ2 j hj)
  have hp4 (j : ℕ) (hj : j+1 < m) : measured_limit μ 4 (fun n => read (p n) j) :=
    actual_end_measured_l4 S hGeom 1 p (fun n => (hp n).1) j (hpL j (by omega)) (hpL (j+1) hj)
  let w (n : ℕ) : T 1 := fun q => blockProduct (Mul q) (p n q) (inv n q)
  have hw (n : ℕ) := ordered_product_reads S 1 0 (p n) (inv n) (hp n).1 (hInv n).1
  refine ⟨w,fun n => (hw n).1,?_,?_⟩
  · intro j hj
    have he : (fun n => read (w n) j) =
      (fun n q => ((splits j).map fun o => split_product r 1 0 o (endModelProduct r b)
        (read (p n) (OrderedSplit.left o) q) (read (inv n) (OrderedSplit.right o) q)).sum) :=
      funext fun n => funext fun q => (hw n).2 j q
    rw [he]
    apply measured_list_sum μ _ _
    intro o
    apply mixed_rank_product_measured μ r 1 0 m j o (by omega) (by omega) (endModelProduct r b)
      (fun n k => read (p n) k) (fun n k => read (inv n) k)
    · intro k hk
      omega
    · intro k hk
      have e : k = 0 := by omega
      subst k
      exact hInv0
    · intro k _ hkm
      exact hpL k (by omega)
    · intro k hk hkm
      exact hInv2 k (by omega) (by omega)
    · intro k _ hkm
      exact hp4 k (by omega)
    · intro k hk hkm
      exact hInv4 k (by omega) (by omega)
  · intro n q v s w₀ U₀
    let z : Fin 1 → Tan q := fun _ => v
    let z₀ : Fin 0 → Tan q := Fin.elim0
    have ha₁ : Fin.append z z₀ = z := by
      funext i
      have hi : i = 0 := Fin.ext (by have h := i.isLt; omega)
      subst i
      rfl
    have ha₂ : Fin.append z₀ z = z := by
      funext i
      have hi : i = 0 := Fin.ext (by have h := i.isLt; omega)
      subst i
      rfl
    have he₀ : w n q z = Mul q (p n q z) (inv n q z₀) := by
      have he := blockProduct_append (Mul q) (p n q) (inv n q) z z₀
      rw [ha₁] at he
      exact he
    have he₁ : p₁ n q z = Mul q (U n q z₀) (Gc n q z) := by
      have he := blockProduct_append (Mul q) (U n q) (Gc n q) z₀ z
      rw [ha₂] at he
      exact he
    have hDelta : δ n q z = D.val U₀ q v := by
      have e := congrFun (EndHigherCovariantJets.endFirstTensor_full_value E H g D.val
        (U n) (hU n) q) z
      rw [show δ n q z = _ from e]
      change D.val U₀ q (FiberBundle.extend (Model 4) v q) - (∑ _ : Fin 0, _) = _
      simp only [FiberBundle.extend_apply_self,Finset.univ_eq_empty,Finset.sum_empty,sub_zero]
    have hSInv :
        ((w₀.map q).toContinuousLinearMap).adjoint = (w₀.map q).symm.toContinuousLinearMap := by
      symm
      apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
      intro t s
      have h := w₀.hermitian q ((w₀.map q).symm t) s
      change inner ℂ ((w₀.map q) ((w₀.map q).symm t)) (w₀.map q s) =
        inner ℂ ((w₀.map q).symm t) s at h
      rw [ContinuousLinearEquiv.apply_symm_apply] at h
      exact h.symm
    rw [he₀]
    change (ASDAdjoint.FrobeniusEnd.toEnd _ (p₁ n q z) -
      ASDAdjoint.FrobeniusEnd.toEnd _ (δ n q z)) (((w₀.map q).toContinuousLinearMap).adjoint s) = _
    rw [he₁,hSInv,hDelta]
    rfl



private theorem common_three_l2_pointwise_subsequence
    {P X Y Z : Type*} [MeasurableSpace P] [NormedAddCommGroup X]
    [NormedAddCommGroup Y] [NormedAddCommGroup Z] (μ : Measure P)
    (a : ℕ → Lp X 2 μ) (A : Lp X 2 μ)
    (b : ℕ → Lp Y 2 μ) (B : Lp Y 2 μ)
    (j : ℕ → Lp Z 2 μ) (J : Lp Z 2 μ)
    (ha : Tendsto a atTop (𝓝 A)) (hb : Tendsto b atTop (𝓝 B)) (hj : Tendsto j atTop (𝓝 J)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ q ∂μ,
      Tendsto (fun n => a (k n) q) atTop (𝓝 (A q)) ∧
      Tendsto (fun n => b (k n) q) atTop (𝓝 (B q)) ∧
      Tendsto (fun n => j (k n) q) atTop (𝓝 (J q)) := by
  obtain ⟨s,hs,hS⟩ := (tendstoInMeasure_of_tendsto_Lp ha).exists_seq_tendsto_ae
  have hb' : Tendsto (fun n => b (s n)) atTop (𝓝 B) := hb.comp hs.tendsto_atTop
  obtain ⟨t,ht,hT⟩ := (tendstoInMeasure_of_tendsto_Lp hb').exists_seq_tendsto_ae
  have hj' : Tendsto (fun n => j (s (t n))) atTop (𝓝 J) :=
    hj.comp (hs.tendsto_atTop.comp ht.tendsto_atTop)
  obtain ⟨r,hr,hR⟩ := (tendstoInMeasure_of_tendsto_Lp hj').exists_seq_tendsto_ae
  refine ⟨s ∘ t ∘ r,hs.comp (ht.comp hr),?_⟩
  filter_upwards [hS,hT,hR] with q hA hB hJ
  exact ⟨hA.comp (ht.tendsto_atTop.comp hr.tendsto_atTop),hB.comp hr.tendsto_atTop,hJ⟩

set_option maxHeartbeats 3200000 in
theorem paired_config_closure_from_measured_native_action :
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
  let Ad := ASDAdjoint.AdjointModel;
  let EB := ASDWeightedGauge.endCoefficientBasis;
  let AB := ASDDomains.coefficientBasis;
  let m := S.order;
  let D := S.nativeEnd;
  let AT := ASDAdjoint.CovariantTensor E 1;
  let ET := CovariantSobolev.Tensor (n := 4) (V := V) 1;
  let GCore := ASDWeightedGauge.SmoothCore E H S.atlas g μ Aref D m;
  let CCore := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 1 (m-1);
  let GGraph := ASDWeightedGauge.coreGraphMap E H S.atlas g μ Aref D m;
  let CGraph := ASDDomains.jetMap E J S.atlas g μ Aref Dref 1 (m-1);
  S.GeometryConditions →
  ∀ (u : S.Gauge) (un : ℕ → GCore), Tendsto (GGraph ∘ un) atTop (𝓝 u.val) →
    ∀ (a : S.Configuration) (an : ℕ → CCore), Tendsto (CGraph ∘ an) atTop (𝓝 a.val) →
    ∀ (b : ℕ → AT),
      (∀ n, CovariantSobolev.SmoothTensor Ad (b n)) →
      (∀ n, ASDAdjoint.OrbifoldSmoothTensor E S.atlas 1 (b n)) →
      (∀ j, j < m → measured_limit μ 2 (fun n =>
        CovariantSobolev.weightedJet Ad g Dref.val AB (fun _ => 1) (b n) j)) →
      (∀ (n : ℕ) (q : P) (v : Tan q) (s : E.Fiber q),
        let w := (un n).val;
        let X := ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E w);
        let DX : ET := EndHigherCovariantJets.endFirstTensor E H g D.val X (un n).property.2.1;
        ASDAdjoint.FrobeniusEnd.toEnd _ (DX q (fun _ => v)) s +
          ASDAdjoint.AdjointFiber.toEnd _ (b n q (fun _ => v)) (w.map q s) =
            w.map q (ASDAdjoint.AdjointFiber.toEnd _ ((an n).val.val q (fun _ => v)) s)) →
      ∃ b : S.Configuration,
        ASDWeightedGauge.Intertwines E H S.atlas g μ m J S.reference Dref D (fun _ => 1) u a b := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) := FramedSU2Bundle.normedFiber S.bundle
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) := FramedSU2Bundle.hermitianFiber S.bundle
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) := FramedSU2Bundle.realNormedFiber S.bundle
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) := FramedSU2Bundle.scalarTower S.bundle
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) := ASDAdjoint.fiberFiniteDimensional S.bundle
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) := ASDAdjoint.fiberCompleteSpace S.bundle
  letI : MeasurableSpace P := borel P
  intro E J g A Dref μ H
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro F V Tan _ _ Ad EB AB m D AT ET GCore CCore GGraph CGraph hGeom u un hu a an ha b hb hOrb hL hEq
  have hm : 0 < m := lt_of_lt_of_le (by decide : 0 < 4) hGeom.order_admissible
  let k := m - 1
  let ARead (T : AT) (i : ℕ) := CovariantSobolev.weightedJet Ad g Dref.val AB (fun _ => 1) T i
  let Z (i : ℕ) := CFCBlock ASDDomains.coefficientDimension (Rank 1 i)
  have hBound (i : Fin (k+1)) : i.val < m := by
    have hi := i.isLt
    dsimp only [k] at hi
    omega
  choose L Llim hLim hRead using fun i : Fin (k+1) => hL i.val (hBound i)
  have hBMem (n : ℕ) (i : Fin (k+1)) : MemLp (ARead (b n) i.val) 2 μ :=
    MemLp.ae_eq (hRead i n) (Lp.memLp (L i n))
  let bc (n : ℕ) : CCore := ⟨⟨b n,hb n,hBMem n⟩,hOrb n⟩
  let bL : ASDDomains.JetSpace μ 1 k := WithLp.toLp 2 Llim
  have hCGraph (i : Fin (k+1)) (n : ℕ) : (CGraph (bc n)).ofLp i = L i n := by
    apply Lp.ext
    exact ((hBMem n i).coeFn_toLp).trans (hRead i n).symm
  have hB : Tendsto (fun n => CGraph (bc n)) atTop (𝓝 bL) := by
    apply (PiLp.continuous_toLp 2 _ |>.tendsto _).comp
    apply tendsto_pi_nhds.mpr
    intro i
    exact (hLim i).congr (fun n => (hCGraph i n).symm)
  let B : S.Configuration := ⟨bL, isClosed_closure.mem_of_tendsto hB
    (Eventually.of_forall fun n => subset_closure (mem_range_self (bc n)))⟩
  obtain ⟨T,hT⟩ := originalGauge_closureHasItsWeakJets S hGeom u
  let j0 : Fin m := ⟨0,hm⟩
  let j1 : Fin (m+1) := ⟨1,by omega⟩
  let aL (n : ℕ) := (CGraph (an n)).ofLp (0 : Fin (k+1))
  let bL₀ (n : ℕ) := (CGraph (bc n)).ofLp (0 : Fin (k+1))
  let dL (n : ℕ) := (GGraph (un n)).2.ofLp j0
  have ha0 : Tendsto aL atTop (𝓝 (a.val.ofLp 0)) :=
    ((PiLp.continuous_apply 2 _ (0 : Fin (k+1))).tendsto a.val).comp ha
  have hb0 : Tendsto bL₀ atTop (𝓝 (B.val.ofLp 0)) :=
    ((PiLp.continuous_apply 2 _ (0 : Fin (k+1))).tendsto B.val).comp hB
  have hd0 : Tendsto dL atTop (𝓝 (u.val.2.ofLp j0)) :=
    ((PiLp.continuous_apply 2 _ j0).tendsto u.val.2).comp ((continuous_snd.tendsto u.val).comp hu)
  let readA (q : P) := CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 1) Ad g q AB
  let readE (q : P) := CFCMetricReadout.originalTensorReadout (V := V) (p := 1) F g q EB
  have hReadA (a' : AT) (q : P) : ARead a' 0 q = readA q (a' q) := by
    apply PiLp.ext
    intro i
    change 1 * CovariantSobolev.metricFiberCoefficient Ad AB q
      (a' q (fun x => FiberBundle.extend (Model 4) (CovariantSobolev.metricFrame g q (i.1 x)) q)) i.2 = _
    simp only [one_mul,FiberBundle.extend_apply_self]
    rfl
  let X (n : ℕ) := ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E (un n).val)
  let dX (n : ℕ) : ET := EndHigherCovariantJets.endFirstTensor E H g D.val (X n) (un n).property.2.1
  have hdX (n : ℕ) (q : P) : CovariantSobolev.weightedJet F g D.val EB (fun _ => 1)
      (X n) 1 q = readE q (dX n q) := by
    apply PiLp.ext
    intro i
    let args := fun j => CovariantSobolev.metricFrame g q (i.1 j)
    have h := congrFun (EndHigherCovariantJets.endFirstTensor_full_value E H g D.val
      (X n) (un n).property.2.1 q) args
    change 1 * CovariantSobolev.metricFiberCoefficient F EB q
      (CovariantSobolev.jetAt F g D.val (X n) 1 q args) i.2 =
      CovariantSobolev.metricFiberCoefficient F EB q (dX n q args) i.2
    rw [one_mul,← h]
  have hAll (n : ℕ) : ∀ᵐ q ∂μ,
      aL n q = readA q ((an n).val.val q) ∧ bL₀ n q = readA q (b n q) ∧
      dL n q = readE q (dX n q) := by
    filter_upwards [((an n).val.property.2 0).coeFn_toLp,(hBMem n 0).coeFn_toLp,
      ((un n).property.2.2 j0).coeFn_toLp] with q ha hb hd
    exact ⟨ha.trans (hReadA _ q),hb.trans (hReadA _ q),hd.trans (hdX n q)⟩
  have hDread : ∀ᵐ q ∂μ, readE q (T j1 q) = u.val.2.ofLp j0 q := by
    filter_upwards [hT.2.2 j0] with q hq
    change CovariantWeakSobolev.weightedTensor F g EB (fun _ => 1) (T j1) q =
      u.val.2.ofLp j0 q at hq
    calc
      readE q (T j1 q) = CovariantWeakSobolev.weightedTensor F g EB (fun _ => 1) (T j1) q := by
        apply PiLp.ext
        intro i
        change CovariantSobolev.metricFiberCoefficient F EB q
          (T j1 q (fun j => CovariantSobolev.metricFrame g q (i.1 j))) i.2 =
          1 * CovariantSobolev.metricFiberCoefficient F EB q
            (T j1 q (fun j => CovariantSobolev.metricFrame g q (i.1 j))) i.2
        exact (one_mul _).symm
      _ = _ := hq
  have hInv (q : P) :
      ∃ RA : Z 0 →ₗ[ℝ] (Tan q [×1]→L[ℝ] ASDAdjoint.Fiber E q),
        RA.comp (readA q) = LinearMap.id :=
    (readA q).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr (measured_tensor_readout_injective Ad g AB q))
  choose RA hRA using hInv
  have hRAq (q : P) (z : _) : RA q (readA q z) = z :=
    congrArg (fun L => L z) (hRA q)
  let physical (c : S.Configuration) : AT := fun q => RA q (c.val.ofLp 0 q)
  obtain ⟨i,hi,hseq⟩ := common_three_l2_pointwise_subsequence μ _ _ _ _ _ _ ha0 hb0 hd0
  have hPhys
      (c : S.Configuration) (l : ℕ → Lp (Z 0) 2 μ) (u : ℕ → AT)
      (hRead : ∀ n, ∀ᵐ q ∂μ, l n q = readA q (u n q))
      (hSeq : ∀ᵐ q ∂μ, Tendsto (fun n => l (i n) q) atTop (𝓝 (c.val.ofLp 0 q))) :
      ASDDomains.PhysicalRealization E J S.atlas g μ A Dref 1 k (fun _ => 1) c (physical c) := by
    filter_upwards [hSeq,ae_all_iff.mpr hRead] with q hs hread
    have hcont := ((readA q).comp (RA q)).continuous_of_finiteDimensional
    have hlim := (hcont.tendsto (c.val.ofLp 0 q)).comp hs
    have hop (n : ℕ) : readA q (RA q (l (i n) q)) = l (i n) q := by
      rw [hread,hRAq]
    have hh : readA q (physical c q) = c.val.ofLp 0 q :=
      tendsto_nhds_unique (hlim.congr hop) hs
    simpa only [ASDDomains.zeroJet,CovariantWeakSobolev.weightedTensor,
      CFCMetricReadout.originalTensorReadout_full_value,one_smul,one_mul,readA] using hh
  have haP := hPhys a aL (fun n => (an n).val.val) (fun n => (hAll n).mono (fun q hq => hq.1))
    (hseq.mono fun q hq => hq.1)
  have hbP := hPhys B bL₀ b (fun n => (hAll n).mono (fun q hq => hq.2.1))
    (hseq.mono fun q hq => hq.2.1)
  refine ⟨B,physical a,physical B,T,haP,hbP,hT,hm,?_⟩
  intro hm'
  filter_upwards [hseq,ae_all_iff.mpr hAll,hDread] with q hq hAeq hRead
  rcases hq with ⟨hqa,hqb,hqd⟩
  obtain ⟨RD,hRD⟩ := (readE q).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (measured_tensor_readout_injective F g EB q))
  have hA' (s : ℕ) : RA q (aL s q) = (an s).val.val q := by rw [(hAeq s).1,hRAq]
  have hB' (s : ℕ) : RA q (bL₀ s q) = b s q := by rw [(hAeq s).2.1,hRAq]
  have hD' (s : ℕ) : RD (dL s q) = dX s q := by
    rw [(hAeq s).2.2]
    exact congrArg (fun L => L (dX s q)) hRD
  have hDL : RD (u.val.2.ofLp j0 q) = T j1 q := by
    rw [← hRead]
    exact congrArg (fun L => L (T j1 q)) hRD
  have hA := ((RA q).continuous_of_finiteDimensional.tendsto _).comp hqa
  have hB := ((RA q).continuous_of_finiteDimensional.tendsto _).comp hqb
  have hD := (RD.continuous_of_finiteDimensional.tendsto _).comp hqd
  rw [hDL] at hD
  have hAn : Tendsto (fun n => (an (i n)).val.val q) atTop (𝓝 (physical a q)) :=
    hA.congr (fun n => hA' (i n))
  have hBn : Tendsto (fun n => b (i n) q) atTop (𝓝 (physical B q)) := hB.congr (fun n => hB' (i n))
  have hDn : Tendsto (fun n => dX (i n) q) atTop (𝓝 (T j1 q)) := hD.congr (fun n => hD' (i n))
  have hUn : Tendsto (fun n => (show V q from ((un (i n)).val.map q).toContinuousLinearMap))
      atTop (𝓝 (show V q from (u.val.1.map q).toContinuousLinearMap)) :=
    (GaugeZeroJetCompactLimit.core_frobenius_evaluation E H S.atlas g μ A D m u un hu q).comp
      hi.tendsto_atTop
  intro v s
  let x : Fin 1 → Tan q := fun _ => v
  let op := ASDAdjoint.FrobeniusEnd.operatorEquiv (E.Fiber q)
  let inc := (ASDAdjoint.adjointSubmodule (E.Fiber q)).subtypeL
  let evalA (w : Tan q [×1]→L[ℝ] ASDAdjoint.Fiber E q) := op (inc (w x))
  let evalD (w : Tan q [×1]→L[ℝ] V q) := op (w x)
  have hA0ev : Continuous (fun w : Tan q [×1]→L[ℝ] ASDAdjoint.Fiber E q => w x) :=
    continuous_id.eval_const x
  have hD0ev : Continuous (fun w : Tan q [×1]→L[ℝ] V q => w x) :=
    continuous_id.eval_const x
  have hAev : Continuous evalA := op.continuous.comp (inc.continuous.comp hA0ev)
  have hDev : Continuous evalD := op.continuous.comp hD0ev
  have hUi := (op.continuous.tendsto _).comp hUn
  have hAi := (hAev.tendsto _).comp hAn
  have hBi := (hAev.tendsto _).comp hBn
  have hDi := (hDev.tendsto _).comp hDn
  have hs : Tendsto (fun _ : ℕ => s) atTop (𝓝 s) := tendsto_const_nhds
  have hEval {f : ℕ → E.Fiber q →L[ℂ] E.Fiber q} {f₀ : E.Fiber q →L[ℂ] E.Fiber q}
      {z : ℕ → E.Fiber q} {z₀ : E.Fiber q}
      (hf : Tendsto f atTop (𝓝 f₀)) (hz : Tendsto z atTop (𝓝 z₀)) :
      Tendsto (fun n => f n (z n)) atTop (𝓝 (f₀ z₀)) :=
    (isBoundedBilinearMap_apply (𝕜 := ℂ) (E := E.Fiber q) (F := E.Fiber q)).continuous.tendsto
      (f₀,z₀) |>.comp (hf.prodMk_nhds hz)
  have hh₁ := hEval hDi hs
  have hh₂ := hEval hBi (hEval hUi hs)
  have hh₃ := hEval hUi (hEval hAi hs)
  have hRel := (hh₁.add hh₂).congr (fun n => hEq (i n) q v s)
  exact tendsto_nhds_unique hRel hh₃

end KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActionEndJetLimits
