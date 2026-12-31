import KnotHolonomy.ProofExecution20261113.OriginalASDActualGaugeGroupFromItsPositiveEndJets
import KnotHolonomy.ProofExecution20261113.OriginalASDSmoothPhysicalReadoutDeterminesAllItsActualJets
import KnotHolonomy.ProofExecution20261113.OriginalASDSelectedEndGeometryPreservesItsPhysicalNativeConnection

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 750000
set_option maxHeartbeats 17000000

open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.ProofExecution20261113 Module
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 22000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeFirstJetAndOrbit
universe u

private def NativeGaugeFirstJetAndOrbitContract : Prop :=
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
  let Gauge := S.Gauge;
  let gm := ASDWeightedGauge.gaugeMap E H S.atlas g μ Aref S.nativeEnd m;
  let W := ASDWeightedGauge.WeakJets E m;
  let R := fun (u : Gauge) (T : W) =>
    ASDWeightedGauge.WeakJetRealization E H g μ Aref S.nativeEnd m u.val.1 u.val.2 T;
  let first := fun (hm : 0 < m) (T : W) (q : P) (v : Tan q) =>
    ASDAdjoint.FrobeniusEnd.toEnd _ (T ⟨1,by omega⟩ q (fun _ => v));
  ∃ (one : Gauge) (inv : Gauge → Gauge) (mul : Gauge → Gauge → Gauge)
    (jet : Gauge → W),
    (∀ u, R u (jet u)) ∧
    gm one = ASDWeightedGauge.ContinuousGauge.identity E ∧
    (∀ u, gm (inv u) = ASDWeightedGauge.ContinuousGauge.inverse E (gm u)) ∧
    (∀ u v, gm (mul u v) = ASDWeightedGauge.ContinuousGauge.compose E (gm u) (gm v)) ∧
    (∀ (hm : 0 < m) (u : Gauge) (other : W), R u other →
      ∀ᵐ q ∂μ, ∀ (v : Tan q) (s : E.Fiber q),
        first hm other q v s = first hm (jet u) q v s) ∧
    (∀ hm : 0 < m, ∀ᵐ q ∂μ, ∀ (v : Tan q) (s : E.Fiber q), first hm (jet one) q v s = 0) ∧
    (∀ (hm : 0 < m) (u : Gauge), ∀ᵐ q ∂μ, ∀ (v : Tan q) (s : E.Fiber q),
      first hm (jet (inv u)) q v s = -((gm (inv u)).map q
        (first hm (jet u) q v ((gm (inv u)).map q s)))) ∧
    (∀ (hm : 0 < m) (u v : Gauge), ∀ᵐ q ∂μ, ∀ (t : Tan q) (s : E.Fiber q),
      first hm (jet (mul u v)) q t s =
        first hm (jet u) q t ((gm v).map q s) + (gm u).map q (first hm (jet v) q t s)) ∧
    (ASDDomains.RealizationGoal E J S.atlas g μ Aref S.nativeAdjoint 1 (m - 1) (fun _ => 1) →
      ASDWeightedGauge.OrbitEquivalenceGoal E H S.atlas g μ m J S.reference
        S.nativeAdjoint S.nativeEnd (fun _ => 1))

private theorem first_metric_read_injective
    {M F : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M]
    [IsManifold (𝓡 4) ∞ M] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : M → Type*} [∀ q, NormedAddCommGroup (V q)] [∀ q, InnerProductSpace ℝ (V q)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
    [ContMDiffVectorBundle ∞ F V (𝓡 4)] {r : ℕ}
    (g : SmoothMetric (n := 4) M) (b : Module.Basis (Fin r) ℝ F) (q : M) :
    Function.Injective
      (CFCMetricReadout.originalTensorReadout (V := V) (p := 1) F g q b) := by
  let e := PhysicalTangentMetric.PhysicalTangent.toNative g q
  let B := (CFCMetricReadout.originalMetricONB g q).toBasis.map e
  have hB (i : Fin 4) : B i = CovariantSobolev.metricFrame g q i := by
    change e ((CFCMetricReadout.originalMetricONB g q) i) = _
    rw [congrFun (CFCMetricReadout.originalMetricONB_full_value g q) i, e.apply_symm_apply]
  let f := CFCMetricReadout.originalFiberIsometry (V := V) F q b
  intro T U h
  apply ContinuousMultilinearMap.toMultilinearMap_injective
  apply Module.Basis.ext_multilinear (fun _ : Fin 1 => B)
  intro a
  apply f.injective
  apply PiLp.ext
  intro i
  change f (T (fun j => B (a j))) i = f (U (fun j => B (a j))) i
  have hi := congrArg (fun z : EuclideanSpace ℝ ((Fin 1 → Fin 4) × Fin r) => z (a,i)) h
  change CovariantSobolev.metricFiberCoefficient F b q (T (fun j => B (a j))) i =
    CovariantSobolev.metricFiberCoefficient F b q (U (fun j => B (a j))) i
  simpa only [CFCMetricReadout.originalTensorReadout_full_value, hB, PiLp.toLp_apply] using hi

private theorem original_weak_realization
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) (x : S.Gauge) :
    ∃ T : ASDWeightedGauge.WeakJets S.bundle S.order,
      ASDWeightedGauge.WeakJetRealization S.bundle S.endGeometry S.metricData.metric S.measure
        S.reference.val.val S.nativeEnd S.order x.val.1 x.val.2 T := by
  let G := S.completion
  let E := S.bundle
  let H := S.endGeometry
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  let g := S.metricData.metric
  let μ := S.measure
  let m := S.order
  obtain ⟨_, F, _, _, _, hF, hZero, hSucc, _⟩ :=
    GaugeZeroWeakStep.actualGauge_all_weakDerivatives E H S.atlas g μ
      S.reference.val.val S.nativeEnd m hGeom.volume x
  let read := EndPositiveJetLimitRecovery.recoveredPositiveTensor E H g μ
    EndPositiveJetLimitRecovery.standardEndBasis F
  let T : ASDWeightedGauge.WeakJets E m :=
    Fin.cases (ASDWeightedGauge.gaugeTensor E x.val.1) read
  refine ⟨T, rfl, ?_, fun j => (hF j).2.1⟩
  intro j
  obtain ⟨n, hn⟩ := j
  cases n with
  | zero => exact hZero hn
  | succ n => exact hSucc ⟨n, Nat.lt_of_succ_lt hn⟩ hn

open KnotHolonomy.Dots.Development.GaugeGeometry
open private smooth_gauge_product smooth_gauge_product_orbifold gauge_point_product_continuous
  actual_same_core_has_native_slot_limits endModelProduct exact_order_product_convergence CFCBlock endRank
  smooth_gauge_product_has_actual_ordered_slots from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualGaugeGroupFromItsPositiveEndJets
open private originalNativeEndCovariantDerivative_product from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndProductAndBorelJets
open private originalGaugeCore_recoversItsSameWeakJets from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeMeasuredAdmission

private theorem smooth_product_core_converges_in_original_graph :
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
  let Slot := fun j : Fin m =>
    CovariantSobolev.JetValue (n := 4) (r := ASDWeightedGauge.endCoefficientDimension) 0 (j.val+1);
  let lowIdx (j : Fin (m-1)) : Fin m := ⟨j.val,by
    have hj := j.isLt
    omega⟩;
  let nextIdx (j : Fin (m-1)) : Fin m := ⟨j.val+1,by
    have hj := j.isLt
    omega⟩;
  ∀ (lift4 : ∀ j : Fin (m-1), S.Gauge → Lp (Slot (lowIdx j)) 4 μ),
    (∀ j : Fin (m-1), ∃ C : ℝ, 0 < C ∧
      (∀ u : S.Gauge, (fun q : P => lift4 j u q) =ᵐ[μ]
        fun q : P => u.val.2.ofLp (lowIdx j) q) ∧
      (∀ u v : S.Gauge, ‖lift4 j u - lift4 j v‖ ≤ C *
        (‖u.val.2.ofLp (lowIdx j) - v.val.2.ofLp (lowIdx j)‖ +
          ‖u.val.2.ofLp (nextIdx j) - v.val.2.ofLp (nextIdx j)‖))) →
    let Core := ASDWeightedGauge.SmoothCore E H S.atlas g μ A D m;
    let iCore := ASDWeightedGauge.coreGraphMap E H S.atlas g μ A D m;
    Function.Injective (fun x : S.Gauge => x.val.1) →
    ∀ (x y z : S.Gauge)
      (hz : z.val.1 = ASDWeightedGauge.ContinuousGauge.compose E x.val.1 y.val.1)
      (u v : ℕ → Core),
      Tendsto (fun n => iCore (u n)) atTop (𝓝 x.val) →
      Tendsto (fun n => iCore (v n)) atTop (𝓝 y.val) →
      ∃ c : ℕ → Core,
        (∀ n, (c n).val = smooth_gauge_product E (u n).val (v n).val) ∧
        Tendsto (fun n => iCore (c n)) atTop (𝓝 z.val) := by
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
  intro F W _Tan TanMap EndMap hTan hEnd m _J _low _next lift4 h4 _Core _iCore hFaith x y z hz u v hu hv
  let r := ASDWeightedGauge.endCoefficientDimension
  let b := ASDWeightedGauge.endCoefficientBasis
  let J (k : ℕ) := CFCBlock r (endRank k)
  let Gc := ASDWeightedGauge.ContinuousGauge E
  let Γ := ASDWeightedGauge.Gauge E H S.atlas g μ A D m
  let Core := ASDWeightedGauge.SmoothCore E H S.atlas g μ A D m
  let σ := ASDWeightedGauge.positiveJetMap E H S.atlas g μ A D m
  let iCore := ASDWeightedGauge.coreGraphMap E H S.atlas g μ A D m
  let i (a : Core) : Γ := ⟨iCore a,subset_closure (Set.mem_range_self a)⟩
  let R (a : Gc) (k : ℕ) := CovariantSobolev.weightedJet F g D.val b (fun _ => 1)
    (ASDWeightedGauge.gaugeTensor E a) k
  let RA (a : Core) := R (ASDWeightedGauge.ContinuousGauge.ofSmooth E a.val)
  have hRaw (a : Core) (j : Fin m) :
      (fun q => (σ a).ofLp j q) =ᵐ[μ] RA a (j.val+1) := (a.property.2.2 j).coeFn_toLp
  obtain ⟨hu0,hu2,hu4⟩ := actual_same_core_has_native_slot_limits S hTan hEnd lift4 h4 x u hu
  obtain ⟨hv0,hv2,hv4⟩ := actual_same_core_has_native_slot_limits S hTan hEnd lift4 h4 y v hv
  let w (n : ℕ) := smooth_gauge_product E (u n).val (v n).val
  let B := endModelProduct r b
  let M (j : Fin m) := exact_order_product_convergence μ r m (j.val+1)
    (by omega) (by have := j.isLt; omega) B (fun n => RA (u n)) (fun n => RA (v n))
    hu0 hv0 hu2 hv2 hu4 hv4
  choose V L hV hVL using M
  have hprod n := smooth_gauge_product_has_actual_ordered_slots S (u n).val (v n).val
    (u n).property.2.1 (v n).property.2.1
  have hrepl (j : Fin m) (n : ℕ) :
      (V j n : P → J (j.val+1)) =ᵐ[μ]
        R (ASDWeightedGauge.ContinuousGauge.ofSmooth E (w n)) (j.val+1) :=
    (hVL j n).trans (Eventually.of_forall (fun q => ((hprod n).2 (j.val+1) q).symm))
  let c (n : ℕ) : Core := ⟨w n,
    smooth_gauge_product_orbifold E S.atlas (u n).val (v n).val
      (u n).property.1 (v n).property.1,
    (hprod n).1,fun j => (Lp.memLp (V j n)).ae_eq (hrepl j n)⟩
  have hslot (n : ℕ) (j : Fin m) : (σ (c n)).ofLp j = V j n :=
    Lp.ext ((hRaw (c n) j).trans (hrepl j n).symm)
  have hpos : Tendsto (fun n => σ (c n)) atTop (𝓝 (WithLp.toLp 2 L)) := by
    have h := (PiLp.continuous_toLp 2 _ |>.tendsto L).comp
      (tendsto_pi_nhds.mpr (fun j => hV j))
    convert h using 1
    funext n
    apply PiLp.ext
    exact hslot n
  letI : LocallyCompactSpace P := ChartedSpace.locallyCompactSpace (Model 4) P
  letI : ChartedSpace (P × SU2Model) (ASDWeightedGauge.OriginalTotal E) := FiberBundle.chartedSpace'
  letI : LocallyCompactSpace (ASDWeightedGauge.OriginalTotal E) :=
    ChartedSpace.locallyCompactSpace (P × SU2Model) (ASDWeightedGauge.OriginalTotal E)
  let prod := ASDWeightedGauge.ContinuousGauge.compose E x.val.1 y.val.1
  have hx : Tendsto (fun n => (iCore (u n)).1) atTop (𝓝 x.val.1) :=
    (continuous_fst.tendsto x.val).comp hu
  have hy : Tendsto (fun n => (iCore (v n)).1) atTop (𝓝 y.val.1) :=
    (continuous_fst.tendsto y.val).comp hv
  have hpoint : Tendsto (fun n => (iCore (c n)).1) atTop (𝓝 prod) :=
    ((gauge_point_product_continuous E).tendsto (x.val.1,y.val.1)).comp
      (hx.prodMk_nhds hy)
  have hfull : Tendsto (iCore ∘ c) atTop (𝓝 (prod,WithLp.toLp 2 L)) :=
    hpoint.prodMk_nhds hpos
  let z' : Γ := ⟨(prod,WithLp.toLp 2 L),isClosed_closure.mem_of_tendsto hfull
    (Eventually.of_forall fun n => subset_closure (Set.mem_range_self (c n)))⟩
  have heq : z' = z := hFaith (show prod = z.val.1 from hz.symm)
  refine ⟨c,fun _ => rfl,?_⟩
  rw [← heq]
  exact hfull

private abbrev OriginalCore {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :=
  ASDWeightedGauge.SmoothCore S.bundle S.endGeometry S.atlas S.metricData.metric S.measure
    S.reference.val.val S.nativeEnd S.order

/-- The first smooth tensor is the native connection on the literal End section. -/
private theorem smooth_first_is_native_derivative
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    let E := S.bundle;
    let H := S.endGeometry;
    letI := H.fiberBundle;
    letI := H.vectorBundle;
    letI := H.smoothBundle;
    ∀ (u : ASDConfiguration.SmoothGauge E),
      let U : ASDWeightedGauge.EndSection E := fun q => (u.map q).toContinuousLinearMap;
      let T := ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E u);
      ∀ hT : CovariantSobolev.SmoothTensor ASDWeightedGauge.EndModel T,
        ASDWeightedGauge.SmoothEndSection E H U ∧
        ∀ (q : ASDGeometry.Complement G) (t : TangentSpace (𝓡 4) q),
          EndHigherCovariantJets.smoothEndJetTensor E H S.metricData.metric S.reference.val.val
            S.nativeEnd T hT 1 q (fun _ => t) = S.nativeEnd.val U q t := by
  dsimp only
  let G := S.completion
  let E := S.bundle
  let H := S.endGeometry
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro u hT
  let U : ASDWeightedGauge.EndSection E := fun q => (u.map q).toContinuousLinearMap
  let T := ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E u)
  have hU := (EndHigherCovariantJets.originalSmoothTensor_iff_local_evaluations E H T).mp hT
    Set.univ isOpen_univ (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  refine ⟨?_,?_⟩
  · change ASDWeightedGauge.SmoothEndSection E H U
    exact (contMDiffOn_univ.mp hU)
  · intro q t
    rw [congrFun (EndHigherCovariantJets.smoothEndJetTensor_full_value E H S.metricData.metric
      S.reference.val.val S.nativeEnd T hT 1 q) (fun _ => t)]
    change S.nativeEnd.val U q (FiberBundle.extend (Model 4) t q) - (∑ i : Fin 0, _) = _
    simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero, FiberBundle.extend_apply_self]
    rfl

/-- Synchronize the three measured first slots of the same smooth product sequence. -/
private theorem three_l2_slots_common_subsequence
    {P X : Type*} [MeasurableSpace P] [NormedAddCommGroup X] {μ : Measure P}
    (a b c : ℕ → Lp X 2 μ) (A B C : Lp X 2 μ)
    (ha : Tendsto a atTop (𝓝 A)) (hb : Tendsto b atTop (𝓝 B))
    (hc : Tendsto c atTop (𝓝 C)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ᵐ q ∂μ,
      Tendsto (fun n => a (s n) q) atTop (𝓝 (A q)) ∧
      Tendsto (fun n => b (s n) q) atTop (𝓝 (B q)) ∧
      Tendsto (fun n => c (s n) q) atTop (𝓝 (C q)) := by
  obtain ⟨i, hi, hia⟩ := (tendstoInMeasure_of_tendsto_Lp ha).exists_seq_tendsto_ae
  obtain ⟨j, hj, hjb⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hb.comp hi.tendsto_atTop)).exists_seq_tendsto_ae
  obtain ⟨k, hk, hkc⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hc.comp (hi.comp hj).tendsto_atTop)).exists_seq_tendsto_ae
  refine ⟨i ∘ j ∘ k, hi.comp (hj.comp hk), ?_⟩
  filter_upwards [hia, hjb, hkc] with q qa qb qc
  exact ⟨qa.comp (hj.comp hk).tendsto_atTop, qb.comp hk.tendsto_atTop, qc⟩

/-- Recover the actual first smooth tensor from the coordinates of its L² class. -/
private theorem original_core_first_read
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _;
    let E := S.bundle;
    let H := S.endGeometry;
    letI := H.fiberBundle;
    letI := H.vectorBundle;
    letI := H.smoothBundle;
    let bF := EndPositiveJetLimitRecovery.standardEndBasis;
    ∀ (hm : 0 < S.order) (w : OriginalCore S), ∀ᵐ q ∂S.measure,
      EndTensorBorelInverse.pointInverse E H (p := 1) S.metricData.metric bF q
        (EndPositiveJetLimitRecovery.coreNativeLp E H S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeEnd S.order ASDWeightedGauge.endCoefficientDimension
          bF w ⟨0, hm⟩ q) =
      EndHigherCovariantJets.smoothEndJetTensor E H S.metricData.metric S.reference.val.val
        S.nativeEnd (ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E w.val))
        w.property.2.1 1 q := by
  dsimp only
  let G := S.completion
  let E := S.bundle
  let H := S.endGeometry
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro hm w
  let bF := EndPositiveJetLimitRecovery.standardEndBasis
  have h := (EndHigherJetReadout.smoothCore_jetReadout_memLp E H S.atlas S.metricData.metric
    S.measure S.reference.val.val S.nativeEnd S.order ASDWeightedGauge.endCoefficientDimension
    bF w ⟨0, hm⟩).coeFn_toLp
  filter_upwards [h] with q hq
  rw [EndPositiveJetLimitRecovery.coreNativeLp_full_value]
  erw [hq, EndHigherJetReadout.jetReadout_full_value, EndTensorBorelInverse.global_pointReadout,
    EndTensorBorelInverse.pointInverse_readout]

/-- Pass the native smooth first Leibniz rule through the three actual measured
slots of the product core. The resulting jet families realize their graph points. -/
private theorem pass_first_product_to_graph
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI : MeasurableSpace P := borel P;
    let E := S.bundle;
    let H := S.endGeometry;
    letI := H.fiberBundle;
    letI := H.vectorBundle;
    letI := H.smoothBundle;
    let g := S.metricData.metric;
    let A := S.reference.val.val;
    let D := S.nativeEnd;
    let μ := S.measure;
    let m := S.order;
    let i := ASDWeightedGauge.coreGraphMap E H S.atlas g μ A D m;
    let R := fun (x : S.Gauge) (T : ASDWeightedGauge.WeakJets E m) =>
      ASDWeightedGauge.WeakJetRealization E H g μ A D m x.val.1 x.val.2 T;
    ∀ (hGeom : S.GeometryConditions) (hm : 0 < m) (x y z : S.Gauge)
      (a b c : ℕ → OriginalCore S),
      Tendsto (fun n => i (a n)) atTop (𝓝 x.val) →
      Tendsto (fun n => i (b n)) atTop (𝓝 y.val) →
      Tendsto (fun n => i (c n)) atTop (𝓝 z.val) →
      (∀ n, (c n).val = smooth_gauge_product E (a n).val (b n).val) →
      ∃ (X Y Z : ASDWeightedGauge.WeakJets E m), R x X ∧ R y Y ∧ R z Z ∧
        ∀ᵐ q ∂μ, ∀ (t : TangentSpace (𝓡 4) q) (s : E.Fiber q),
          ASDAdjoint.FrobeniusEnd.toEnd _ (Z ⟨1, by omega⟩ q (fun _ => t)) s =
            ASDAdjoint.FrobeniusEnd.toEnd _ (X ⟨1, by omega⟩ q (fun _ => t)) (y.val.1.map q s) +
            x.val.1.map q (ASDAdjoint.FrobeniusEnd.toEnd _ (Y ⟨1, by omega⟩ q (fun _ => t)) s) := by
  classical
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace P := borel P
  intro E H
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro g A D μ m i R hGeom hm x y z a b c ha hb hc hSame
  let F := ASDWeightedGauge.EndModel
  let V := ASDWeightedGauge.EndFiber E
  let r := ASDWeightedGauge.endCoefficientDimension
  let B := EndPositiveJetLimitRecovery.standardEndBasis
  let idx : Fin m := ⟨0, hm⟩
  let coreRead (w : OriginalCore S) := EndPositiveJetLimitRecovery.coreNativeLp E H S.atlas
    g μ A D m r B w idx
  let recover (w : S.Gauge) := EndPositiveJetLimitRecovery.recoveredJetFamily E H g μ (m := m) B w.val.1
  obtain ⟨X, hX, hRX⟩ := originalGaugeCore_recoversItsSameWeakJets S hGeom.volume m x a ha
  obtain ⟨Y, hY, hRY⟩ := originalGaugeCore_recoversItsSameWeakJets S hGeom.volume m y b hb
  obtain ⟨Z, hZ, hRZ⟩ := originalGaugeCore_recoversItsSameWeakJets S hGeom.volume m z c hc
  obtain ⟨k, hk, hLimit⟩ := three_l2_slots_common_subsequence
    (coreRead ∘ a) (coreRead ∘ b) (coreRead ∘ c) (X idx) (Y idx) (Z idx)
    (hX idx) (hY idx) (hZ idx)
  let U (w : ASDConfiguration.SmoothGauge E) : ASDWeightedGauge.EndSection E :=
    fun q => (w.map q).toContinuousLinearMap
  let d (w : OriginalCore S) := EndHigherCovariantJets.smoothEndJetTensor E H g A D
    (ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E w.val))
    w.property.2.1 1
  have hSmooth (n : ℕ) (q : P) (t : TangentSpace (𝓡 4) q) :
      ASDAdjoint.FrobeniusEnd.toEnd _ (d (c n) q (fun _ => t)) =
        (ASDAdjoint.FrobeniusEnd.toEnd _ (d (a n) q (fun _ => t))).comp ((b n).val.map q).toContinuousLinearMap +
        (((a n).val.map q).toContinuousLinearMap).comp (ASDAdjoint.FrobeniusEnd.toEnd _ (d (b n) q (fun _ => t))) := by
    let u := (a n).val
    let v := (b n).val
    let w := (c n).val
    have hu := smooth_first_is_native_derivative S u (a n).property.2.1
    have hv := smooth_first_is_native_derivative S v (b n).property.2.1
    have hw := smooth_first_is_native_derivative S w (c n).property.2.1
    have hUV : U w = fun p => ((u.map p).toContinuousLinearMap).comp
        (v.map p).toContinuousLinearMap := by
      change U (c n).val = _
      rw [hSame n]
      rfl
    have hp : ASDWeightedGauge.SmoothEndSection E H (U w) := hw.1
    rw [hUV] at hp
    have hd := originalNativeEndCovariantDerivative_product S (U u) (U v) hu.1 hv.1 hp q t
    change ASDAdjoint.FrobeniusEnd.toEnd _ (D.val _ q t) = _ at hd
    rw [← hUV] at hd
    change ASDAdjoint.FrobeniusEnd.toEnd _ (d (c n) q (fun _ => t)) = _
    rw [hw.2 q t, hu.2 q t, hv.2 q t]
    exact hd
  have hRaw (w : ℕ → OriginalCore S) : ∀ᵐ q ∂μ, ∀ n,
      EndTensorBorelInverse.pointInverse E H (p := 1) g B q (coreRead (w (k n)) q) =
        d (w (k n)) q :=
    ae_all_iff.mpr fun n => original_core_first_read S hm (w (k n))
  refine ⟨recover x X, recover y Y, recover z Z, hRX, hRY, hRZ, ?_⟩
  filter_upwards [hLimit, hRaw a, hRaw b, hRaw c] with q hq hqa hqb hqc
  intro t s
  let Op := E.Fiber q →L[ℂ] E.Fiber q
  let firstMap := fun w : S.Gauge => fun L => ASDAdjoint.FrobeniusEnd.toEnd _
    (recover w L idx.succ q (fun _ => t))
  let value (w : OriginalCore S) : Op := ASDAdjoint.FrobeniusEnd.toEnd _ (d w q (fun _ => t))
  let zeroMap (w : OriginalCore S) : Op := (w.val.map q).toContinuousLinearMap
  let firstAt (l : CovariantSobolev.JetValue (n := 4) (r := r) 0 1) : Op :=
    ASDAdjoint.FrobeniusEnd.toEnd _
    (EndTensorBorelInverse.pointInverse E H (p := 1) g B q l (fun _ => t))
  have firstAt_cont : Continuous firstAt :=
    (ASDAdjoint.FrobeniusEnd.operatorEquiv (E.Fiber q)).continuous.comp
      ((continuous_eval_const (fun _ : Fin 1 => t)).comp
        (EndTensorBorelInverse.pointInverse E H (p := 1) g B q).continuous_of_finiteDimensional)
  have hFirst (w : ℕ → OriginalCore S) (v : S.Gauge) (L)
      (h : Tendsto (fun n => coreRead (w (k n)) q) atTop (𝓝 (L idx q)))
      (hRaw : ∀ n, EndTensorBorelInverse.pointInverse E H (p := 1) g B q
          (coreRead (w (k n)) q) = d (w (k n)) q) :
        Tendsto (fun n => value (w (k n))) atTop (𝓝 (firstMap v L)) := by
    apply ((firstAt_cont.tendsto (L idx q)).comp h).congr'
    exact Eventually.of_forall fun n => congrArg
      (fun T => ASDAdjoint.FrobeniusEnd.toEnd _ (T (fun _ : Fin 1 => t))) (hRaw n)
  have hZero (w : ℕ → OriginalCore S) (v : S.Gauge)
      (h : Tendsto (fun n => i (w n)) atTop (𝓝 v.val)) :
      Tendsto (fun n => zeroMap (w (k n))) atTop (𝓝 (v.val.1.map q).toContinuousLinearMap) :=
    ((ASDAdjoint.FrobeniusEnd.operatorEquiv (E.Fiber q)).continuous.tendsto _).comp
      ((GaugeZeroJetCompactLimit.core_frobenius_evaluation E H S.atlas g μ A D m v w h q).comp
        hk.tendsto_atTop)
  have hComp (f g : ℕ → Op) (F G : Op) (hf : Tendsto f atTop (𝓝 F))
      (hg : Tendsto g atTop (𝓝 G)) :
      Tendsto (fun n => (f n).comp (g n)) atTop (𝓝 (F.comp G)) :=
    ((ContinuousLinearMap.compL ℂ (E.Fiber q) (E.Fiber q) (E.Fiber q)).continuous₂.tendsto _).comp
      (hf.prodMk_nhds hg)
  have hRight := (hComp _ _ _ _ (hFirst a x X hq.1 hqa) (hZero b y hb)).add
    (hComp _ _ _ _ (hZero a x ha) (hFirst b y Y hq.2.1 hqb))
  have hEq := tendsto_nhds_unique (hFirst c z Z hq.2.2 hqc)
    (hRight.congr' (Eventually.of_forall fun n => (hSmooth (k n) q t).symm))
  exact congrArg (fun U : Op => U s) hEq

private theorem continuousGauge_ext_map
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    {E : FramedSU2Bundle.{u} disk G} {a b : ASDWeightedGauge.ContinuousGauge E}
    (h : a.map = b.map) : a = b := by
  cases a
  cases b
  cases h
  rfl

theorem the_same_original_gauge_has_its_weak_first_leibniz_and_orbit_equivalence :
    NativeGaugeFirstJetAndOrbitContract := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  intro E J g Aref Dref μ H
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro F V Tan TanMap EndMap hGeom hTan hEnd m Gauge gm W R first
  obtain ⟨lift4, one, inv, mul, hlift4, hOne, hInv, hMul, hFaith⟩ :=
    OriginalASDActualGaugeGroupFromItsPositiveEndJets.the_original_gauge_has_its_positive_jet_products_and_literal_group_operations
      S hGeom hTan hEnd
  change gm one = ASDWeightedGauge.ContinuousGauge.identity E at hOne
  change (∀ u, gm (inv u) = ASDWeightedGauge.ContinuousGauge.inverse E (gm u)) at hInv
  change (∀ u v, gm (mul u v) = ASDWeightedGauge.ContinuousGauge.compose E (gm u) (gm v)) at hMul
  change Function.Injective gm at hFaith
  choose jet hJet using original_weak_realization S hGeom
  have hUnique (hm : 0 < m) (u : Gauge) (other : W) (hOther : R u other) :
      ∀ᵐ q ∂μ, ∀ (v : Tan q) (s : E.Fiber q),
        first hm other q v s = first hm (jet u) q v s := by
    let i : Fin m := ⟨0, hm⟩
    have h₁ := hOther.2.2 i
    have h₂ := (hJet u).2.2 i
    filter_upwards [h₁, h₂] with q hq₁ hq₂
    have eq : CovariantWeakSobolev.weightedTensor F (V := V) (p := 1) g
        ASDWeightedGauge.endCoefficientBasis (fun _ => 1) (other i.succ) q =
      CovariantWeakSobolev.weightedTensor F (V := V) (p := 1) g
        ASDWeightedGauge.endCoefficientBasis (fun _ => 1) (jet u i.succ) q :=
      hq₁.trans hq₂.symm
    have eqT : other i.succ q = jet u i.succ q := by
      apply first_metric_read_injective g ASDWeightedGauge.endCoefficientBasis q
      simpa only [CovariantWeakSobolev.weightedTensor,
        CFCMetricReadout.originalTensorReadout_full_value, one_mul] using eq
    intro t s
    exact congrArg (fun T => ASDAdjoint.FrobeniusEnd.toEnd _ (T (fun _ : Fin 1 => t)) s) eqT
  have hProduct (hm : 0 < m) (u v : Gauge) :
      ∀ᵐ q ∂μ, ∀ (t : Tan q) (s : E.Fiber q),
        first hm (jet (mul u v)) q t s =
          first hm (jet u) q t ((gm v).map q s) + (gm u).map q (first hm (jet v) q t s) := by
    obtain ⟨a, _, _, _, ha, _, _, _, _⟩ :=
      GaugeZeroWeakStep.actualGauge_all_weakDerivatives E H S.atlas g μ
        Aref S.nativeEnd m hGeom.volume u
    obtain ⟨b, _, _, _, hb, _, _, _, _⟩ :=
      GaugeZeroWeakStep.actualGauge_all_weakDerivatives E H S.atlas g μ
        Aref S.nativeEnd m hGeom.volume v
    obtain ⟨c, hProductCore, hc⟩ := smooth_product_core_converges_in_original_graph
      S hTan hEnd lift4 hlift4 hFaith u v (mul u v) (hMul u v) a b ha hb
    obtain ⟨X, Y, Z, hX, hY, hZ, hEq⟩ :=
      pass_first_product_to_graph S hGeom hm u v (mul u v) a b c ha hb hc hProductCore
    filter_upwards [hEq, hUnique hm u X hX, hUnique hm v Y hY,
      hUnique hm (mul u v) Z hZ] with q hq hqx hqy hqz
    intro t s
    rw [← hqz t s, ← hqx t ((gm v).map q s), ← hqy t s]
    exact hq t s
  have identityMap (q : P) (s : E.Fiber q) : (gm one).map q s = s := by
    rw [hOne]
    rfl
  have inverseLeft (u : Gauge) (q : P) (s : E.Fiber q) :
      (gm (inv u)).map q ((gm u).map q s) = s := by
    rw [hInv]
    exact ((gm u).map q).symm_apply_apply s
  have inverseRight (u : Gauge) (q : P) (s : E.Fiber q) :
      (gm u).map q ((gm (inv u)).map q s) = s := by
    rw [hInv]
    exact ((gm u).map q).apply_symm_apply s
  have hOneZero (hm : 0 < m) :
      ∀ᵐ q ∂μ, ∀ (t : Tan q) (s : E.Fiber q), first hm (jet one) q t s = 0 := by
    have hId : mul one one = one := by
      apply hFaith
      rw [hMul]
      apply continuousGauge_ext_map
      funext q
      apply ContinuousLinearEquiv.ext
      funext s
      change (gm one).map q ((gm one).map q s) = (gm one).map q s
      rw [identityMap]
    filter_upwards [hProduct hm one one] with q hq
    intro t s
    let D := first hm (jet one) q t s
    have h : D + 0 = D + D := by
      simpa only [add_zero, hId, identityMap, D] using hq t s
    exact (add_left_cancel h).symm
  have hInverse (hm : 0 < m) (u : Gauge) :
      ∀ᵐ q ∂μ, ∀ (t : Tan q) (s : E.Fiber q),
        first hm (jet (inv u)) q t s =
          -((gm (inv u)).map q (first hm (jet u) q t ((gm (inv u)).map q s))) := by
    have hId : mul (inv u) u = one := by
      apply hFaith
      rw [hMul]
      apply continuousGauge_ext_map
      funext q
      apply ContinuousLinearEquiv.ext
      funext s
      change (gm (inv u)).map q ((gm u).map q s) = (gm one).map q s
      rw [inverseLeft, identityMap]
    filter_upwards [hProduct hm (inv u) u, hOneZero hm] with q hq hzero
    intro t s
    have h := hq t ((gm (inv u)).map q s)
    rw [hId, hzero, inverseRight] at h
    exact eq_neg_iff_add_eq_zero.mpr h.symm
  refine ⟨one, inv, mul, jet, hJet, hOne, hInv, hMul, hUnique, hOneZero, hInverse, hProduct, ?_⟩
  intro hReal
  have hm : 0 < m := lt_of_lt_of_le (by decide : 0 < 4) hGeom.order_admissible
  have hRepresentative (b : S.Configuration) (B B' : ASDAdjoint.CovariantTensor E 1)
      (hB : ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (m - 1) (fun _ => 1) b B)
      (hB' : ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (m - 1) (fun _ => 1) b B') :
      ∀ᵐ q ∂μ, B q = B' q := by
    have h : CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel
        g ASDDomains.coefficientBasis (fun _ => 1) B =ᵐ[μ]
      CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel
        g ASDDomains.coefficientBasis (fun _ => 1) B' := hB.trans hB'.symm
    filter_upwards [h] with q hq
    apply first_metric_read_injective g ASDDomains.coefficientBasis q
    simpa only [CovariantWeakSobolev.weightedTensor,
      CFCMetricReadout.originalTensorReadout_full_value, one_mul] using hq
  refine ⟨?_, ?_, ?_⟩
  · intro a
    obtain ⟨A, hA⟩ := hReal a
    refine ⟨one, A, A, jet one, hA, hA, hJet one, hm, ?_⟩
    intro h
    filter_upwards [hOneZero h] with q hq
    intro t s
    change first h (jet one) q t s +
      ASDAdjoint.AdjointFiber.toEnd _ (A q (fun _ => t)) ((gm one).map q s) =
      (gm one).map q (ASDAdjoint.AdjointFiber.toEnd _ (A q (fun _ => t)) s)
    simp only [hq t s, identityMap, zero_add]
  · intro a b hab
    obtain ⟨u, A, B, T, hA, hB, hT, _, huv⟩ := hab
    refine ⟨inv u, B, A, jet (inv u), hB, hA, hJet _, hm, ?_⟩
    intro h
    filter_upwards [huv h, hUnique h u T hT, hInverse h u] with q hq hqt hqinv
    intro t s
    let U := (gm u).map q
    let V := (gm (inv u)).map q
    let A₀ := ASDAdjoint.AdjointFiber.toEnd _ (A q (fun _ => t))
    let B₀ := ASDAdjoint.AdjointFiber.toEnd _ (B q (fun _ => t))
    change first h (jet (inv u)) q t s + A₀ (V s) = V (B₀ s)
    have hub : first h T q t (V s) + B₀ (U (V s)) = U (A₀ (V s)) :=
      hq t (V s)
    rw [hqt, show U (V s) = s from inverseRight u q s] at hub
    have hvb := congrArg V hub
    simp only [map_add, show ∀ x, V (U x) = x from inverseLeft u q] at hvb
    rw [hqinv t s]
    change -(V (first h (jet u) q t (V s))) + A₀ (V s) = V (B₀ s)
    rw [← hvb]
    abel
  · intro a b c hab hbc
    obtain ⟨u, A, B, T, hA, hB, hT, _, hAB⟩ := hab
    obtain ⟨v, B', C, U, hB', hC, hU, _, hBC⟩ := hbc
    refine ⟨mul v u, A, C, jet (mul v u), hA, hC, hJet _, hm, ?_⟩
    intro h
    filter_upwards [hAB h, hBC h, hUnique h u T hT, hUnique h v U hU,
      hRepresentative b B B' hB hB', hProduct h v u] with q hq₁ hq₂ hqt hqu hqB hqp
    intro t s
    let a₀ := ASDAdjoint.AdjointFiber.toEnd _ (A q (fun _ => t))
    let b₀ := ASDAdjoint.AdjointFiber.toEnd _ (B q (fun _ => t))
    let c₀ := ASDAdjoint.AdjointFiber.toEnd _ (C q (fun _ => t))
    let f := (gm u).map q
    let g := (gm v).map q
    change first h (jet (mul v u)) q t s + c₀ ((gm (mul v u)).map q s) =
      (gm (mul v u)).map q (a₀ s)
    rw [hMul, hqp t s]
    change (first h (jet v) q t (f s) + g (first h (jet u) q t s)) +
      c₀ (g (f s)) = g (f (a₀ s))
    have h₁ : first h T q t s + b₀ (f s) = f (a₀ s) := hq₁ t s
    rw [hqt] at h₁
    have h₂ : first h U q t (f s) + c₀ (g (f s)) =
        g (ASDAdjoint.AdjointFiber.toEnd _ (B' q (fun _ => t)) (f s)) := hq₂ t (f s)
    rw [hqu, ← hqB] at h₂
    calc
      _ = g (first h (jet u) q t s) +
          (first h (jet v) q t (f s) + c₀ (g (f s))) := by abel
      _ = g (first h (jet u) q t s) + g (b₀ (f s)) := by rw [h₂]
      _ = g (f (a₀ s)) := by rw [← map_add, h₁]

end KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeFirstJetAndOrbit
