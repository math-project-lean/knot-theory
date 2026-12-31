import KnotHolonomy.ProofExecution20261113.OriginalASDActualIntertwiningGaugeHasItsWeightedDerivativeAndIncomingLimit
import KnotHolonomy.ProofExecution20261113.OriginalASDActualIntertwiningGaugeHasBothLiteralEndLimits
import KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
import KnotHolonomy.ProofExecution20261113.OriginalASDWeakStabilizerRecoversItsSmoothParallelLine
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeChartAndCartanReads

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 22000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 8192
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

namespace KnotHolonomy.ProofExecution20261113.OriginalIntertwiningGaugeHasItsBothReducibleEndLimits
universe u

open ASDWeightedGauge
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofExecution20261113.CFCMetricReadout
open KnotHolonomy.ProofExecution20261113.PhysicalTangentMetric
open PhysicalTangent
open scoped MeasureTheory
open private actual_core_read_raw pointTensorOfReadout readout_pointTensor pointTensor_readout from
  KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
open private originalAdjointWeakCoefficient_boundedByItsCFC from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeChartAndCartanReads
open private equal_tensor_of_native_readout from
  KnotHolonomy.ProofExecution20261113.OriginalASDWeakStabilizerRecoversItsSmoothParallelLine
open private norm_oneForm_eval actual_adjoint_operator_bound continuous_adjoint_coefficient_of_smooth
  continuous_adjoint_chartDomain smooth_weighted_adjoint_tensor
  regularity_of_same_first_end_tensor intertwining_first_tensor intertwining_first_tensor_apply
  adjoint_coefficient_add_continuous first_intertwining_coefficient_continuous
  actual_gauge_norm complete_incoming_frame pointwise_eq_of_continuous_adjoint_reads
  Incoming positive_time_lift positive_time_lift_value incoming_parameter incoming_parameter_off
  incoming_point incoming_trivialization incoming_trivialization_base incoming_frame_isometry
  incoming_framed_operator incoming_framed_operator_apply incoming_framed_gauge_continuous
  same_incoming_gauge_time_derivative from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualIntertwiningGaugeHasItsWeightedDerivativeAndIncomingLimit
open private Boundary CModel outer_parameter outer_parameter_off outer_point
  outer_framed_operator outer_framed_value outer_frame_isometry
  outerPoint outer_point_velocity_metric endBoundaryOperator
  outer_gauge_column_c1_and_derivative outer_framed_operator_le patched_cone_zero_pair from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualIntertwiningGaugeHasBothLiteralEndLimits

/-- The common high chart read uses only smoothness and 0 < weight ≤ 1.
    Adaptation of IncomingLimit:304–506, with neither end forced to have unit weight. -/
private theorem both_high_read :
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

  ∀ (hGeom : S.GeometryConditions), S.EndWeightConditions (fun _ : Bool => True) →
    let m := S.order
    let Tensor := ASDAdjoint.CovariantTensor E
    let WW := ASDDomains.Sobolev E J S.atlas g μ Aref Dref
    let b := ASDDomains.coefficientBasis
    let r := ASDDomains.coefficientDimension
    let ad := ASDAdjoint.AdjointModel
    let AdV := ASDAdjoint.Fiber E
    let Tan := TangentSpace (𝓡 4) (M := P)
    let frameA := CovariantWeakSobolev.chartDomain (n := 4) ad (V := AdV)
    ∀ (X : Submodule ℝ (ASDDomains.JetSpace μ 1 m))
      (hX : (X : Set (ASDDomains.JetSpace μ 1 m)) =
        ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 1 m),
    let enc (x : X) : WW 1 m := ⟨x.val, by
      rw [← hX]
      exact x.property⟩
    ∀ q₀ : P, ∃ (read : X → Tensor 1) (C : ℝ),
      0 < C ∧
      (∀ x, ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 m S.weight (enc x) (read x)) ∧
      (∀ x a (j : Fin 1 → Fin 4) (l : Fin r),
        ContinuousOn (CovariantWeakSobolev.tensorCoefficient ad b (read x) a j l) (frameA a)) ∧
      (∀ (x : X) (q : P) (v : Tan q) (w : E.Fiber q),
        ‖ASDAdjoint.AdjointFiber.toEnd _ (read x q (fun _ => v)) w‖ ≤
          C * S.weight q * ‖x‖ * Real.sqrt (g.tensor q v v) * ‖w‖) := by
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
  letI := G.ambientT2
  letI : BorelSpace P := ⟨rfl⟩

  intro E J g Aref Dref μ hGeom hEnd m Tensor WW b r ad AdV Tan frameA X hX enc q₀
  have hm : 4 ≤ m := hGeom.order_admissible
  have hPos : ∀ q : P, 0 < S.weight q ∧ S.weight q ≤ 1 := hEnd.1.2.1
  have hw : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight := hEnd.1.1
  obtain ⟨ev, M, hNorm, hCore, hAe⟩ := actual_core_read_raw S hGeom q₀ 1 m hm X hX
  let R (q : P) := originalTensorReadout (V := AdV) (p := 1) ad g q b
  let read (x : X) : Tensor 1 := fun q => pointTensorOfReadout E J g q 1 (S.weight q • ev q x)
  have hRval (T : Tensor 1) (q : P) :
      CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) T q = R q (T q) := by
    apply PiLp.ext
    intro i
    simp only [CovariantWeakSobolev.weightedTensor, R, originalTensorReadout_full_value, one_mul]
    rfl
  have hReadEq (x : X) (q : P) : R q (read x q) = S.weight q • ev q x :=
    readout_pointTensor E J g q 1 _
  have hReadCore (a : ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 1 m)
      (x : X) (hx : x.val = ASDDomains.jetMap E J S.atlas g μ Aref Dref 1 m a) :
      read x = fun q => S.weight q • a.val.val q := by
    funext q
    change pointTensorOfReadout E J g q 1 (S.weight q • ev q x) = _
    rw [hCore a x hx q, map_smul]
    exact congrArg (S.weight q • ·) (pointTensor_readout E J g q 1 (a.val.val q))
  have hReadPhys (x : X) :
      ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 m S.weight (enc x) (read x) := by
    change CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) (read x) =ᵐ[μ]
      (fun q => S.weight q • x.val.ofLp 0 q)
    filter_upwards [hAe x] with q hq
    rw [hRval, hReadEq, hq]
  let Mpos := max 1 M
  have hMpos : 0 < Mpos := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hReadOp (x : X) (q : P) : ‖R q (read x q)‖ ≤ S.weight q * (Mpos * ‖x‖) := by
    rw [hReadEq, norm_smul, Real.norm_of_nonneg (hPos q).1.le]
    exact mul_le_mul_of_nonneg_left
      (((ev q).le_opNorm x).trans (mul_le_mul_of_nonneg_right
        ((hNorm q).trans (le_max_right _ _)) (norm_nonneg _))) (hPos q).1.le
  have hReadSub (x y : X) (q : P) : read (x - y) q = read x q - read y q := by
    simp only [read, map_sub, smul_sub]
  have hChart (x : X) (a : P) (β : Fin 1 → Fin 4) (l : Fin r) :
      ContinuousOn (CovariantWeakSobolev.tensorCoefficient ad b (read x) a β l) (frameA a) := by
    let jet := ASDDomains.jetMap E J S.atlas g μ Aref Dref 1 m
    have hx : x.val ∈ closure (range jet) := by
      rw [show closure (range jet) = (X : Set _) from hX.symm]
      exact x.property
    obtain ⟨v, hv, ht⟩ := mem_closure_iff_seq_limit.mp hx
    choose ax hax using hv
    let xn (n : ℕ) : X :=
      ⟨v n, by
        change v n ∈ (X : Set _)
        rw [hX]
        exact subset_closure (show v n ∈ range jet from ⟨ax n,hax n⟩)⟩
    have hLim : Tendsto xn atTop (𝓝 x) :=
      Topology.IsEmbedding.subtypeVal.isInducing.tendsto_nhds_iff.mpr ht
    let f (T : Tensor 1) := CovariantWeakSobolev.tensorCoefficient ad b T a β l
    have hfp (n : ℕ) : ContinuousOn (f (read (xn n))) (frameA a) := by
      rw [hReadCore (ax n) (xn n) (hax n).symm]
      exact continuous_adjoint_coefficient_of_smooth E J _
        (smooth_weighted_adjoint_tensor E J S.weight hw _ (ax n).val.property.1) a β l
    have hOpen := continuous_adjoint_chartDomain E J a
    intro z hz
    obtain ⟨ρ, hρ, hBall⟩ := Metric.isOpen_iff.mp hOpen z hz
    let K := Metric.closedBall z (ρ / 2)
    have hK : IsCompact K := isCompact_closedBall _ _
    have hSub : K ⊆ frameA a := (Metric.closedBall_subset_ball (by linarith)).trans hBall
    obtain ⟨B, hB, hBound⟩ := originalAdjointWeakCoefficient_boundedByItsCFC S a β l K hK hSub
    have hd (t : Model 4) (ht : t ∈ K) (n : ℕ) :
        f (read (xn n) - read x) t = f (read (xn n)) t - f (read x) t := by
      let q := (extChartAt (𝓡 4) a).symm t
      let e := trivializationAt ad AdV a
      let v (j : Fin 1) := chartFrame a t (β j)
      have hq : q ∈ e.baseSet := (hSub ht).2
      change b.repr (e ⟨q, (read (xn n) q - read x q) v⟩).2 l =
        b.repr (e ⟨q, read (xn n) q v⟩).2 l - b.repr (e ⟨q, read x q v⟩).2 l
      simp only [← e.continuousLinearMapAt_apply_of_mem ℝ hq, sub_apply, map_sub, Finsupp.sub_apply]
    have hUnif : TendstoUniformlyOn (fun n => f (read (xn n))) (f (read x)) atTop K := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have hLim' : Tendsto (fun n => (B * Mpos) * ‖xn n - x‖) atTop (𝓝 0) := by
        simpa only [sub_self, norm_zero, mul_zero] using
          (tendsto_const_nhds.mul (hLim.sub tendsto_const_nhds).norm :
            Tendsto (fun n => (B * Mpos) * ‖xn n - x‖) atTop (𝓝 ((B * Mpos) * ‖x - x‖)))
      filter_upwards [(tendsto_order.1 hLim').2 ε hε] with n hn t ht
      rw [dist_comm, Real.dist_eq, ← hd t ht n]
      let q := (extChartAt (𝓡 4) a).symm t
      calc
        _ ≤ B * ‖R q ((read (xn n) - read x) q)‖ := hBound _ t ht
        _ = B * ‖R q (read (xn n - x) q)‖ := by rw [hReadSub]; rfl
        _ ≤ B * (Mpos * ‖xn n - x‖) := by
          apply mul_le_mul_of_nonneg_left _ hB
          exact (hReadOp _ q).trans (mul_le_of_le_one_left
            (mul_nonneg hMpos.le (norm_nonneg _)) (hPos q).2)
        _ = (B * Mpos) * ‖xn n - x‖ := (mul_assoc _ _ _).symm
        _ < ε := hn
    have hC : ContinuousOn (f (read x)) K :=
      hUnif.continuousOn (Eventually.of_forall fun n => (hfp n).mono hSub).frequently
    have hNH : K ∈ 𝓝 z := Metric.closedBall_mem_nhds _ (by positivity)
    exact ((hC z (mem_of_mem_nhds hNH)).continuousAt hNH).continuousWithinAt
  let C₀ := max 1 ‖ASDAdjoint.AdjointFiber.endInclusion SU2Model‖
  have hC₀ : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let C := 4 * C₀ * Mpos
  refine ⟨read, C, mul_pos (mul_pos (by norm_num) hC₀) hMpos, hReadPhys, hChart, ?_⟩
  intro x q v w
  have hBound := norm_oneForm_eval g b q (read x q) v
  have hT : ‖read x q (fun _ => v)‖ ≤
      4 * (S.weight q * (Mpos * ‖x‖)) * Real.sqrt (g.tensor q v v) := by
    exact hBound.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hReadOp x q) (by norm_num)) (Real.sqrt_nonneg _))
  calc
    _ ≤ ‖ASDAdjoint.AdjointFiber.endInclusion SU2Model‖ * ‖read x q (fun _ => v)‖ * ‖w‖ :=
      actual_adjoint_operator_bound E J q _ w
    _ ≤ C₀ * (4 * (S.weight q * (Mpos * ‖x‖)) * Real.sqrt (g.tensor q v v)) * ‖w‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul (le_max_right _ _) hT (norm_nonneg _) hC₀.le)
        (norm_nonneg _)
    _ = _ := by dsimp only [C]; ring

/-- Inner time ray, adapted from IncomingLimit:1768–1905 for the two positive weights. -/
private theorem reducible_incoming
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (hEnd : S.EndWeightConditions (fun _ : Bool => True)) :
    let G := S.completion
    let E := S.bundle
    let H := S.endGeometry
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := H.fiberBundle
    letI := H.vectorBundle
    letI := H.smoothBundle
    let P := ASDGeometry.Complement G
    let F := EndModel
    let V := EndFiber E
    let b := endCoefficientBasis
    let g := S.metricData.metric
    let O := CovariantWeakSobolev.chartDomain (n := 4) F (V := V)
    let β : Fin 0 → Fin 4 := Fin.elim0
    ∀ (u : ContinuousGauge E) (dt : CovariantSobolev.Tensor (n := 4) (V := V) 1),
      let f := fun a l => CovariantWeakSobolev.tensorCoefficient F b (gaugeTensor E u) a β l
      (∀ a l, ContDiffOn ℝ 1 (f a l) (O a)) →
      (∀ (a : P) (z : Model 4), z ∈ O a → ∀ i l,
        fderiv ℝ (f a l) z (EuclideanSpace.basisFun (Fin 4) ℝ i) =
          CovariantWeakSobolev.weakPartialCoefficient F g S.nativeEnd.val b (gaugeTensor E u) dt a i β l z) →
      ∀ c : ℝ, 0 ≤ c →
      (∀ (q : P) (v : TangentSpace (𝓡 4) q) (w : E.Fiber q),
        ‖ASDAdjoint.FrobeniusEnd.toEnd _ (dt q (fun _ => v)) w‖ ≤
          c * S.weight q * Real.sqrt (g.tensor q v v) * ‖w‖) →
      ∃ (lim : Incoming K → SU2Model ≃ₗᵢ[ℂ] SU2Model),
        (∀ w : SU2Model, Continuous (fun y => lim y w)) ∧
        ∀ (z : UnitS3 × Completion.PositiveTime) (hz : 1 < z.2.val)
          (hoff : ASDGeometry.openEndMap (d := disk) false z ∉ Set.range (Completion.surfaceMap disk)),
          let q := ASDGeometry.endPoint G false z hoff
          ∀ w : E.Fiber q,
            ‖ASDReference.endCoefficient E false q (u.map q w) -
                lim (ASDGeometry.endBoundaryPoint G false z hoff)
                  (ASDReference.endCoefficient E false q w)‖ ≤
              (c / S.delta false) * Real.exp (-S.delta false * z.2.val) *
                ‖ASDReference.endCoefficient E false q w‖ := by
  classical
  intro G E H
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro P F V b g O β u dt f hC hF c hc hB
  let e := incoming_trivialization E
  have hδ := hEnd.1.2.2.1 false trivial
  let vel (y : Incoming K) (r : ℝ) :=
    ASDGeometry.endVector G false (incoming_parameter y r) (incoming_parameter_off G y r) (0,1)
  let U (y : Incoming K) (r : ℝ) :=
    incoming_framed_operator E (incoming_point G y r) (u.map (incoming_point G y r)).toContinuousLinearMap
  let D (y : Incoming K) (r : ℝ) :=
    incoming_framed_operator E (incoming_point G y r)
      (ASDAdjoint.FrobeniusEnd.toEnd _ (dt (incoming_point G y r) (fun _ => vel y r)))
  have frame_const (y : Incoming K) (r : ℝ) :
      ∃ L : E.Fiber (incoming_point G y r) ≃ₗᵢ[ℂ] SU2Model,
        (∀ w, L w = ASDReference.endCoefficient E false (incoming_point G y r) w) ∧
        ∀ w, e.symm (incoming_point G y r) w = L.symm w := by
    obtain ⟨L,hL⟩ := incoming_frame_isometry E y r
    refine ⟨L,hL,?_⟩
    intro w
    apply L.injective
    rw [L.apply_symm_apply,hL]
    change (e ⟨incoming_point G y r,e.symm (incoming_point G y r) w⟩).2 = w
    rw [e.apply_mk_symm (incoming_trivialization_base E y r)]
  have hU (y : Incoming K) (r : ℝ) (hr : 1 < r) (w : SU2Model) : ‖U y r w‖ = ‖w‖ := by
    obtain ⟨L,hL,hBack⟩ := frame_const y r
    dsimp only [U]
    rw [incoming_framed_operator_apply E _ (incoming_trivialization_base E y r)]
    change ‖ASDReference.endCoefficient E false (incoming_point G y r)
      (u.map (incoming_point G y r) (e.symm (incoming_point G y r) w))‖ = ‖w‖
    rw [← hL, L.norm_map, actual_gauge_norm E u, hBack, L.symm.norm_map]
  have hTime (y : Incoming K) (r : ℝ) (hr : 1 < r) :
      1 < (incoming_parameter y r).2.val := by
    change 1 < (positive_time_lift r).val
    rwa [positive_time_lift_value (zero_lt_one.trans hr)]
  have hW (y : Incoming K) (r : ℝ) (hr : 1 < r) :
      S.weight (incoming_point G y r) = Real.exp (-S.delta false * r) := by
    have h := hEnd.1.2.2.2 false (incoming_parameter y r) (hTime y r hr)
      (incoming_parameter_off G y r)
    split at h
    · have hrEq : (incoming_parameter y r).2.val = r := positive_time_lift_value (zero_lt_one.trans hr)
      rw [hrEq] at h
      exact h
    · rename_i hf
      exact (hf trivial).elim
  have hMetric (y : Incoming K) (r : ℝ) (hr : 1 < r) :
      g.tensor (incoming_point G y r) (vel y r) (vel y r) = 1 := by
    let z := incoming_parameter y r
    let hp := incoming_parameter_off G y r
    have h := hGeom.metric.2.2 false z (hTime y r hr) hp (0,1) (0,1)
    have hz : ASDGeometry.endSpatialVector G false z hp (0,1) = 0 := map_zero _
    have hzero := KnotHolonomy.Dots.Development.SphereIntegration.patchedConeInner_smul_left
      (ASDGeometry.endKnot (K := K) false) (ν : ℝ) 0 (ASDGeometry.endBoundaryPoint G false z hp) 0 0
    have hzero' : KnotHolonomy.Dots.Development.SphereIntegration.patchedConeInner
        (ASDGeometry.endKnot (K := K) false) (ν : ℝ) (ASDGeometry.endBoundaryPoint G false z hp) 0 0 = 0 := by
      simpa only [zero_smul,zero_mul] using hzero
    rw [hz,hzero'] at h
    exact h.trans (by norm_num)
  have hD (y : Incoming K) (r : ℝ) (hr : 1 < r) (w : SU2Model) :
      ‖D y r w‖ ≤ c * Real.exp (-S.delta false * r) * ‖w‖ := by
    obtain ⟨L,hL,hBack⟩ := frame_const y r
    dsimp only [D]
    rw [incoming_framed_operator_apply E _ (incoming_trivialization_base E y r),← hL,L.norm_map,hBack]
    have hh := hB (incoming_point G y r) (vel y r) (L.symm w)
    rwa [hW y r hr,hMetric y r hr,Real.sqrt_one,mul_one,L.symm.norm_map] at hh
  obtain ⟨lim,hLim,hErr⟩ := complete_incoming_frame U D hc hδ
    (fun r _ w => incoming_framed_gauge_continuous E u r w) hU
    (same_incoming_gauge_time_derivative S hGeom u dt hC hF) hD
  refine ⟨lim,hLim,?_⟩
  have hLink (y : Incoming K) (r : ℝ) (hr : 1 < r) :
      let q := incoming_point G y r
      ∀ w : E.Fiber q,
        ‖ASDReference.endCoefficient E false q (u.map q w) -
            lim y (ASDReference.endCoefficient E false q w)‖ ≤
          (c / S.delta false) * Real.exp (-S.delta false * r) *
            ‖ASDReference.endCoefficient E false q w‖ := by
    intro q w
    obtain ⟨L,hL,hBack⟩ := frame_const y r
    have h := hErr y r hr (L w)
    dsimp only [U] at h
    rw [incoming_framed_operator_apply E _ (incoming_trivialization_base E y r),hBack,
      L.symm_apply_apply,hL] at h
    exact h
  intro z hz hoff
  let y := ASDGeometry.endBoundaryPoint G false z hoff
  have hzEq : incoming_parameter y z.2.val = z :=
    Prod.ext rfl (Subtype.ext (positive_time_lift_value (zero_lt_one.trans hz)))
  have hqEq : incoming_point G y z.2.val = ASDGeometry.endPoint G false z hoff := by
    apply Subtype.ext
    exact congrArg (ASDGeometry.openEndMap (d := disk) false) hzEq
  have hb := hLink y z.2.val hz
  dsimp only at hb
  rw [hqEq] at hb
  exact hb

/-- The actual outer temporal column has no boundary-connection term.
    This uses the native frame calculation, not the spectral-gap argument. -/
private theorem reducible_outgoing
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (hEnd : S.EndWeightConditions (fun _ : Bool => True)) :
    let G := S.completion
    let E := S.bundle
    let H := S.endGeometry
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := H.fiberBundle
    letI := H.vectorBundle
    letI := H.smoothBundle
    let P := ASDGeometry.Complement G
    let F := EndModel
    let V := EndFiber E
    let b := endCoefficientBasis
    let g := S.metricData.metric
    let O := CovariantWeakSobolev.chartDomain (n := 4) F (V := V)
    let β : Fin 0 → Fin 4 := Fin.elim0
    ∀ (u : ContinuousGauge E) (dt : CovariantSobolev.Tensor (n := 4) (V := V) 1),
      let f := fun a l => CovariantWeakSobolev.tensorCoefficient F b (gaugeTensor E u) a β l
      (∀ a l, ContDiffOn ℝ 1 (f a l) (O a)) →
      (∀ (a : P) (z : Model 4), z ∈ O a → ∀ i l,
        fderiv ℝ (f a l) z (EuclideanSpace.basisFun (Fin 4) ℝ i) =
          CovariantWeakSobolev.weakPartialCoefficient F g S.nativeEnd.val b (gaugeTensor E u) dt a i β l z) →
      ∀ c : ℝ, 0 ≤ c →
      (∀ (q : P) (v : TangentSpace (𝓡 4) q) (w : E.Fiber q),
        ‖ASDAdjoint.FrobeniusEnd.toEnd _ (dt q (fun _ => v)) w‖ ≤
          c * S.weight q * Real.sqrt (g.tensor q v v) * ‖w‖) →
      ∃ (lim : Boundary K true → SU2Model ≃ₗᵢ[ℂ] SU2Model),
        (∀ w : SU2Model, Continuous (fun y => lim y w)) ∧
        ∀ (z : UnitS3 × Completion.PositiveTime) (hz : 1 < z.2.val)
          (hoff : ASDGeometry.openEndMap (d := disk) true z ∉ Set.range (Completion.surfaceMap disk)),
          let q := ASDGeometry.endPoint G true z hoff
          ∀ w : E.Fiber q,
            ‖ASDReference.endCoefficient E true q (u.map q w) -
                lim (ASDGeometry.endBoundaryPoint G true z hoff)
                  (ASDReference.endCoefficient E true q w)‖ ≤
              (c / S.delta true) * Real.exp (-S.delta true * z.2.val) *
                ‖ASDReference.endCoefficient E true q w‖ := by
  classical
  intro G E H
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro P F V b g O β u dt f hC hF c hc hB
  have hδ := hEnd.1.2.2.1 true trivial
  let U (y : Boundary K true) (r : ℝ) :=
    outer_framed_operator E (outer_point G y r) (u.map (outer_point G y r)).toContinuousLinearMap
  let vel (p : Boundary K true × ℝ) := mfderiv CModel (𝓡 4) (outerPoint G) p (0,1)
  let D (y : Boundary K true) (r : ℝ) :=
    outer_framed_operator E (outerPoint G (y,r))
      (ASDAdjoint.FrobeniusEnd.toEnd _ (dt (outerPoint G (y,r)) (fun _ => vel (y,r))))
  have hAct (y : Boundary K true) (r : ℝ) (w : E.Fiber (outer_point G y r)) :
      U y r (ASDReference.endCoefficient E true (outer_point G y r) w) =
        ASDReference.endCoefficient E true (outer_point G y r) (u.map (outer_point G y r) w) :=
    (outer_framed_value E u y r).2 w
  have hIso (y : Boundary K true) (r : ℝ) (_hr : 1 < r) (w : SU2Model) :
      ‖U y r w‖ = ‖w‖ := by
    obtain ⟨L,hL⟩ := outer_frame_isometry E y r
    have h := hAct y r (L.symm w)
    rw [← hL, L.apply_symm_apply, ← hL] at h
    rw [h, L.norm_map, actual_gauge_norm E u, L.symm.norm_map]
  have hCol := outer_gauge_column_c1_and_derivative S hGeom u dt hC hF
  have hRegular (p : Boundary K true × ℝ) (hp : 1 < p.2) (w : SU2Model) :
      ContMDiffAt CModel 𝓘(ℝ,SU2Model) 1 (fun s => U s.1 s.2 w) p :=
    (hCol p hp w).1
  have hCont (r : ℝ) (hr : 1 < r) (w : SU2Model) :
      Continuous (fun y => U y r w) := by
    rw [continuous_iff_continuousAt]
    intro y
    have h : Continuous (fun z : Boundary K true => (z,r)) :=
      continuous_id.prodMk continuous_const
    exact (hRegular (y,r) hr w).continuousAt.comp (x := y) h.continuousAt
  have hDeriv (y : Boundary K true) (r : ℝ) (hr : 1 < r) (w : SU2Model) :
      HasDerivAt (fun t => U y t w) (D y r w) r := by
    let p : Boundary K true × ℝ := (y,r)
    let η := fun s : Boundary K true × ℝ => U s.1 s.2 w
    have hBv : endBoundaryOperator S p (0,1) = 0 := by
      change Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) ((S.boundary true).val p.1 0) = 0
      rw [show (S.boundary true).val p.1 0 = 0 from map_zero ((S.boundary true).val p.1)]
      exact map_zero (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ))
    have hNative : D y r w = mvfderiv CModel η p (0,1) +
        endBoundaryOperator S p (0,1) (η p) - U y r (endBoundaryOperator S p (0,1) w) :=
      (hCol p hr w).2 (0,1)
    rw [hBv] at hNative
    simp only [ContinuousLinearMap.zero_apply,map_zero,add_zero,sub_zero] at hNative
    let f (t : ℝ) : Boundary K true × ℝ := (y,t)
    have hPath : HasMFDerivAt 𝓘(ℝ,ℝ) CModel f r
        ((0 : ℝ →L[ℝ] Model 3).prod (ContinuousLinearMap.id ℝ ℝ)) :=
      (hasMFDerivAt_const (I := 𝓘(ℝ,ℝ)) (I' := 𝓡 3) (x := r) y).prodMk
        (hasMFDerivAt_id (I := 𝓘(ℝ,ℝ)) r)
    have hh : MDifferentiableAt CModel 𝓘(ℝ,SU2Model) η (f r) :=
      (hRegular (f r) hr w).mdifferentiableAt (by simp)
    have hd : DifferentiableAt ℝ (fun t => U y t w) r :=
      (hh.comp r hPath.mdifferentiableAt).differentiableAt
    have h := mvfderiv_comp_apply r hh hPath.mdifferentiableAt (1 : ℝ)
    rw [mvfderiv_eq_fderiv,hPath.mfderiv] at h
    change deriv (fun t => U y t w) r = mvfderiv CModel η p (0,1) at h
    rw [hNative,← h]
    exact hd.hasDerivAt
  have hWeight (y : Boundary K true) (r : ℝ) (hr : 1 < r) :
      S.weight (outerPoint G (y,r)) = Real.exp (-S.delta true * r) := by
    have ht : (outer_parameter y r).2.val = r := positive_time_lift_value (zero_lt_one.trans hr)
    have h := hEnd.1.2.2.2 true (outer_parameter y r) (show 1 < (outer_parameter y r).2.val by rw [ht]; exact hr)
      (outer_parameter_off G y r)
    split at h
    · rw [ht] at h
      exact h
    · rename_i hf
      exact (hf trivial).elim
  have hD (y : Boundary K true) (r : ℝ) (hr : 1 < r) (w : SU2Model) :
      ‖D y r w‖ ≤ c * Real.exp (-S.delta true * r) * ‖w‖ := by
    let p : Boundary K true × ℝ := (y,r)
    have hMetric : g.tensor (outerPoint G p) (vel p) (vel p) = 1 := by
      have hv := outer_point_velocity_metric S hGeom p hr (0,1)
      exact hv.trans (by simp only [one_mul,patched_cone_zero_pair,add_zero])
    have hOp : ‖D y r‖ ≤ c * Real.exp (-S.delta true * r) := by
      apply outer_framed_operator_le E p _ _ (mul_nonneg hc (Real.exp_pos _).le)
      intro v
      have h := hB (outerPoint G p) (vel p) v
      rw [hMetric,Real.sqrt_one,mul_one] at h
      have hw : S.weight (outerPoint G p) = _ := hWeight y r hr
      rwa [hw] at h
    exact ((D y r).le_opNorm w).trans (mul_le_mul_of_nonneg_right hOp (norm_nonneg _))
  obtain ⟨lim,hLim,hErr⟩ := complete_incoming_frame U D hc hδ hCont hIso hDeriv hD
  refine ⟨lim,hLim,?_⟩
  have hLink (y : Boundary K true) (r : ℝ) (hr : 1 < r) :
      let q := outer_point G y r
      ∀ w : E.Fiber q,
        ‖ASDReference.endCoefficient E true q (u.map q w) -
            lim y (ASDReference.endCoefficient E true q w)‖ ≤
          (c / S.delta true) * Real.exp (-S.delta true * r) *
            ‖ASDReference.endCoefficient E true q w‖ := by
    intro q w
    have h := hErr y r hr (ASDReference.endCoefficient E true q w)
    rw [hAct] at h
    exact h
  intro z hz hoff
  let y := ASDGeometry.endBoundaryPoint G true z hoff
  have hzEq : outer_parameter y z.2.val = z :=
    Prod.ext rfl (Subtype.ext (positive_time_lift_value (zero_lt_one.trans hz)))
  have hqEq : outer_point G y z.2.val = ASDGeometry.endPoint G true z hoff := by
    apply Subtype.ext
    exact congrArg (ASDGeometry.openEndMap (d := disk) true) hzEq
  have hb := hLink y z.2.val hz
  dsimp only at hb
  rw [hqEq] at hb
  exact hb

/-- Genuine derivative and two independently normalized temporal limits for the very same intertwiners.
No boundary parallelism or same-weight summability is assumed or concluded here. -/
theorem the_same_intertwining_gauge_has_both_reducible_limits_and_its_corrected_derivative :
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
  ∀ (hGeom : S.GeometryConditions),
  S.EndWeightConditions (fun _ : Bool => True) →
  let m := S.order;
  let first : Fin (m+1) := ⟨1, by
    have hm : 4 ≤ S.order := hGeom.order_admissible
    omega⟩;
  let Tensor := ASDAdjoint.CovariantTensor E;
  let WW := ASDDomains.Sobolev E J S.atlas g μ Aref Dref;
  let PHigh := fun (x : WW 1 m) (xv : Tensor 1) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 m S.weight x xv;
  let PLow := fun (x : S.Configuration) (xv : Tensor 1) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (m-1) (fun _ => 1) x xv;
  let Gauge := S.Gauge;
  let gm := ASDWeightedGauge.gaugeMap E H S.atlas g μ Aref S.nativeEnd m;
  let inter := ASDWeightedGauge.Intertwines E H S.atlas g μ m J S.reference Dref S.nativeEnd (fun _ => 1);
  let RW := ASDWeightedGauge.WeakJets E m;
  let EndR := CovariantSobolev.Tensor (n := 4) (V := V) 1;
  let zeta := ASDWeightedGauge.gaugeTensor E;
  let abc := ASDWeightedGauge.endCoefficientBasis;
  let ad := ASDAdjoint.AdjointModel;
  let AdV := ASDAdjoint.Fiber E;
  let frameD := CovariantWeakSobolev.chartDomain (n := 4) F (V := V);
  let frameA := CovariantWeakSobolev.chartDomain (n := 4) ad (V := AdV);
  let go := fun (u : Gauge) (a : P) (l : Fin ASDWeightedGauge.endCoefficientDimension) =>
    CovariantWeakSobolev.tensorCoefficient F abc (zeta (gm u)) a Fin.elim0 l;
  let WJet := fun (u : Gauge) (T : RW) =>
    ASDWeightedGauge.WeakJetRealization E H g μ Aref S.nativeEnd m u.val.1 u.val.2 T;
  ∀ (X : Submodule ℝ (ASDDomains.JetSpace μ 1 m))
    (hX : (X : Set (ASDDomains.JetSpace μ 1 m)) =
      ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 1 m),
    let enc (x : X) : WW 1 m := ⟨x.val,by
      rw [← hX]
      exact x.property⟩;
    ∀ q₀ : P, ∃ (read : X → Tensor 1) (C : ℝ),
      0 < C ∧
      (∀ x, PHigh (enc x) (read x)) ∧
      (∀ x a (j : Fin 1 → Fin 4) (l : Fin ASDDomains.coefficientDimension),
        ContinuousOn (CovariantWeakSobolev.tensorCoefficient ad ASDDomains.coefficientBasis
          (read x) a j l) (frameA a)) ∧
      (∀ (x : X) (q : P) (v : Tan q) (w : E.Fiber q),
        ‖ASDAdjoint.AdjointFiber.toEnd _ (read x q (fun _ => v)) w‖ ≤
          C * S.weight q * ‖x‖ * Real.sqrt (g.tensor q v v) * ‖w‖) ∧
      ∀ (a0 : X) (aRef : Tensor 1),
        CovariantSobolev.SmoothTensor ad aRef → PHigh (enc a0) aRef →
        ∀ (readChart : X → Tensor 1) (incl : X → S.Configuration),
          (∀ x, PHigh (enc x) (readChart x)) →
          (∀ x, PLow (incl x) (aRef + readChart x)) →
          (∀ x, ∀ᵐ q ∂μ, read x q = readChart x q) ∧
          ∀ (x y : X) (u : Gauge), inter u (incl x) (incl y) →
            ∃ (T : RW) (dt : EndR),
              WJet u T ∧
              (∀ᵐ q ∂μ, dt q = T first q) ∧
              (∀ a l, ContDiffOn ℝ 1 (go u a l) (frameD a)) ∧
              (∀ (a : P) (z : Model 4), z ∈ frameD a →
                ∀ (i : Fin 4) (l : Fin ASDWeightedGauge.endCoefficientDimension),
                  fderiv ℝ (go u a l) z (EuclideanSpace.basisFun (Fin 4) ℝ i) =
                    CovariantWeakSobolev.weakPartialCoefficient F g S.nativeEnd.val abc
                      (zeta (gm u)) dt a i Fin.elim0 l z) ∧
              (∀ q : P, ∀ (v : Tan q) (w : E.Fiber q),
                ASDAdjoint.FrobeniusEnd.toEnd _ (dt q (fun _ => v)) w =
                  (gm u).map q
                    (ASDAdjoint.AdjointFiber.toEnd _ ((aRef+read x) q (fun _ => v)) w) -
                  ASDAdjoint.AdjointFiber.toEnd _ ((aRef+read y) q (fun _ => v)) ((gm u).map q w)) ∧
              (∀ q : P, ∀ (v : Tan q) (w : E.Fiber q),
                ‖ASDAdjoint.FrobeniusEnd.toEnd _ (dt q (fun _ => v)) w‖ ≤
                  C * S.weight q * (2 * ‖a0‖ + ‖x‖ + ‖y‖) * Real.sqrt (g.tensor q v v) * ‖w‖) ∧
              (∀ (q : P) (v : Tan q) (w : E.Fiber q),
                let covA := ASDAdjoint.FrobeniusEnd.toEnd _ (dt q (fun _ => v)) w +
                  ASDAdjoint.AdjointFiber.toEnd _ (aRef q (fun _ => v)) ((gm u).map q w) -
                  (gm u).map q (ASDAdjoint.AdjointFiber.toEnd _ (aRef q (fun _ => v)) w)
                covA = (gm u).map q (ASDAdjoint.AdjointFiber.toEnd _ (read x q (fun _ => v)) w) -
                    ASDAdjoint.AdjointFiber.toEnd _ (read y q (fun _ => v)) ((gm u).map q w) ∧
                ‖covA‖ ≤ C * S.weight q * (‖x‖ + ‖y‖) * Real.sqrt (g.tensor q v v) * ‖w‖) ∧
              let R := fun e : Bool => KnotHolonomy.Family.KnotComplement.Complement
                (ASDGeometry.endKnot (K := K) e)
              ∃ (lim : ∀ e : Bool, R e → SU2Model ≃ₗᵢ[ℂ] SU2Model),
                (∀ e (v : SU2Model), Continuous (fun y : R e => lim e y v)) ∧
                ∀ (e : Bool) (z : UnitS3 × Completion.PositiveTime) (hz : 1 < z.2.val)
                  (hoff : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
                  let q := ASDGeometry.endPoint G e z hoff
                  ∀ w : E.Fiber q,
                    ‖ASDReference.endCoefficient E e q ((gm u).map q w) -
                        lim e (ASDGeometry.endBoundaryPoint G e z hoff)
                          (ASDReference.endCoefficient E e q w)‖ ≤
                      (C / S.delta e) * (2 * ‖a0‖ + ‖x‖ + ‖y‖) *
                        Real.exp (-S.delta e * z.2.val) *
                        ‖ASDReference.endCoefficient E e q w‖ := by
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
  letI := G.ambientT2
  letI : BorelSpace P := ⟨rfl⟩

  intro E J g Aref Dref μ H
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro F V Tan hGeom hEnd m first Tensor WW PHigh PLow Gauge gm inter
    RW EndR zeta abc ad AdV frameD frameA go WJet X hX enc q₀
  obtain ⟨read,C,hC,hRead,hChart,hBound⟩ := both_high_read S hGeom hEnd X hX q₀
  refine ⟨read,C,hC,hRead,hChart,hBound,?_⟩
  intro a0 aRef haRef hRef readChart incl hReadChart hIncl
  let b := ASDDomains.coefficientBasis
  let Z (T : Tensor 1) := CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) T
  have hUnique (T U : Tensor 1) (he : Z T =ᵐ[μ] Z U) : ∀ᵐ q ∂μ, T q = U q := by
    filter_upwards [he] with q hq
    exact equal_tensor_of_native_readout ad g b T U q hq
  have hReadSame : ∀ x, ∀ᵐ q ∂μ, read x q = readChart x q :=
    fun x => hUnique _ _ ((hRead x).trans (hReadChart x).symm)
  have hRefChart (a : P) (j : Fin 1 → Fin 4) (l : Fin ASDDomains.coefficientDimension) :
      ContinuousOn (CovariantWeakSobolev.tensorCoefficient ad b aRef a j l) (frameA a) :=
    continuous_adjoint_coefficient_of_smooth E J aRef haRef a j l
  have hrefEq : read a0 = aRef :=
    pointwise_eq_of_continuous_adjoint_reads S hGeom _ _ (hChart a0) hRefChart
      (hUnique _ _ ((hRead a0).trans hRef.symm))
  have hFullChart (x : X) (a : P) (j : Fin 1 → Fin 4) (l : Fin ASDDomains.coefficientDimension) :
      ContinuousOn (CovariantWeakSobolev.tensorCoefficient ad b (aRef+read x) a j l) (frameA a) :=
    adjoint_coefficient_add_continuous E J aRef (read x) a j l (hRefChart a j l) (hChart x a j l)
  have hFullBound (x : X) (q : P) (v : Tan q) (w : E.Fiber q) :
      ‖ASDAdjoint.AdjointFiber.toEnd _ ((aRef+read x) q (fun _ => v)) w‖ ≤
        C * S.weight q * (‖a0‖ + ‖x‖) * Real.sqrt (g.tensor q v v) * ‖w‖ := by
    let I := ASDAdjoint.AdjointFiber.endInclusion (E.Fiber q)
    have he : ASDAdjoint.AdjointFiber.toEnd _ ((aRef+read x) q (fun _ => v)) w =
        ASDAdjoint.AdjointFiber.toEnd _ (read a0 q (fun _ => v)) w +
        ASDAdjoint.AdjointFiber.toEnd _ (read x q (fun _ => v)) w := by
      rw [← hrefEq]
      change I ((read a0 q + read x q) (fun _ => v)) w = I (read a0 q (fun _ => v)) w + I (read x q (fun _ => v)) w
      simp only [add_apply,map_add]
    rw [he]
    exact (norm_add_le _ _).trans ((add_le_add (hBound a0 q v w) (hBound x q v w)).trans_eq (by ring))
  refine ⟨hReadSame,?_⟩
  intro x y u hu
  obtain ⟨a₁,a₂,T,h₁,h₂,hJet,hm,hInter⟩ := hu
  have h1 : ∀ᵐ q ∂μ, a₁ q = (aRef+read x) q := by
    filter_upwards [hUnique _ _ (h₁.trans (hIncl x).symm),hReadSame x] with q hq hx
    rw [hq]
    change aRef q + readChart x q = aRef q + read x q
    rw [hx]
  have h2 : ∀ᵐ q ∂μ, a₂ q = (aRef+read y) q := by
    filter_upwards [hUnique _ _ (h₂.trans (hIncl y).symm),hReadSame y] with q hq hy
    rw [hq]
    change aRef q + readChart y q = aRef q + read y q
    rw [hy]
  let U := gm u
  let dt := intertwining_first_tensor E U (aRef+read x) (aRef+read y)
  have hPoint (q : P) (v : Tan q) (w : E.Fiber q) :
      ASDAdjoint.FrobeniusEnd.toEnd _ (dt q (fun _ => v)) w =
        U.map q (ASDAdjoint.AdjointFiber.toEnd _ ((aRef+read x) q (fun _ => v)) w) -
        ASDAdjoint.AdjointFiber.toEnd _ ((aRef+read y) q (fun _ => v)) (U.map q w) :=
    intertwining_first_tensor_apply E U _ _ q v w
  have hAE : ∀ᵐ q ∂μ, dt q = T first q := by
    filter_upwards [h1,h2,hInter hm] with q hx hy hq
    apply ContinuousMultilinearMap.ext
    intro vs
    have hv : vs = fun _ => vs 0 := by
      funext i
      rw [Subsingleton.elim i 0]
    rw [hv]
    apply (ASDAdjoint.FrobeniusEnd.operatorLinearEquiv (E.Fiber q)).injective
    ext w
    change ASDAdjoint.FrobeniusEnd.toEnd _ (dt q (fun _ => vs 0)) w =
      ASDAdjoint.FrobeniusEnd.toEnd _ (T first q (fun _ => vs 0)) w
    rw [hPoint]
    have h := hq (vs 0) w
    rw [hx,hy] at h
    exact (eq_sub_of_add_eq h).symm
  have hWeak : CovariantWeakSobolev.WeakCovariantDerivative F g S.nativeEnd.val abc (zeta U) (T first) := by
    let j : Fin m := ⟨0,hm⟩
    have h := hJet.2.1 j
    change CovariantWeakSobolev.WeakCovariantDerivative F g S.nativeEnd.val abc (T 0) (T first) at h
    rw [hJet.1] at h
    exact h
  have hDT := first_intertwining_coefficient_continuous E J H U _ _ (hFullChart x) (hFullChart y)
  obtain ⟨hC1,hFDeriv⟩ := regularity_of_same_first_end_tensor E H g μ hGeom.volume Aref S.nativeEnd
    U (T first) dt hWeak hAE hDT
  have hDTBound (q : P) (v : Tan q) (w : E.Fiber q) :
      ‖ASDAdjoint.FrobeniusEnd.toEnd _ (dt q (fun _ => v)) w‖ ≤
        C * S.weight q * (2 * ‖a0‖ + ‖x‖ + ‖y‖) * Real.sqrt (g.tensor q v v) * ‖w‖ := by
    rw [hPoint]
    calc
      _ ≤ ‖U.map q (ASDAdjoint.AdjointFiber.toEnd _ ((aRef+read x) q (fun _ => v)) w)‖ +
          ‖ASDAdjoint.AdjointFiber.toEnd _ ((aRef+read y) q (fun _ => v)) (U.map q w)‖ :=
        norm_sub_le _ _
      _ ≤ C * S.weight q * (‖a0‖ + ‖x‖) * Real.sqrt (g.tensor q v v) * ‖w‖ +
          C * S.weight q * (‖a0‖ + ‖y‖) * Real.sqrt (g.tensor q v v) * ‖w‖ := by
        rw [actual_gauge_norm E U]
        apply add_le_add (hFullBound x q v w)
        simpa only [actual_gauge_norm E U] using hFullBound y q v (U.map q w)
      _ = _ := by ring
  refine ⟨T,dt,hJet,hAE,hC1,hFDeriv,hPoint,hDTBound,?_,?_⟩
  · intro q v w covA
    let I := ASDAdjoint.AdjointFiber.endInclusion (E.Fiber q)
    have he (z : X) (s : E.Fiber q) :
        ASDAdjoint.AdjointFiber.toEnd _ ((aRef+read z) q (fun _ => v)) s =
          ASDAdjoint.AdjointFiber.toEnd _ (aRef q (fun _ => v)) s +
          ASDAdjoint.AdjointFiber.toEnd _ (read z q (fun _ => v)) s := by
      change I ((aRef q + read z q) (fun _ => v)) s =
        I (aRef q (fun _ => v)) s + I (read z q (fun _ => v)) s
      simp only [add_apply,map_add]
      rfl
    have hc : covA =
        U.map q (ASDAdjoint.AdjointFiber.toEnd _ (read x q (fun _ => v)) w) -
          ASDAdjoint.AdjointFiber.toEnd _ (read y q (fun _ => v)) (U.map q w) := by
      dsimp only [covA]
      rw [hPoint,he,he,map_add]
      abel
    refine ⟨hc,?_⟩
    rw [hc]
    refine (norm_sub_le _ _).trans ?_
    rw [actual_gauge_norm E U]
    have hb := hBound y q v (U.map q w)
    rw [actual_gauge_norm E U] at hb
    exact (add_le_add (hBound x q v w) hb).trans_eq (by ring)
  let L := 2 * ‖a0‖ + ‖x‖ + ‖y‖
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  obtain ⟨lin,hin,htin⟩ := reducible_incoming S hGeom hEnd U dt hC1 hFDeriv
    (C * L) (mul_nonneg hC.le hL) (fun q v w => (hDTBound q v w).trans_eq (by dsimp only [L]; ring))
  obtain ⟨lout,hout,htout⟩ := reducible_outgoing S hGeom hEnd U dt hC1 hFDeriv
    (C * L) (mul_nonneg hC.le hL) (fun q v w => (hDTBound q v w).trans_eq (by dsimp only [L]; ring))
  intro R
  let limits : ∀ e : Bool, R e → SU2Model ≃ₗᵢ[ℂ] SU2Model := fun e =>
    match e with
    | false => lin
    | true => lout
  refine ⟨limits,?_,?_⟩
  · intro e w
    cases e with
    | false => exact hin w
    | true => exact hout w
  · intro e
    cases e with
    | false =>
      intro z hz hoff q w
      exact (htin z hz hoff w).trans_eq (by dsimp only [L]; ring)
    | true =>
      intro z hz hoff q w
      exact (htout z hz hoff w).trans_eq (by dsimp only [L]; ring)

end KnotHolonomy.ProofExecution20261113.OriginalIntertwiningGaugeHasItsBothReducibleEndLimits
