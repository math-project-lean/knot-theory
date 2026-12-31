import KnotHolonomy.ProofExecution20261113.OriginalTheOriginalWeakGaugeComposesAndInvertsAnyPairOfArrowsSimultaneously
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import KnotHolonomy.ProofExecution20261113.OriginalTheActualWeakGaugeGraphExtractsTheSameArrowForEveryConvergingPair

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 90000000

open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.ProofExecution20261113 Module
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open TopologicalSpace
open KnotHolonomy.ProofExecution20261113.OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
open KnotHolonomy.ProofExecution20261113.OriginalTheActualWeakGaugeGraphExtractsTheSameArrowForEveryConvergingPair
open KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActionEndJetLimits
  (same_adjoint_end_measured_slots same_core_end_action_converges)
open private measured_tensor_readout_injective common_three_l2_pointwise_subsequence measured_limit from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActionEndJetLimits
open private smooth_native_displacement_has_actual_orbifold_lift
  smooth_gauge_first_tensor_is_literal_native_connection from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActsOnOriginalConnections

open OriginalTheOriginalWeakGaugeComposesAndInvertsAnyPairOfArrowsSimultaneously

namespace KnotHolonomy.ProofExecution20261113.OriginalOneSmoothBaseOrbitControlsEveryHighReturn

universe u v

private theorem from_dense_sequences.{w} {A : Type u} {B : Type v} {D : Type w}
    [PseudoMetricSpace A] [PseudoMetricSpace B]
    (i : D → A) (f : A → B)
    (hd : ∀ x : A, ∃ z : ℕ → D, Tendsto (i ∘ z) atTop (𝓝 x))
    (hl : ∀ (x : A) (z : ℕ → D), Tendsto (i ∘ z) atTop (𝓝 x) →
      Tendsto (fun n => f (i (z n))) atTop (𝓝 (f x))) :
    Continuous f := by
  classical
  apply continuous_iff_seqContinuous.mpr
  intro a x ha
  let ε : ℕ → ℝ := fun n => 1 / ((n:ℝ) + 1)
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have pos (n : ℕ) : 0 < ε n := by unfold ε; positivity
  have near (n : ℕ) : ∃ d : D, dist (a n) (i d) < ε n ∧ dist (f (i d)) (f (a n)) < ε n := by
    obtain ⟨z,hz⟩ := hd (a n)
    have h1 := (Metric.tendsto_nhds.mp hz) (ε n) (pos n)
    have h2 := (Metric.tendsto_nhds.mp (hl (a n) z hz)) (ε n) (pos n)
    obtain ⟨m,hm,hm'⟩ := (h1.and h2).exists
    exact ⟨z m,(dist_comm _ _).trans_lt hm,hm'⟩
  choose z hz using near
  have hi : Tendsto (i ∘ z) atTop (𝓝 x) := ha.congr_dist
    (squeeze_zero (fun _ => dist_nonneg) (fun n => (hz n).1.le) hε)
  exact (hl x z hi).congr_dist
    (squeeze_zero (fun _ => dist_nonneg) (fun n => (hz n).2.le) hε)

section

variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk ν omega)

/-- Starting the measured end calculation from *prescribed* smooth sequences
is justified by the full input quantifiers of same_core_end_action_converges. -/
private theorem prescribed_smooth_action (hGeom : S.GeometryConditions) (hM : Measured S)
    (hDom : S.OriginalDomainGaugeAdmissionOutput)
    (act : S.Gauge → S.Configuration → S.Configuration)
    (hAct : ∀ u a b, weakArrow S u a b ↔ act u a = b)
    (u : S.Gauge) (a : S.Configuration)
    (un : ℕ → ArrowCore S) (an : ℕ → ConnCore S)
    (hu : Tendsto (arrowRead S ∘ un) atTop (𝓝 u.val))
    (hAn : Tendsto (connRead S ∘ an) atTop (𝓝 a.val)) :
    Tendsto (fun n => act (arrowCorePoint S (un n)) (connCorePoint S (an n)))
      atTop (𝓝 (act u a)) ∧
    ∀ n, ∃ b : ConnCore S, coreArrow S (un n) (an n) b ∧
      act (arrowCorePoint S (un n)) (connCorePoint S (an n)) = connCorePoint S b := by
  classical
  let G := S.completion
  let P := ASDGeometry.Complement G
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let E := S.bundle
  let J := S.adjoint
  let H := S.endGeometry
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  let _ := H.fiberBundle
  let _ := H.vectorBundle
  let _ := H.smoothBundle
  let _ : ∀ q : P, NormedAddCommGroup (E.Fiber q) := FramedSU2Bundle.normedFiber E
  let _ : ∀ q : P, InnerProductSpace ℂ (E.Fiber q) := FramedSU2Bundle.hermitianFiber E
  let _ : ∀ q : P, NormedSpace ℝ (E.Fiber q) := FramedSU2Bundle.realNormedFiber E
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (E.Fiber q) := FramedSU2Bundle.scalarTower E
  let _ : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) := ASDAdjoint.fiberFiniteDimensional E
  let _ : ∀ q : P, CompleteSpace (E.Fiber q) := ASDAdjoint.fiberCompleteSpace E
  let _ : MeasurableSpace P := borel P
  let g := S.metricData.metric
  let μ := S.measure
  let Aref := S.reference.val.val
  let Dref := S.nativeAdjoint
  let DE := S.nativeEnd
  let m := S.order
  let CCore := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 1 (m-1)
  let CGraph := ASDDomains.jetMap E J S.atlas g μ Aref Dref 1 (m-1)
  let Ad := ASDAdjoint.AdjointModel
  let AB := ASDDomains.coefficientBasis
  let AT := ASDAdjoint.CovariantTensor E 1
  let k := m - 1
  let ARead (T : AT) (i : ℕ) := CovariantSobolev.weightedJet Ad g Dref.val AB (fun _ => 1) T i
  have hTan := fun q : P => (hM.1 q).2.2.2
  have hEnd := hM.2
  obtain ⟨t,ht,htLim,hFormula⟩ := same_core_end_action_converges S hGeom hTan hEnd
    (fun a => (hM.1 a).1) u un hu a an hAn
  choose bn hbSmooth hbOrb hbValue using fun n =>
    smooth_native_displacement_has_actual_orbifold_lift S hGeom (un n).val (un n).property.2.1
      (un n).property.1 (an n).val.val (t n) (an n).property (ht n) (hFormula n)
  have hL : ∀ i, i < m → measured_limit μ 2 (fun n => ARead (bn n) i) := by
    intro i hi
    dsimp only [ARead]
    apply (same_adjoint_end_measured_slots S hTan hEnd (fun a => (hM.1 a).1) 1 bn hbSmooth i).mp
    have hEq : (fun n => CovariantSobolev.weightedJet ASDWeightedGauge.EndModel g DE.val
      ASDWeightedGauge.endCoefficientBasis (fun _ => 1)
      (fun q => ((ASDAdjoint.adjointSubmodule (E.Fiber q)).subtypeL).compContinuousMultilinearMap (bn n q)) i) =
      (fun n => CovariantSobolev.weightedJet ASDWeightedGauge.EndModel g DE.val
        ASDWeightedGauge.endCoefficientBasis (fun _ => 1) (t n) i) := by
      funext n
      rw [← hbValue n]
    rw [hEq]
    exact htLim i hi
  have hm : 0 < m := lt_of_lt_of_le (by decide : 0 < 4) hGeom.order_admissible
  have hBound (i : Fin (k+1)) : i.val < m := by
    have hi := i.isLt
    dsimp only [k] at hi
    omega
  choose L Llim hLim hRead using fun i : Fin (k+1) => hL i.val (hBound i)
  have hBMem (n : ℕ) (i : Fin (k+1)) : MemLp (ARead (bn n) i.val) 2 μ :=
    MemLp.ae_eq (hRead i n) (Lp.memLp (L i n))
  let bc (n : ℕ) : CCore := ⟨⟨bn n,hbSmooth n,hBMem n⟩,hbOrb n⟩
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
  have hPoint : ∀ n, coreArrow S (un n) (an n) (bc n) := by
    intro n
    change ∀ (q : P) (v : TangentSpace (𝓡 4) q) (s : E.Fiber q),
      let w := (un n).val
      let X := ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E w)
      let Y := EndHigherCovariantJets.endFirstTensor E H g DE.val X (un n).property.2.1
      ASDAdjoint.FrobeniusEnd.toEnd _ (Y q (fun _ => v)) s +
        ASDAdjoint.AdjointFiber.toEnd _ (bn n q (fun _ => v)) (w.map q s) =
          w.map q (ASDAdjoint.AdjointFiber.toEnd _ ((an n).val.val q (fun _ => v)) s)
    intro q v s w X D
    rw [show D q (fun _ => v) = _ from smooth_gauge_first_tensor_is_literal_native_connection
      S (un n).val (un n).property.2.1 q v]
    have h := hFormula n q v (w.map q s)
    dsimp only at h
    have hArg : ((un n).val.map q).symm (w.map q s) = s :=
      (w.map q).symm_apply_apply s
    rw [hArg] at h
    have hValue : ASDAdjoint.AdjointFiber.toEnd _ (bn n q (fun _ => v)) (w.map q s) =
        ASDAdjoint.FrobeniusEnd.toEnd _ (t n q (fun _ => v)) (w.map q s) := by
      rw [hbValue n]
      rfl
    rw [hValue,h]
    abel
  have hJoint : jointLimit S u a B := ⟨un,an,bc,hPoint,hu,hAn,hB⟩
  have hBack := jointLimit_intertwines S hGeom hDom u a B hJoint
  have he (n : ℕ) : act (arrowCorePoint S (un n)) (connCorePoint S (an n)) =
      connCorePoint S (bc n) := by
    apply (hAct _ _ _).mp
    apply jointLimit_intertwines S hGeom hDom
    exact ⟨fun _ => un n,fun _ => an n,fun _ => bc n,fun _ => hPoint n,
      tendsto_const_nhds,tendsto_const_nhds,tendsto_const_nhds⟩
  rw [(hAct _ _ _).mp hBack]
  have ht' : Tendsto (fun n => connCorePoint S (bc n)) atTop (𝓝 B) :=
    tendsto_subtype_rng.mpr hB
  exact ⟨ht'.congr (fun n => (he n).symm),fun n => ⟨bc n,hPoint n,he n⟩⟩

/-- This is joint continuity in the original gauge topology: no uniform
zeroth-order convergence on the infinite ends is imposed. -/
private theorem the_actual_weak_action_is_jointly_continuous_in_both_inputs
    (hGeom : S.GeometryConditions) (hM : Measured S) :
    ∃ act : S.Gauge → S.Configuration → S.Configuration,
      (∀ u a b, weakArrow S u a b ↔ act u a = b) ∧
      Continuous (fun p : S.Gauge × S.Configuration => act p.1 p.2) ∧
      ∀ (k : ArrowCore S) (a : ConnCore S), ∃ b : ConnCore S,
        coreArrow S k a b ∧ act (arrowCorePoint S k) (connCorePoint S a) = connCorePoint S b := by
  classical
  obtain ⟨hDom,hmet,_,_⟩ :=
    the_actual_weak_gauge_graph_extracts_the_same_arrow_for_every_converging_pair S hGeom hM
  let _ : PseudoMetrizableSpace (ASDWeightedGauge.ContinuousGauge S.bundle) := hmet
  let _ : PseudoMetricSpace (ASDWeightedGauge.ContinuousGauge S.bundle) :=
    pseudoMetrizableSpacePseudoMetric (ASDWeightedGauge.ContinuousGauge S.bundle)
  choose act hact using fun u a => (hDom.gauge_action hGeom.order_admissible u a).exists
  have hAct (u : S.Gauge) (a b : S.Configuration) : weakArrow S u a b ↔ act u a = b :=
    ⟨fun h => (hDom.gauge_action hGeom.order_admissible u a).unique (hact u a) h,
      fun h => by rw [← h]; exact hact u a⟩
  have hp := prescribed_smooth_action S hGeom hM hDom act hAct
  refine ⟨act,hAct,?_,fun k a => (hp (arrowCorePoint S k) (connCorePoint S a)
    (fun _ => k) (fun _ => a) tendsto_const_nhds tendsto_const_nhds).2 0⟩
  let i := fun p : ArrowCore S × ConnCore S => (arrowCorePoint S p.1,connCorePoint S p.2)
  apply from_dense_sequences i
  · rintro ⟨u,a⟩
    obtain ⟨un,hu⟩ := EndGaugeClosureSequences.gaugeJetSet_sequence S.bundle S.endGeometry
      S.atlas S.metricData.metric S.measure S.reference.val.val S.nativeEnd S.order u
    have ha : a.val ∈ closure (range (connRead S)) := a.property
    obtain ⟨x,hx,hxLim⟩ := mem_closure_iff_seq_limit.mp ha
    choose an han using hx
    have hAn : Tendsto (connRead S ∘ an) atTop (𝓝 a.val) :=
      hxLim.congr (fun n => (han n).symm)
    have h1 : Tendsto (arrowCorePoint S ∘ un) atTop (𝓝 u) := tendsto_subtype_rng.mpr hu
    have h2 : Tendsto (connCorePoint S ∘ an) atTop (𝓝 a) := tendsto_subtype_rng.mpr hAn
    exact ⟨fun n => (un n,an n),h1.prodMk_nhds h2⟩
  · rintro ⟨u,a⟩ z hz
    exact (hp u a
      (fun n => (z n).1) (fun n => (z n).2)
      (tendsto_subtype_rng.mp hz.fst_nhds) (tendsto_subtype_rng.mp hz.snd_nhds)).1

end

private theorem recover_cauchy.{w} {X : Type v} {A : Type w} [PseudoMetricSpace A]
    (incl : X → A) (E : A → A → Prop)
    (h : ∀ x y, E (incl x) y → y ∈ closure {z | ∃ t, E (incl x) (incl t) ∧ incl t = z})
    (x : ℕ → X) (y : ℕ → A)
    (he : ∀ n, E (incl (x n)) (y n)) (hy : CauchySeq y) :
    ∃ s : ℕ → X, (∀ n, E (incl (x n)) (incl (s n))) ∧
      (∀ n, dist (y n) (incl (s n)) < 1 / ((n:ℝ)+1)) ∧ CauchySeq (incl ∘ s) := by
  classical
  let ε := fun n : ℕ => 1 / ((n:ℝ)+1)
  have near (n : ℕ) : ∃ t, E (incl (x n)) (incl t) ∧ dist (y n) (incl t) < ε n := by
    obtain ⟨z,⟨t,ht,rfl⟩,hd⟩ := Metric.mem_closure_iff.mp (h (x n) (y n) (he n))
      (ε n) (by unfold ε; positivity)
    exact ⟨t,ht,hd⟩
  choose s hs hd using near
  refine ⟨s,hs,hd,Metric.cauchySeq_iff.mpr ?_⟩
  intro r hr
  have heps : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨N,hN⟩ := eventually_atTop.1 (heps.eventually
    (gt_mem_nhds (show (0:ℝ) < r / 3 by positivity)))
  obtain ⟨M,hM⟩ := Metric.cauchySeq_iff.mp hy (r/3) (by positivity)
  refine ⟨max M N,?_⟩
  intro i hi j hj
  have hi₀ : dist (incl (s i)) (y i) < r/3 := by
    rw [dist_comm]
    exact lt_trans (hd i) (hN _ (le_trans (le_max_right _ _) hi))
  have hj₀ := lt_trans (hd j) (hN _ (le_trans (le_max_right _ _) hj))
  have hij := hM i (le_trans (le_max_left _ _) hi) j (le_trans (le_max_left _ _) hj)
  change dist (incl (s i)) (incl (s j)) < r
  exact lt_of_le_of_lt (dist_triangle _ (y i) _) (by
    linarith [dist_triangle (y i) (y j) (incl (s j))])

/-- Density on *one* selected smooth orbit is exactly the density needed at
every high starting point. An extracted limiting gauge at o may differ from
the prescribed one: its residual stabilizer is an exact high map. -/
private theorem approximating_only_the_smooth_base_orbit_recovers_every_cauchy_sequence :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    S.GeometryConditions → Measured S →
    ∀ act : S.Gauge → S.Configuration → S.Configuration,
    (∀ u a b, weakArrow S u a b ↔ act u a = b) →
    Continuous (fun p : S.Gauge × S.Configuration => act p.1 p.2) →
    ∀ (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
      (incl : X → S.Configuration) (U : S.Gauge → X ≃L[ℝ] X),
    (∀ u x y, weakArrow S u (incl x) (incl y) →
      ∀ t, weakArrow S u (incl (x+t)) (incl (y+U u t))) →
    let O := fun x : X => {z : S.Configuration | ∃ t,
      S.Equivalent (incl x) (incl t) ∧ incl t = z}
    ∀ o : X,
    ((∀ k : ArrowCore S, act (arrowCorePoint S k) (incl o) ∈ closure (O o)) ↔
      ∀ x y, S.Equivalent (incl x) y → y ∈ closure (O x)) ∧
    ((∀ k : ArrowCore S, act (arrowCorePoint S k) (incl o) ∈ closure (O o)) →
      ∀ (x : ℕ → X) (y : ℕ → S.Configuration),
        (∀ n, S.Equivalent (incl (x n)) (y n)) → CauchySeq y →
        ∃ s : ℕ → X, (∀ n, S.Equivalent (incl (x n)) (incl (s n))) ∧
          (∀ n, dist (y n) (incl (s n)) < 1 / ((n:ℝ)+1)) ∧ CauchySeq (incl ∘ s)) := by
  classical
  intro K disk ν omega S hG hM act hact hc X _ _ incl U hstep O o
  obtain ⟨hDom,_,_,extract⟩ :=
    the_actual_weak_gauge_graph_extracts_the_same_arrow_for_every_converging_pair S hG hM
  obtain ⟨_,_,inv,mul,_⟩ :=
    the_original_weak_gauge_composes_and_inverts_any_pair_of_arrows_simultaneously
      S hG (fun p => (hM.1 p).2.2.2) hDom
  have hgraph (w : S.Gauge) (z : S.Configuration) : weakArrow S w z (act w z) :=
    (hact _ _ _).mpr rfl
  have ha (z : S.Configuration) : Continuous (fun w : S.Gauge => act w z) :=
    hc.comp (continuous_id.prodMk continuous_const)
  have move (w : S.Gauge) (b : X) (h : weakArrow S w (incl o) (incl b)) (x : X) :
      weakArrow S w (incl x) (incl (b + U w (x-o))) := by
    have hd := hstep w o b h (x-o)
    rw [add_comm o (x-o),sub_add_cancel] at hd
    exact hd
  have all (hd : ∀ k : ArrowCore S, act (arrowCorePoint S k) (incl o) ∈ closure (O o))
      (x : X) (y : S.Configuration) (he : S.Equivalent (incl x) y) : y ∈ closure (O x) := by
    obtain ⟨w,hw⟩ := he
    let b := act w (incl o)
    have hb : b ∈ closure (O o) := by
      obtain ⟨k,hk⟩ := EndGaugeClosureSequences.gaugeJetSet_sequence S.bundle S.endGeometry
        S.atlas S.metricData.metric S.measure S.reference.val.val S.nativeEnd S.order w
      have hw' : Tendsto (arrowCorePoint S ∘ k) atTop (𝓝 w) := tendsto_subtype_rng.mpr hk
      exact isClosed_closure.mem_of_tendsto (((ha (incl o)).tendsto w).comp hw')
        (Eventually.of_forall fun n => hd (k n))
    obtain ⟨z,hz,hb'⟩ := mem_closure_iff_seq_limit.mp hb
    have hdata (n : ℕ) : ∃ (t : X) (u : S.Gauge),
        weakArrow S u (incl o) (incl t) ∧ incl t = z n := by
      obtain ⟨t,⟨u,hu⟩,ht⟩ := hz n
      exact ⟨t,u,hu,ht⟩
    choose t un hu ht using hdata
    have hl : Tendsto (incl ∘ t) atTop (𝓝 b) := hb'.congr (fun n => (ht n).symm)
    obtain ⟨φ,_,u,hu',hbase,_⟩ :=
      extract un (fun _ => incl o) (incl ∘ t) (incl o) b hu tendsto_const_nhds hl
    obtain ⟨ui,_,hi⟩ := inv u
    obtain ⟨v,_,hv⟩ := mul w ui
    have hfix := hv _ _ _ (hgraph w (incl o)) (hi _ _ hbase)
    let d := o + U v (x-o)
    have hvx : weakArrow S v (incl x) (incl d) := move _ _ hfix x
    have hii : act ui y = incl d := by
      have h := hv _ _ _ hw (hgraph ui y)
      exact (hDom.gauge_action hG.order_admissible v (incl x)).unique h hvx
    have htgt : act u (incl d) = y := by
      have h := hi _ _ (hgraph u (incl d))
      have back : weakArrow S ui y (incl d) := (hact _ _ _).mpr hii
      obtain ⟨uii,_,hii'⟩ := inv ui
      exact (hDom.gauge_action hG.order_admissible uii (incl d)).unique
        (hii' _ _ h) (hii' _ _ back)
    have hconv : Tendsto (fun n => act (un (φ n)) (incl d)) atTop (𝓝 y) := by
      rw [← htgt]
      exact ((ha _).tendsto u).comp hu'
    refine isClosed_closure.mem_of_tendsto hconv (Eventually.of_forall fun n => subset_closure ?_)
    have h := move _ _ (hu (φ n)) d
    have hcor := (hact _ _ _).mp h
    obtain ⟨a,_,hm⟩ := mul v (un (φ n))
    exact ⟨t (φ n) + U (un (φ n)) (d-o),⟨a,hm _ _ _ hvx h⟩,hcor.symm⟩
  refine ⟨⟨all,?_⟩,fun hd => recover_cauchy incl S.Equivalent (all hd)⟩
  intro h k
  exact h o _ ⟨arrowCorePoint S k,hgraph _ _⟩

theorem continuous_action_and_one_base_orbit :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    S.GeometryConditions → Measured S →
    ∃ act : S.Gauge → S.Configuration → S.Configuration,
    (∀ u a b, weakArrow S u a b ↔ act u a = b) ∧
    Continuous (fun p : S.Gauge × S.Configuration => act p.1 p.2) ∧
      (∀ (k : ArrowCore S) (a : ConnCore S), ∃ b : ConnCore S,
        coreArrow S k a b ∧ act (arrowCorePoint S k) (connCorePoint S a) = connCorePoint S b) ∧
    ∀ (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
      (incl : X → S.Configuration) (U : S.Gauge → X ≃L[ℝ] X),
    (∀ u x y, weakArrow S u (incl x) (incl y) →
      ∀ t, weakArrow S u (incl (x+t)) (incl (y+U u t))) →
    let O := fun x : X => {z : S.Configuration | ∃ t,
      S.Equivalent (incl x) (incl t) ∧ incl t = z}
    ∀ o : X,
    ((∀ k : ArrowCore S, act (arrowCorePoint S k) (incl o) ∈ closure (O o)) ↔
      ∀ x y, S.Equivalent (incl x) y → y ∈ closure (O x)) ∧
    ((∀ k : ArrowCore S, act (arrowCorePoint S k) (incl o) ∈ closure (O o)) →
      ∀ (x : ℕ → X) (y : ℕ → S.Configuration),
        (∀ n, S.Equivalent (incl (x n)) (y n)) → CauchySeq y →
        ∃ s : ℕ → X, (∀ n, S.Equivalent (incl (x n)) (incl (s n))) ∧
          (∀ n, dist (y n) (incl (s n)) < 1 / ((n:ℝ)+1)) ∧ CauchySeq (incl ∘ s)) := by
  intro K disk ν omega S hG hM
  obtain ⟨act,ha,hc,hcore⟩ :=
    the_actual_weak_action_is_jointly_continuous_in_both_inputs S hG hM
  exact ⟨act,ha,hc,hcore,
    approximating_only_the_smooth_base_orbit_recovers_every_cauchy_sequence
      S hG hM act ha hc⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    S.GeometryConditions → Measured S →
    ∃ act : S.Gauge → S.Configuration → S.Configuration,
    (∀ u a b, weakArrow S u a b ↔ act u a = b) ∧
    Continuous (fun p : S.Gauge × S.Configuration => act p.1 p.2) ∧
      (∀ (k : ArrowCore S) (a : ConnCore S), ∃ b : ConnCore S,
        coreArrow S k a b ∧ act (arrowCorePoint S k) (connCorePoint S a) = connCorePoint S b) ∧
    ∀ (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
      (incl : X → S.Configuration) (U : S.Gauge → X ≃L[ℝ] X),
    (∀ u x y, weakArrow S u (incl x) (incl y) →
      ∀ t, weakArrow S u (incl (x+t)) (incl (y+U u t))) →
    let O := fun x : X => {z : S.Configuration | ∃ t,
      S.Equivalent (incl x) (incl t) ∧ incl t = z}
    ∀ o : X,
    ((∀ k : ArrowCore S, act (arrowCorePoint S k) (incl o) ∈ closure (O o)) ↔
      ∀ x y, S.Equivalent (incl x) y → y ∈ closure (O x)) ∧
    ((∀ k : ArrowCore S, act (arrowCorePoint S k) (incl o) ∈ closure (O o)) →
      ∀ (x : ℕ → X) (y : ℕ → S.Configuration),
        (∀ n, S.Equivalent (incl (x n)) (y n)) → CauchySeq y →
        ∃ s : ℕ → X, (∀ n, S.Equivalent (incl (x n)) (incl (s n))) ∧
          (∀ n, dist (y n) (incl (s n)) < 1 / ((n:ℝ)+1)) ∧ CauchySeq (incl ∘ s)) := continuous_action_and_one_base_orbit.{u,v}

end KnotHolonomy.ProofExecution20261113.OriginalOneSmoothBaseOrbitControlsEveryHighReturn
