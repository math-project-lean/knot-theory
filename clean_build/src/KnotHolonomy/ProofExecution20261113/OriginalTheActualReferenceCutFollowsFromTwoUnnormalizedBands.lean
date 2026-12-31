import Mathlib.Topology.Instances.RealVectorSpace
import KnotHolonomy.ProofExecution20261113.OriginalOneSmoothBaseOrbitControlsEveryHighReturn
import KnotHolonomy.ProofExecution20261113.OriginalOrderedProductsRecoverTheFourthJetWithFiveOddPowers
import KnotHolonomy.ProofExecution20261113.OriginalTheFiveOddProductsRecoverAllFourGaugeJetLimits
import KnotHolonomy.ProofExecution20261113.OriginalOneSmoothReferenceCutGivesActualCauchyRelabelling
import KnotHolonomy.ProofExecution20261113.OriginalASDEndRetractionGivesItsActualSmoothGauge
import KnotHolonomy.ProofExecution20261113.OriginalASDUniformPhysicalGaugesAndGlobalJetsGiveTheirGraph
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms
import KnotHolonomy.ProofExecution20261113.OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActsOnOriginalConnections

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 32768
set_option synthInstance.maxHeartbeats 6700000
set_option maxHeartbeats 1510000000

open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.ProofExecution20261113 Module
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 8100

open private Section0 Smooth0 R Limits from
  KnotHolonomy.ProofExecution20261113.OriginalOrderedProductsRecoverTheFourthJetWithFiveOddPowers
open private gauge from
  KnotHolonomy.ProofExecution20261113.OriginalTheFiveOddProductsRecoverAllFourGaugeJetLimits
open private measured_limit bounded_limit from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActionEndJetLimits
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
open OriginalTheActualWeakGaugeGraphExtractsTheSameArrowForEveryConvergingPair
open ASDWeightedGauge
open KnotHolonomy.Dots.Development.GaugeGeometry
open private CompactDisplacement CompactDerivative SmoothReferenceCut
  the_same_zero_link_has_compact_output_iff_its_derivative_has_compact_support from
  KnotHolonomy.ProofExecution20261113.OriginalOneSmoothReferenceCutGivesActualCauchyRelabelling

open private gauge_zero_tensor_gives_smooth_end_section
  smooth_gauge_first_tensor_is_literal_native_connection from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActsOnOriginalConnections
open private norm_in_unitary_frame from
  KnotHolonomy.ProofExecution20261113.OriginalASDUniformPhysicalGaugesAndGlobalJetsGiveTheirGraph
open private originalGauge_read_is_SU2 from
  KnotHolonomy.ProofExecution20261113.OriginalASDLocalNormalizedGaugesConvergeInTheirGlobalJetGraph
open private project project_formula actual_su2_is_fixed from
  KnotHolonomy.ProofExecution20261113.OriginalASDEndFrobeniusHasItsSmoothEquivariantSU2Retraction
open private actual_off_axis_source_dense_in_uniformizing_source from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms
open private originalDeckUnitaryAction_hasLiteralEquivalence from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeightedCore
open OriginalTheFiveOddProductsRecoverAllFourGaugeJetLimits

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualReferenceCutFollowsFromTwoUnnormalizedBands

universe u

section

variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk ν omega)

/-- Keep the original two compact-open factors. No equicontinuity estimate
at infinity or compactness of the whole fiber is used. -/
private theorem compact_open {k : ArrowCore S} (u : ℕ → ArrowCore S)
    (h : ∀ Q : Set (ASDGeometry.Complement S.completion), IsCompact Q →
      ∀ᶠ n in atTop, ∀ p ∈ Q, (u n).val.map p = k.val.map p) :
    Tendsto (fun n => (arrowRead S (u n)).1) atTop (𝓝 (arrowRead S k).1) := by
  let E := S.bundle
  let T := OriginalTotal E
  have pr : Continuous (fun z : T => z.proj) := FiberBundle.continuous_proj SU2Model E.Fiber
  have hi : _root_.Topology.IsInducing (fun x : ContinuousGauge E =>
      (ContinuousGauge.forward E x,ContinuousGauge.backward E x)) := ⟨rfl⟩
  apply hi.tendsto_nhds_iff.mpr
  change Tendsto (fun n => (ContinuousGauge.forward E (arrowRead S (u n)).1,
      ContinuousGauge.backward E (arrowRead S (u n)).1)) atTop
    (𝓝 (ContinuousGauge.forward E (arrowRead S k).1, ContinuousGauge.backward E (arrowRead S k).1))
  apply Filter.Tendsto.prodMk_nhds
  · rw [ContinuousMap.tendsto_nhds_compactOpen]
    intro Q hQ U _ hU
    filter_upwards [h _ (hQ.image pr)] with n hn z hz
    have e := hn z.proj ⟨z,hz,rfl⟩
    change (⟨z.proj,(u n).val.map z.proj z.snd⟩ : T) ∈ U
    rw [e]
    exact hU hz
  · rw [ContinuousMap.tendsto_nhds_compactOpen]
    intro Q hQ U _ hU
    filter_upwards [h _ (hQ.image pr)] with n hn z hz
    have e := hn z.proj ⟨z,hz,rfl⟩
    change (⟨z.proj,((u n).val.map z.proj).symm z.snd⟩ : T) ∈ U
    rw [e]
    exact hU hz

/-- Convergence of some positive jet readings suffices. The original
faithfulness statement identifies their complete product with the prescribed
gauge without computing any of the individual limiting derivatives. -/
private theorem recovered_gauge (hG : S.GeometryConditions) (hM : Measured S)
    (hk : S.order = 4) (k : ArrowCore S) (u : ℕ → ASDConfiguration.SmoothGauge S.bundle)
    (ho : ∀ n, OrbifoldSmoothGauge S.bundle S.atlas (u n))
    (hc : ∀ Q : Set (ASDGeometry.Complement S.completion), IsCompact Q →
      ∀ᶠ n in atTop, ∀ p ∈ Q, (u n).map p = k.val.map p)
    (hs : ∀ n, Smooth0 S (gauge S (u n))) :
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    (∀ j, 0 < j → j ≤ 4 → measured_limit S.measure 2 (fun n => R S (gauge S (u n)) j)) →
    ∃ w : ℕ → ArrowCore S, (∀ n, (w n).val = u n) ∧
      Tendsto (arrowCorePoint S ∘ w) atTop (𝓝 (arrowCorePoint S k)) := by
  classical
  let _ : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro hpos
  have h (i : Fin S.order) := hpos (i.val+1) (by omega) (by omega)
  choose v L hv hr using h
  have hm (n : ℕ) (i : Fin S.order) : MemLp (R S (gauge S (u n)) (i.val+1)) 2 S.measure :=
    MemLp.ae_eq (hr i n) (Lp.memLp (v i n))
  let w : ℕ → ArrowCore S := fun n => ⟨u n,ho n,hs n,hm n⟩
  let b : PositiveJetSpace S.measure S.order := WithLp.toLp 2 L
  have ht : Tendsto (fun n => (arrowRead S (w n)).2) atTop (𝓝 b) := by
    apply (PiLp.continuous_toLp 2 _ |>.tendsto _).comp
    apply tendsto_pi_nhds.mpr
    intro i
    refine (hv i).congr (fun n => Lp.ext ?_)
    exact (hr i n).trans (hm n i).coeFn_toLp.symm
  have hfull : Tendsto (arrowRead S ∘ w) atTop (𝓝 ((arrowRead S k).1,b)) :=
    (compact_open S (k := k) w hc).prodMk_nhds ht
  let z : S.Gauge := ⟨((arrowRead S k).1,b),isClosed_closure.mem_of_tendsto hfull
    (Eventually.of_forall fun n => subset_closure (mem_range_self (w n)))⟩
  obtain ⟨_,_,_,_,_,_,_,_,hFaith⟩ :=
    OriginalASDActualGaugeGroupFromItsPositiveEndJets.the_original_gauge_has_its_positive_jet_products_and_literal_group_operations
      S hG (fun q => (hM.1 q).2.2.2) hM.2
  have he : z = arrowCorePoint S k := hFaith rfl
  refine ⟨w,fun _ => rfl,?_⟩
  rw [← he]
  exact tendsto_subtype_rng.mpr hfull

private def LocallyScalarOffCompact (u : ASDConfiguration.SmoothGauge S.bundle) : Prop :=
  let P := ASDGeometry.Complement S.completion
  ∃ Q : Set (Completion.Ambient disk), IsCompact Q ∧
    ∀ q : P, q.val ∉ Q → ∃ a : ℝ, ∀ᶠ p in 𝓝 q, ∀ v : S.bundle.Fiber p, u.map p v = a • v

private theorem compact_derivative (k : ArrowCore S) (hk : LocallyScalarOffCompact S k.val) :
    CompactDerivative S k := by
  classical
  let G := S.completion
  let P := ASDGeometry.Complement G
  let E := S.bundle
  let H := S.endGeometry
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := H.fiberBundle
  let _ := H.vectorBundle
  let _ := H.smoothBundle
  let _ : ∀ p : P, NormedAddCommGroup (E.Fiber p) := FramedSU2Bundle.normedFiber E
  let _ : ∀ p : P, InnerProductSpace ℂ (E.Fiber p) := FramedSU2Bundle.hermitianFiber E
  let _ : ∀ p : P, NormedSpace ℝ (E.Fiber p) := FramedSU2Bundle.realNormedFiber E
  let A := S.reference.val.val
  let T : EndSection E := fun p => (k.val.map p).toContinuousLinearMap
  have hT : SmoothEndSection E H T :=
    gauge_zero_tensor_gives_smooth_end_section S (gauge S k.val) k.property.2.1
  obtain ⟨Q,hQ,h⟩ := hk
  refine ⟨Q,hQ,?_⟩
  intro q hq v w
  obtain ⟨a,ha⟩ := h q hq
  obtain ⟨σ,hσ,hσq⟩ := original_global_smooth_rank_two_section_with_value E q w
  let y : ASDAdjoint.OriginalSection E := fun p =>
    ASDAdjoint.FrobeniusEnd.toEnd _ (T p) (σ p)
  have e : ∀ᶠ p in 𝓝 q, y p = (a • σ) p :=
    ha.mono fun p hp => hp (σ p)
  have he : (fun p => (⟨p,y p⟩ : OriginalTotal E)) =ᶠ[𝓝 q]
      (fun p => (⟨p,(a • σ) p⟩ : OriginalTotal E)) := by
    filter_upwards [e] with p hp
    rw [hp]
  have hd := (hσ q).mdifferentiableAt (by simp)
  have hd' := ((contMDiff_const (c := a)).smul_section hσ q).mdifferentiableAt (by simp)
  have eq : A y q = A (a • σ) q :=
    A.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (hd'.congr_of_eventuallyEq he) hd' (Filter.univ_mem : (Set.univ : Set P) ∈ 𝓝 q) e
  rw [smooth_gauge_first_tensor_is_literal_native_connection S k.val k.property.2.1 q v,← hσq]
  rw [S.nativeEnd.property.2 T σ hT hσ q v]
  change A y q v - k.val.map q (A σ q v) = 0
  rw [eq,A.isCovariantDerivativeOnUniv.smul_const a hd,ha.self_of_nhds]
  exact sub_self _

/-- The remaining choices are unnormalized W and its ordinary smooth
orbifold normalization. Only W has a positive slot hypothesis. -/
private theorem the_unnormalized_affine_bands_give_the_exact_reference_test
    (hG : S.GeometryConditions) (hM : Measured S) (hk : S.order = 4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    (∀ k : ArrowCore S, ∃ (W : ℕ → Section0 S)
      (u : ℕ → ASDConfiguration.SmoothGauge S.bundle) (d : ℕ → P → ℝ),
      Limits S 4 W ∧
      (∀ n q, d n q ≠ 0) ∧
      (∀ n, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun p => (d n p)⁻¹)) ∧
      bounded_limit S.measure (fun n p => (d n p)⁻¹) ∧
      (∀ n p, W n p 0 = d n p • gauge S (u n) p 0) ∧
      (∀ n, OrbifoldSmoothGauge S.bundle S.atlas (u n)) ∧
      (∀ Q : Set P, IsCompact Q → ∀ᶠ n in atTop, ∀ p ∈ Q, (u n).map p = k.val.map p) ∧
      (∀ n, LocallyScalarOffCompact S (u n))) →
    SmoothReferenceCut S := by
  classical
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  intro P
  let _ : MeasurableSpace P := borel P
  intro h z hz k b hb ε hε
  obtain ⟨W,u,d,hw,hd,hd',hbd,hW,ho,hc,hlo⟩ := h k
  obtain ⟨hs,hpos⟩ := the_actual_gauge_normalized_by_a_bounded_scalar_has_the_same_four_positive_limits
    S hG W hw u d hd hd' hbd hW
  obtain ⟨w,he,ht⟩ := recovered_gauge S hG hM hk k u ho hc hs hpos
  obtain ⟨act,ha,hcont,hcore,_⟩ :=
    OriginalOneSmoothBaseOrbitControlsEveryHighReturn.continuous_action_and_one_base_orbit.{u,0} S hG hM
  have hDom :=
    (the_actual_weak_gauge_graph_extracts_the_same_arrow_for_every_converging_pair S hG hM).1
  have fixed : act (arrowCorePoint S k) (connCorePoint S z) = connCorePoint S b := by
    apply (ha _ _ _).mp
    apply jointLimit_intertwines S hG hDom
    exact ⟨fun _ => k,fun _ => z,fun _ => b,fun _ => hb,
      tendsto_const_nhds,tendsto_const_nhds,tendsto_const_nhds⟩
  have hlim : Tendsto (fun n => act (arrowCorePoint S (w n)) (connCorePoint S z))
      atTop (𝓝 (connCorePoint S b)) := by
    rw [← fixed]
    exact (hcont.tendsto _).comp (ht.prodMk_nhds tendsto_const_nhds)
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp hlim ε hε).exists
  obtain ⟨c,hc',e⟩ := hcore (w n) z
  refine ⟨w n,c,hc',?_,?_⟩
  · apply (the_same_zero_link_has_compact_output_iff_its_derivative_has_compact_support
      S z hz (w n) c hc').mpr
    apply compact_derivative
    rw [he]
    exact hlo n
  rw [e,dist_comm] at hn
  exact hn

private abbrev unit0 : Section0 S := gaugeTensor S.bundle (ContinuousGauge.identity S.bundle)

/-- A quantitative lower bound on the punctured charts passes unchanged to
the closed axis. The original negative deck action is retained everywhere. -/
private theorem normalize_the_actual_two_scalar_combination_in_every_original_chart
    (k : ArrowCore S) (W : Section0 S) (hW : Smooth0 S W)
    (x y : ASDGeometry.Complement S.completion → ℝ)
    (hx : ASDDomains.OrbifoldScalar S.bundle S.atlas x)
    (hy : ASDDomains.OrbifoldScalar S.bundle S.atlas y)
    (hw : ∀ q, W q 0 = x q • gauge S k.val q 0 + y q • unit0 S q 0)
    (hl : ∀ q, (1/2 : ℝ) ≤ ‖W q 0‖) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q => ‖W q 0‖⁻¹) ∧
    ∃ u : ASDConfiguration.SmoothGauge S.bundle,
      OrbifoldSmoothGauge S.bundle S.atlas u ∧
      ∀ q, W q 0 = ‖W q 0‖ • gauge S u q 0 := by
  classical
  let G := S.completion
  let M := ASDGeometry.Complement G
  let E := S.bundle
  let H := S.endGeometry
  let X := EndModel
  let Y := EndFiber E
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := H.fiberBundle
  let _ := H.vectorBundle
  let _ := H.smoothBundle
  let _ : ∀ q : M, NormedAddCommGroup (E.Fiber q) := FramedSU2Bundle.normedFiber E
  let _ : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) := FramedSU2Bundle.hermitianFiber E
  let _ : ∀ q : M, NormedSpace ℝ (E.Fiber q) := FramedSU2Bundle.realNormedFiber E
  let _ : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) := FramedSU2Bundle.scalarTower E
  let _ : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) := ASDAdjoint.fiberFiniteDimensional E
  let _ : ∀ q : M, CompleteSpace (E.Fiber q) := ASDAdjoint.fiberCompleteSpace E
  let T : EndSection E := fun q => W q 0
  have hT : SmoothEndSection E H T := by
    have h := gauge_zero_tensor_gives_smooth_end_section S W hW
    have e : T = (fun q => W q Fin.elim0) := funext fun _ =>
      congrArg _ (Subsingleton.elim _ _)
    rw [e]
    exact h
  have pos (q : M) : 0 < ‖T q‖ := (by norm_num : (0:ℝ) < 1/2).trans_le (hl q)
  let F := fun q : M => trivializationAt X Y q
  let read (q p : M) (hp : p ∈ (F q).baseSet) :=
    (F q).continuousLinearEquivAt ℝ p hp
  let Op := ASDAdjoint.FrobeniusEnd.toEnd SU2Model
  let ofOp := (ASDAdjoint.FrobeniusEnd.operatorEquiv SU2Model).symm
  let I : X := ofOp (ContinuousLinearMap.id ℂ SU2Model)
  have self (q : M) : q ∈ (F q).baseSet := FiberBundle.mem_baseSet_trivializationAt X Y q
  have norm (q p : M) (hp : p ∈ (F q).baseSet) (b : Y p) :
      ‖read q p hp b‖ = ‖b‖ := by
    apply norm_in_unitary_frame (H.unitaryFrame q p hp) b
    exact H.frame_conjugation q p hp b
  have hnorm : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q => ‖T q‖) := by
    intro q
    let t (p : M) : X := (F q ⟨p,T p⟩).2
    have ht : ContMDiffAt (𝓡 4) 𝓘(ℝ,X) ∞ t q :=
      ((F q).contMDiffAt_section_iff (self q)).mp (hT q)
    have he (p : M) (hp : p ∈ (F q).baseSet) : ‖t p‖ = ‖T p‖ := by
      change ‖(F q ⟨p,T p⟩).2‖ = _
      rw [← (F q).continuousLinearMapAt_apply_of_mem ℝ hp,
        ← (F q).coe_continuousLinearEquivAt_eq' (R := ℝ) hp]
      exact norm q p hp (T p)
    have hne : t q ≠ 0 := norm_pos_iff.mp (by rw [he q (self q)]; exact pos q)
    apply ((contDiffAt_norm ℝ hne).comp_contMDiffAt ht).congr_of_eventuallyEq
    filter_upwards [(F q).open_baseSet.mem_nhds (self q)] with p hp
    exact (he p hp).symm
  refine ⟨hnorm.inv₀ (fun q => (pos q).ne'),?_⟩
  obtain ⟨P,R₀,proj,ret,hP,hR,_,_,hRead,hMake⟩ :=
    OriginalASDEndRetractionGivesItsActualSmoothGauge.the_same_end_frobenius_retraction_descends_to_the_original_smooth_gauge S
  have hProj : P = project := ContinuousLinearMap.ext fun a => (hP a).trans (project_formula a).symm
  have hGauge (q : M) (g : ContinuousGauge E) :
      P (read q q (self q) (gaugeTensor E g q 0)) = read q q (self q) (gaugeTensor E g q 0) := by
    have hg := originalGauge_read_is_SU2 S q q (self q) g
    have hval : read q q (self q) (gaugeTensor E g q 0) =
        (F q).continuousLinearMapAt ℝ q (show Y q from (g.map q).toContinuousLinearMap) := by
      exact congrFun ((F q).coe_continuousLinearEquivAt_eq (R := ℝ) (self q))
        (show Y q from (g.map q).toContinuousLinearMap)
    rw [hval,hProj]
    exact (actual_su2_is_fixed _ hg).2
  have hFixed (q : M) : P (read q q (self q) (T q)) = read q q (self q) (T q) := by
    change P (read q q (self q) (W q 0)) = read q q (self q) (W q 0)
    rw [hw,map_add,map_smul,map_smul,map_add,map_smul,map_smul]
    exact congrArg₂ (fun A B : X => x q • A + y q • B)
      (hGauge q (ContinuousGauge.ofSmooth E k.val)) (hGauge q (ContinuousGauge.identity E))
  have hNZ (q : M) : proj q (T q) ≠ 0 := by
    have h := (hRead q q (self q) (T q)).1
    have e : proj q (T q) = T q := (read q q (self q)).injective (h.trans (hFixed q))
    rw [e]
    exact norm_pos_iff.mp (pos q)
  obtain ⟨u,hu,_,huo⟩ := hMake T hT hNZ
  have huq (q : M) : gauge S u q 0 = ‖T q‖⁻¹ • T q := by
    have e : gauge S u q 0 = ret q (T q) :=
      (ASDAdjoint.FrobeniusEnd.operatorEquiv _).injective (hu q)
    rw [e]
    apply (read q q (self q)).injective
    rw [(hRead q q (self q) (T q)).2,hR,hFixed,norm,map_smul]
  have huW (q : M) : W q 0 = ‖W q 0‖ • gauge S u q 0 := by
    rw [huq]
    exact (smul_inv_smul₀ (pos q).ne' (T q)).symm
  refine ⟨u,huo ?_,huW⟩
  intro s
  let C := S.atlas.charts s
  let U := ASDGeometry.uniformizingSource G ν C.chart
  let O := ASDAdjoint.OffAxisSource (G := G) ν C.chart
  obtain ⟨a,ha,hao,had⟩ := hx s
  obtain ⟨b,hb,hbo,hbd⟩ := hy s
  obtain ⟨t,ht,hto,hts,htd⟩ := k.property.1 s
  let ofReal := ofOp.toContinuousLinearMap.restrictScalars ℝ
  let f : Model 4 → X := fun z => a z • ofReal (t z) + b z • I
  have hf : ContDiffOn ℝ ∞ f U := by
    have he : ContDiffOn ℝ ∞ (fun z => ofReal (t z)) U := ofReal.contDiff.comp_contDiffOn ht
    exact (ha.smul he).add (hb.smul contDiffOn_const)
  have eq (z : Model 4) (v : SU2Model) : Op (f z) v = a z • t z v + b z • v := rfl
  have hOff (z : O) (v : SU2Model) :
      Op (f z.val) v = C.unitaryFrame z (ASDAdjoint.FrobeniusEnd.toEnd _
        (T (ASDAdjoint.coverPoint ν C.chart z)) ((C.unitaryFrame z).symm v)) := by
    let p := ASDAdjoint.coverPoint ν C.chart z
    let E₀ := C.unitaryFrame z
    rw [eq,hao,hbo,hto]
    change x p • E₀ (k.val.map p (E₀.symm v)) + y p • v =
      E₀ (ASDAdjoint.FrobeniusEnd.toEnd _ (W p 0) (E₀.symm v))
    rw [hw]
    change _ = E₀ ((algebraMap ℝ ℂ) (x p) • k.val.map p (E₀.symm v) +
      (algebraMap ℝ ℂ) (y p) • E₀.symm v)
    rw [map_add,map_smul,map_smul,E₀.apply_symm_apply,
      IsScalarTower.algebraMap_smul ℂ,IsScalarTower.algebraMap_smul ℂ]
  have hI : project I = I := (actual_su2_is_fixed I
    ⟨fun _ _ => rfl,fun _ _ => rfl⟩).2
  have hPf (z : Model 4) (hz : z ∈ U) : P (f z) = f z := by
    have ht' : project (ofReal (t z)) = ofReal (t z) :=
      (actual_su2_is_fixed _ ⟨fun v w => (hts z hz v w).1,fun v w => (hts z hz v w).2⟩).2
    rw [hProj]
    unfold f
    rw [map_add,map_smul,map_smul,ht',hI]
  have hMin : EqOn (fun z => min (‖f z‖) (1/2 : ℝ)) (fun _ => 1/2) O := by
    intro z hz
    let p := ASDAdjoint.coverPoint ν C.chart ⟨z,hz⟩
    have e : ‖f z‖ = ‖T p‖ := by
      apply norm_in_unitary_frame (C.unitaryFrame ⟨z,hz⟩) (T p) (f z)
      apply ContinuousLinearMap.ext
      intro v
      rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
      exact hOff ⟨z,hz⟩ v
    exact min_eq_right (by rw [e]; exact hl p)
  refine ⟨f,hf,hOff,?_,?_⟩
  · intro z hz
    rw [hPf z hz]
    have h := hMin.of_subset_closure
      (hf.continuousOn.norm.inf continuousOn_const) continuousOn_const (fun _ h => h.1)
      (actual_off_axis_source_dense_in_uniformizing_source C.chart) hz
    have bnd : (1/2 : ℝ) ≤ ‖f z‖ := by
      change min ‖f z‖ (1/2 : ℝ) = 1/2 at h
      exact h.ge.trans (min_le_left _ _)
    exact norm_pos_iff.mp ((by norm_num : (0:ℝ) < 1/2).trans_le bnd)
  intro m z hz v
  obtain ⟨e,he,hei⟩ := originalDeckUnitaryAction_hasLiteralEquivalence ν C.ell m
  rw [eq,had m z hz,hbd m z hz,htd m z hz,eq]
  let D := ASDAdjoint.deckUnitaryAction ν C.ell m
  let D' := ASDAdjoint.deckUnitaryAction ν C.ell (-m)
  change a z • D (t z (D' v)) + b z • v = D (a z • t z (D' v) + b z • D' v)
  have hD : D = ⇑e := funext fun w => (he w).symm
  have hD' : D' = ⇑e.symm := funext fun w => (hei w).symm
  rw [hD,hD']
  rw [map_add,map_real_smul e e.continuous,map_real_smul e e.continuous,ContinuousLinearEquiv.apply_symm_apply]

end

theorem normalize_and_recover :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    (∀ (k : ArrowCore S) (W : Section0 S), Smooth0 S W →
    ∀ x y : ASDGeometry.Complement S.completion → ℝ,
    ASDDomains.OrbifoldScalar S.bundle S.atlas x →
    ASDDomains.OrbifoldScalar S.bundle S.atlas y →
    (∀ q, W q 0 = x q • gauge S k.val q 0 + y q • gaugeTensor S.bundle (ContinuousGauge.identity S.bundle) q 0) →
    (∀ q, (1/2 : ℝ) ≤ ‖W q 0‖) →
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q => ‖W q 0‖⁻¹) ∧
    ∃ u : ASDConfiguration.SmoothGauge S.bundle,
      OrbifoldSmoothGauge S.bundle S.atlas u ∧
      ∀ q, W q 0 = ‖W q 0‖ • gauge S u q 0) ∧
    (S.GeometryConditions → Measured S → S.order = 4 →
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    (∀ k : ArrowCore S, ∃ (W : ℕ → Section0 S)
      (u : ℕ → ASDConfiguration.SmoothGauge S.bundle) (d : ℕ → P → ℝ),
      Limits S 4 W ∧
      (∀ n q, d n q ≠ 0) ∧
      (∀ n, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun p => (d n p)⁻¹)) ∧
      bounded_limit S.measure (fun n p => (d n p)⁻¹) ∧
      (∀ n p, W n p 0 = d n p • gauge S (u n) p 0) ∧
      (∀ n, OrbifoldSmoothGauge S.bundle S.atlas (u n)) ∧
      (∀ Q : Set P, IsCompact Q → ∀ᶠ n in atTop, ∀ p ∈ Q, (u n).map p = k.val.map p) ∧
      (∀ n, ∃ Q : Set (Completion.Ambient disk), IsCompact Q ∧
        ∀ q : P, q.val ∉ Q → ∃ a : ℝ, ∀ᶠ p in 𝓝 q, ∀ v : S.bundle.Fiber p,
          (u n).map p v = a • v)) →
    SmoothReferenceCut S) := by
  intro K disk ν omega S
  exact ⟨normalize_the_actual_two_scalar_combination_in_every_original_chart S,
    the_unnormalized_affine_bands_give_the_exact_reference_test S⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    (∀ (k : ArrowCore S) (W : Section0 S), Smooth0 S W →
    ∀ x y : ASDGeometry.Complement S.completion → ℝ,
    ASDDomains.OrbifoldScalar S.bundle S.atlas x →
    ASDDomains.OrbifoldScalar S.bundle S.atlas y →
    (∀ q, W q 0 = x q • gauge S k.val q 0 + y q • gaugeTensor S.bundle (ContinuousGauge.identity S.bundle) q 0) →
    (∀ q, (1/2 : ℝ) ≤ ‖W q 0‖) →
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q => ‖W q 0‖⁻¹) ∧
    ∃ u : ASDConfiguration.SmoothGauge S.bundle,
      OrbifoldSmoothGauge S.bundle S.atlas u ∧
      ∀ q, W q 0 = ‖W q 0‖ • gauge S u q 0) ∧
    (S.GeometryConditions → Measured S → S.order = 4 →
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    (∀ k : ArrowCore S, ∃ (W : ℕ → Section0 S)
      (u : ℕ → ASDConfiguration.SmoothGauge S.bundle) (d : ℕ → P → ℝ),
      Limits S 4 W ∧
      (∀ n q, d n q ≠ 0) ∧
      (∀ n, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun p => (d n p)⁻¹)) ∧
      bounded_limit S.measure (fun n p => (d n p)⁻¹) ∧
      (∀ n p, W n p 0 = d n p • gauge S (u n) p 0) ∧
      (∀ n, OrbifoldSmoothGauge S.bundle S.atlas (u n)) ∧
      (∀ Q : Set P, IsCompact Q → ∀ᶠ n in atTop, ∀ p ∈ Q, (u n).map p = k.val.map p) ∧
      (∀ n, ∃ Q : Set (Completion.Ambient disk), IsCompact Q ∧
        ∀ q : P, q.val ∉ Q → ∃ a : ℝ, ∀ᶠ p in 𝓝 q, ∀ v : S.bundle.Fiber p,
          (u n).map p v = a • v)) →
    SmoothReferenceCut S) := normalize_and_recover.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualReferenceCutFollowsFromTwoUnnormalizedBands
