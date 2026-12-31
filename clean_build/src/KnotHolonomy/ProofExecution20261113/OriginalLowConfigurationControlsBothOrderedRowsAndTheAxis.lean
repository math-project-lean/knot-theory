import KnotHolonomy.ProofExecution20261113.OriginalNativeWeakGaugeArrowsRecoverAllPositiveJets
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActionEndJetLimits
import KnotHolonomy.ProofExecution20261113.OriginalASDActualGaugeGroupFromItsPositiveEndJets
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeBracketHasExactAllOrderOrderedLeibniz
import Mathlib.MeasureTheory.Function.Holder
import KnotHolonomy.ProofExecution20261113.OriginalFourEndJetsControlTheSupremumThroughCompletion
import KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalValueDeterminesTheWholeGlobalSmoothCoreJet
import KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherWeightOperators
import KnotHolonomy.ProofExecution20261113.OriginalActualConnectionCoreIsLocallyBoundedUpToTheWholeAxis

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option maxRecDepth 64000
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000000
set_option synthInstance.maxHeartbeats 3000000
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
open private measured_limit split_product cast_block degree_one_rank_shift from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActionEndJetLimits
open private CFCFiber CFCBlock end_orders_add from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualGaugeGroupFromItsPositiveEndJets
open private OrderedSplit OrderedSplit.left OrderedSplit.right splits from KnotHolonomy.ProofExecution20261113.OriginalASDNativeBracketHasExactAllOrderOrderedLeibniz
open private pointwise_sobolev from
  KnotHolonomy.ProofExecution20261113.OriginalNativeWeakGaugeArrowsRecoverAllPositiveJets
open OriginalASDNativeGaugeActionEndJetLimits (same_adjoint_end_measured_slots)
open OriginalFourEndJetsControlTheSupremumThroughCompletion
open OriginalOnePhysicalValueDeterminesTheWholeGlobalSmoothCoreJet
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open private unweighted_tensor_readout from
  KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness

open OriginalActualConnectionCoreIsLocallyBoundedUpToTheWholeAxis

namespace KnotHolonomy.ProofExecution20261113.OriginalLowConfigurationControlsBothOrderedRowsAndTheAxis

universe u

private abbrev Degree := CovariantSobolev.tensorRank
private abbrev Blocks (r p : ℕ) (P : Type) :=
  (j : ℕ) → P → CFCBlock r (Degree p j)

private theorem finite_read {P X W : Type} [MeasurableSpace P] [NormedAddCommGroup W]
    (μ : Measure P) (xs : List X) (f : X → P → W) (h : ∀ i, MemLp (f i) 2 μ) :
    MemLp (fun q => (xs.map fun i => f i q).sum) 2 μ := by
  induction xs with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h i).add ih

private theorem undo_shift {P : Type} [MeasurableSpace P] (μ : Measure P)
    (r : ℕ) {p t : ℕ} (h : p = t) (Y : P → CFCBlock r p)
    (hy : MemLp (fun q => cast_block r h (Y q)) 2 μ) : MemLp Y 2 μ := by
  subst t
  exact hy

private theorem ordered_piece {P : Type} [MeasurableSpace P] (μ : Measure P)
    (r m j : ℕ) (hj : j < m) (U : Blocks r 0 P) (A : Blocks r 1 P)
    (hU0 : MemLp (U 0) ∞ μ)
    (hU2 : ∀ k, 0 < k → k ≤ j → MemLp (U k) 2 μ)
    (hU4 : ∀ k, 0 < k → k < j → MemLp (U k) 4 μ)
    (hA0 : MemLp (A 0) ∞ μ)
    (hA2 : ∀ k, k < m → MemLp (A k) 2 μ)
    (hA4 : ∀ k, k+1 < m → MemLp (A k) 4 μ)
    (k t : ℕ) (h : k+t=j)
    (L : CFCBlock r (Degree 0 k) →L[ℝ]
      CFCBlock r (Degree 1 t) →L[ℝ] CFCBlock r (Degree 1 j)) :
    MemLp (fun q => L (U k q) (A t q)) 2 μ := by
  let _ : ENNReal.HolderTriple (∞ : ℝ≥0∞) 2 2 := ⟨by simp⟩
  let _ : ENNReal.HolderTriple (2 : ℝ≥0∞) ∞ 2 := ⟨by simp⟩
  by_cases hk : k = 0
  · subst k
    exact L.memLp_of_bilin 2 hU0 (hA2 t (by omega))
  by_cases ht : t = 0
  · subst t
    exact L.memLp_of_bilin 2 (hU2 k (by omega) (by omega)) hA0
  let _ : ENNReal.HolderTriple (4 : ℝ≥0∞) 4 2 := ⟨by
    change ((4 : NNReal) : ℝ≥0∞)⁻¹ + ((4 : NNReal) : ℝ≥0∞)⁻¹ = ((2 : NNReal) : ℝ≥0∞)⁻¹
    rw [← ENNReal.coe_inv (by norm_num),← ENNReal.coe_inv (by norm_num),← ENNReal.coe_add]
    norm_num⟩
  exact L.memLp_of_bilin 2 (hU4 k (by omega) (by omega)) (hA4 t (by omega))

/-- No L² control on the undifferentiated gauge and no prior positive gauge jet are used. -/
private theorem both_ordered_derivative_rows_supply_all_positive_gauge_jets
    {P : Type} [MeasurableSpace P] (μ : Measure P) (r m : ℕ)
    (B : CFCFiber r →L[ℝ] CFCFiber r →L[ℝ] CFCFiber r)
    (U : Blocks r 0 P) (A C : Blocks r 1 P)
    (hU0 : MemLp (U 0) ∞ μ)
    (hU4 : ∀ k, 0 < k → k < m → MemLp (U k) 2 μ →
      MemLp (U (k+1)) 2 μ → MemLp (U k) 4 μ)
    (hA0 : MemLp (A 0) ∞ μ)
    (hA2 : ∀ k, k < m → MemLp (A k) 2 μ)
    (hA4 : ∀ k, k+1 < m → MemLp (A k) 4 μ)
    (hC0 : MemLp (C 0) ∞ μ)
    (hC2 : ∀ k, k < m → MemLp (C k) 2 μ)
    (hC4 : ∀ k, k+1 < m → MemLp (C k) 4 μ)
    (he : ∀ j q,
      cast_block r (degree_one_rank_shift j).symm (U (j+1) q) =
        ((splits j).map fun o => split_product r 0 1 o B
          (U (OrderedSplit.left o) q) (A (OrderedSplit.right o) q)).sum -
        ((splits j).map fun o => split_product r 1 0 o B
          (C (OrderedSplit.left o) q) (U (OrderedSplit.right o) q)).sum) :
    ∀ k, 0 < k → k ≤ m → MemLp (U k) 2 μ := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk hkm
    cases k with
    | zero => omega
    | succ j =>
      have hj : j < m := hkm
      have h2 (i : ℕ) (hi : 0 < i) (hij : i ≤ j) : MemLp (U i) 2 μ :=
        ih i (by omega) hi (by omega)
      have h4 (i : ℕ) (hi : 0 < i) (hij : i < j) : MemLp (U i) 4 μ :=
        hU4 i hi (by omega) (h2 i hi hij.le) (h2 (i+1) (by omega) hij)
      have ha := finite_read μ (splits j) (fun o q =>
        split_product r 0 1 o B (U (OrderedSplit.left o) q) (A (OrderedSplit.right o) q))
        (fun o => ordered_piece μ r m j hj U A hU0 h2 h4 hA0 hA2 hA4 _ _ (end_orders_add o)
          (split_product r 0 1 o B))
      have hc := finite_read μ (splits j) (fun o q =>
        split_product r 1 0 o B (C (OrderedSplit.left o) q) (U (OrderedSplit.right o) q))
        (fun o => ordered_piece μ r m j hj U C hU0 h2 h4 hC0 hC2 hC4
          (OrderedSplit.right o) (OrderedSplit.left o) ((Nat.add_comm _ _).trans (end_orders_add o))
          (split_product r 1 0 o B).flip)
      apply undo_shift μ r (degree_one_rank_shift j).symm
      exact MemLp.ae_eq (Eventually.of_forall fun q => (he j q).symm) (ha.sub hc)

private theorem the_actual_unweighted_configuration_supplies_the_gauge_coefficients :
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
  let _Tan := TangentSpace (𝓡 4) (M := P);
  let T := CovariantSobolev.Tensor (n := 4) (V := V);
  let b := ASDWeightedGauge.endCoefficientBasis;
  let R {p : ℕ} (a : T p) := CovariantSobolev.weightedJet F g S.nativeEnd.val b (fun _ => 1) a;
  let m := S.order;
  let incl (q : P) := (ASDAdjoint.adjointSubmodule (E.Fiber q)).subtypeL;
  let lift (a : ASDAdjoint.CovariantTensor E 1) : T 1 :=
    fun q => (incl q).compContinuousMultilinearMap (a q);
  let rep := ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (m-1) (fun _ => 1);
  0 < ν → S.GeometryConditions → Measured S →
  ∀ (x : S.Configuration) (a : ASDAdjoint.CovariantTensor E 1),
    rep x a → CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel a →
    ASDAdjoint.OrbifoldSmoothTensor E S.atlas 1 a →
    (∃ d : ConnCore S, d.val.val = a) ∧
    CovariantSobolev.SmoothTensor F (lift a) ∧
    MemLp (R (lift a) 0) ∞ μ ∧
    (∀ k, k < m → MemLp (R (lift a) k) 2 μ) ∧
    ∀ k, k+1 < m → MemLp (R (lift a) k) 4 μ := by
  classical
  intro K disk ν omega S G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) := FramedSU2Bundle.normedFiber S.bundle
  let _ : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) := FramedSU2Bundle.hermitianFiber S.bundle
  let _ : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) := FramedSU2Bundle.realNormedFiber S.bundle
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) := FramedSU2Bundle.scalarTower S.bundle
  let _ : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) := ASDAdjoint.fiberFiniteDimensional S.bundle
  let _ : ∀ q : P, CompleteSpace (S.bundle.Fiber q) := ASDAdjoint.fiberCompleteSpace S.bundle
  let _ : MeasurableSpace P := borel P
  intro E J g Aref Dref μ H
  let _ := H.fiberBundle
  let _ := H.vectorBundle
  let _ := H.smoothBundle
  intro F V Tan T b R m incl lift rep hν hGeom hM
  have hTan := fun q : P => (hM.1 q).2.2.2
  have hAdj := fun q : P => (hM.1 q).1
  have hEnd := hM.2
  intro x a hx ha ho
  have hm : 4 ≤ m := hGeom.order_admissible
  let ad := ASDAdjoint.AdjointModel
  let RA := CovariantSobolev.weightedJet ad g Dref.val ASDDomains.coefficientBasis (fun _ => 1) a
  let val := fun q : P => CFCMetricReadout.originalTensorReadout
    (V := ASDAdjoint.Fiber E) (p := 1) ad g q ASDDomains.coefficientBasis (a q)
  let SX := originalNativeSobolevSubmodule S 1 (m-1)
  let y : SX := ⟨x.val,x.property⟩
  have hy : ⇑(y.val 0) =ᵐ[μ] val := by
    filter_upwards [hx] with q hq
    change CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g
      ASDDomains.coefficientBasis (fun _ => 1) a q = (1 : ℝ) • (y.val 0) q at hq
    rw [unweighted_tensor_readout ASDDomains.coefficientBasis g a q,one_smul] at hq
    exact hq.symm
  obtain ⟨hRows,d,hd,_⟩ := one_physical_value_determines_the_whole_global_smooth_core_jet
    S hν hGeom hM.1 a ha ho (m-1) SX
    (originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 (m-1)) y hy
  have hLift : CovariantSobolev.SmoothTensor F (lift a) :=
    (OriginalASDPhysicalSmallGaugeAndCoulombSlice.originalAdjointEnd_inclusion_commutesWithNativeJets
      S 1 a ha).1
  have h2 (k : ℕ) (hk : k < m) : MemLp (R (lift a) k) 2 μ := by
    let i : Fin ((m-1)+1) := ⟨k,by omega⟩
    have hA : MemLp (RA k) 2 μ := (hRows i).2
    have hMeas : measured_limit μ 2 (fun _ => RA k) :=
      ⟨fun _ => hA.toLp _,hA.toLp _,tendsto_const_nhds,fun _ => hA.coeFn_toLp⟩
    obtain ⟨v,_,_,hv⟩ :=
      (same_adjoint_end_measured_slots S hTan hEnd hAdj 1 (fun _ => a) (fun _ => ha) k).mpr hMeas
    exact MemLp.ae_eq (hv 0) (Lp.memLp (v 0))
  obtain ⟨_,_,hFour⟩ := original_four_end_jets_control_the_supremum_through_completion S hGeom
  have hBound := ((hFour 1 0).1 (lift a) hLift
    (h2 0 (by omega)) (h2 1 (by omega)) (h2 2 (by omega)) (h2 3 (by omega))).2.1
  have h0 : MemLp (R (lift a) 0) ∞ μ :=
    hBound.trans_lt ENNReal.ofReal_lt_top
  refine ⟨⟨d,hd⟩,hLift,h0,h2,?_⟩
  intro k hk
  obtain ⟨_,_,hl4,_⟩ := pointwise_sobolev S hGeom 1 (fun _ => lift a) (fun _ => hLift)
    k (fun _ => h2 k (by omega)) (fun _ => h2 (k+1) hk)
  exact hl4 0

theorem the_low_physical_difference_is_bounded_up_to_each_axis_point :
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
  let Tan := TangentSpace (𝓡 4) (M := P);
  let m := S.order;
  let rep := ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (m-1) (fun _ => 1);
  0 < ν → S.GeometryConditions → Measured S →
  ∀ (x y : S.Configuration) (a c : ASDAdjoint.CovariantTensor E 1),
    rep x a → CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel a →
    ASDAdjoint.OrbifoldSmoothTensor E S.atlas 1 a →
    rep y c → CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel c →
    ASDAdjoint.OrbifoldSmoothTensor E S.atlas 1 c →
    ∀ s : Completion.Surface disk,
      ∃ (O : Set (Completion.Ambient disk)) (M : ℝ), IsOpen O ∧
        Completion.surfaceMap disk s ∈ O ∧ 0 ≤ M ∧
        ∀ q : P, q.val ∈ O →
          ∀ v : Tan q, g.tensor q v v ≤ 1 →
            ‖(a q - c q) (fun _ => v)‖ ≤ M := by
  classical
  intro K disk ν omega S G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) := FramedSU2Bundle.normedFiber S.bundle
  let _ : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) := FramedSU2Bundle.hermitianFiber S.bundle
  let _ : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) := FramedSU2Bundle.realNormedFiber S.bundle
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) := FramedSU2Bundle.scalarTower S.bundle
  let _ : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) := ASDAdjoint.fiberFiniteDimensional S.bundle
  let _ : ∀ q : P, CompleteSpace (S.bundle.Fiber q) := ASDAdjoint.fiberCompleteSpace S.bundle
  let _ : MeasurableSpace P := borel P
  intro E J g Aref Dref μ Tan m rep hν hGeom hM
    x y a c hxa ha hoa hyc hc hoc
  obtain ⟨da,hda⟩ :=
    (the_actual_unweighted_configuration_supplies_the_gauge_coefficients
      S hν hGeom hM x a hxa ha hoa).1
  obtain ⟨dc,hdc⟩ :=
    (the_actual_unweighted_configuration_supplies_the_gauge_coefficients
      S hν hGeom hM y c hyc hc hoc).1
  intro s
  obtain ⟨O,M,hO,hs,hM',hm⟩ :=
    the_same_smooth_cover_lifts_bound_all_actual_unit_tangent_slots_in_an_ambient_axis_neighborhood
      S hGeom da s
  obtain ⟨V,N,hV,ht,hN,hn⟩ :=
    the_same_smooth_cover_lifts_bound_all_actual_unit_tangent_slots_in_an_ambient_axis_neighborhood
      S hGeom dc s
  refine ⟨O ∩ V,M+N,hO.inter hV,⟨hs,ht⟩,add_nonneg hM' hN,?_⟩
  intro q hq v hv
  have he : ![v] = (fun _ : Fin 1 => v) := by
    funext i
    have hz : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  have ha' := hm q hq.1 v hv
  have hc' := hn q hq.2 v hv
  rw [hda,he] at ha'
  rw [hdc,he] at hc'
  exact (norm_sub_le _ _).trans (add_le_add ha' hc')

private theorem checkedExpected :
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
  let Tan := TangentSpace (𝓡 4) (M := P);
  let m := S.order;
  let rep := ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (m-1) (fun _ => 1);
  0 < ν → S.GeometryConditions → Measured S →
  ∀ (x y : S.Configuration) (a c : ASDAdjoint.CovariantTensor E 1),
    rep x a → CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel a →
    ASDAdjoint.OrbifoldSmoothTensor E S.atlas 1 a →
    rep y c → CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel c →
    ASDAdjoint.OrbifoldSmoothTensor E S.atlas 1 c →
    ∀ s : Completion.Surface disk,
      ∃ (O : Set (Completion.Ambient disk)) (M : ℝ), IsOpen O ∧
        Completion.surfaceMap disk s ∈ O ∧ 0 ≤ M ∧
        ∀ q : P, q.val ∈ O →
          ∀ v : Tan q, g.tensor q v v ≤ 1 →
            ‖(a q - c q) (fun _ => v)‖ ≤ M := the_low_physical_difference_is_bounded_up_to_each_axis_point.{u}

end KnotHolonomy.ProofExecution20261113.OriginalLowConfigurationControlsBothOrderedRowsAndTheAxis
