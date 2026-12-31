import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherRealizationAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherHodgeWeightedJets
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeProjectionRows
import KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference
import KnotHolonomy.ProofExecution20261113.OriginalASDUnweightedEndpointBracketKeepsItsActualHighestBackgroundJet

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 14000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDUnitBackgroundDifferenceSuppliesItsActualHighShearRows
universe u

def ExpectedWholeB2269 : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let M := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : MeasurableSpace M := borel M;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let D := S.nativeAdjoint;
  let μ := S.measure;
  let m := S.order;
  let φ := S.weight;
  let Tensor := ASDAdjoint.CovariantTensor E;
  let Tan := TangentSpace (𝓡 4) (M := M);
  let X := ASDLinearization.SourceSpace μ m;
  let Y := ASDLinearization.TargetSpace μ m;
  let Core := ASDLinearization.InputCore E J S.atlas g μ S.reference D m;
  let jet := ASDDomains.jetMap E J S.atlas g μ S.reference.val.val D 1 m;
  let var := ASDLinearization.physicalVariation E J S.atlas g μ S.reference D m φ;
  let cod := ASDLinearization.negativeCodifferentialAction E J g S.reference D;
  let dv := ASDLinearization.covariantAction E J g S.reference D;
  let Sob := fun p => ASDDomains.Sobolev E J S.atlas g μ S.reference.val.val D p (m-1);
  let Phys := fun (p : ℕ) (u : Sob p) (a : Tensor p) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ S.reference.val.val D p (m-1) φ u a;
  let U := OriginalASDRegularSourcePRO002RealizationNativeSubmodules.originalNativeSobolevSubmodule S 1 (m-1);
  let enc := fun (x : U) =>
    (⟨x.val, by
      rw [← OriginalASDRegularSourcePRO002RealizationNativeSubmodules.originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 (m-1)]
      exact x.property⟩ : Sob 1);
  let J0 := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0;
  let J2 := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 2 0;
  let L2 := Lp (EuclideanSpace ℝ (Fin 12)) 2 μ;
  let Y1 := ASDLinearization.TargetSpace μ 1;
  ∀ (_hGeom : S.GeometryConditions) (_q₀ : M)
      (Q₁ : Submodule ℝ Y1) (_hQ₁ : (Q₁ : Set Y1) = ASDLinearization.TargetSet E J S.atlas g μ S.reference D 1)
      (IY : L2 ≃L[ℝ] Q₁) (targetFrame : M → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] WithLp 2 (J0 × J2)),
      (∀ f : L2, (fun q : M =>
        (WithLp.toLp 2 ((WithLp.ofLp (IY f : Y1)).1 0 q,
                         (WithLp.ofLp (IY f : Y1)).2 0 q) : WithLp 2 (J0 × J2))) =ᵐ[μ]
        fun q => targetFrame q (f q)) →
  ∀ (P : Submodule ℝ X) (Q : Submodule ℝ Y),
    (P : Set X) = ASDLinearization.SourceSet E J S.atlas g μ S.reference D m →
    (Q : Set Y) = ASDLinearization.TargetSet E J S.atlas g μ S.reference D m →
    ∃ C : U →L[ℝ] P →L[ℝ] Q,
      ∀ (a b : Tensor 1) (d : U),
        ASDDomains.PhysicalRealization E J S.atlas g μ S.reference.val.val D 1 (m-1)
          (fun _ => 1) (enc d) (fun q => b q - a q) →
        ∀ (v : Core) (x : P), x.val = jet v →
      ∃ (u₀ : Sob 0) (u₂ : Sob 2) (r₀ : Tensor 0) (F : ASDClosedGraph.TwoForm E),
        ((C d x : Q) : Y) = WithLp.toLp 2 (u₀.val,u₂.val) ∧
        Phys 0 u₀ r₀ ∧ Phys 2 u₂ (fun q => (ASDClosedGraph.selfDualPart E g F q).toContinuousMultilinearMap) ∧
        (∀ᵐ q ∂μ, ∀ s : E.Fiber q,
          ASDAdjoint.AdjointFiber.toEnd _ (r₀ q (fun i => Fin.elim0 i)) s =
            cod b (var v) q s - cod a (var v) q s) ∧
        (∀ᵐ q ∂μ, ∀ (e f : Tan q) (s : E.Fiber q),
          ASDAdjoint.AdjointFiber.toEnd _ (F q ![e,f]) s =
            (dv b (var v) q e f s - dv b (var v) q f e s) -
            (dv a (var v) q e f s - dv a (var v) q f e s))

open OriginalASDRegularSourcePRO002HigherNativeTargetReturn
open OriginalASDRegularSourcePRO002HigherNativeProjectionReads
open OriginalASDRegularSourcePRO002HigherOriginalBracketRows
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules

open private preferredOrientationSign literal_model_rows traceRow exteriorRow exteriorRow_read
  nativeSelfDualLinear from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference

/-- The same unit-background difference acts on the genuine high Sobolev source,
and its native two-slot bracket returns both required physical high rows. -/
theorem the_same_original_unit_background_difference_supplies_its_actual_high_shear_rows :
    ExpectedWholeB2269.{u} := by
  intro K disk ν omega S G M
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace M := borel M
  intro E J g D μ m φ Tensor Tan X Y Core jet var cod dv Sob Phys U enc J0 J2 L2 Y1
    hGeom q₀ Q₁ hQ₁ IY targetFrame hFrame P Q hP hQ
  let _ : ∀ q : M, NormedAddCommGroup (E.Fiber q) := fun q => E.normedFiber q
  let _ : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) := fun q => E.hermitianFiber q
  let _ : ∀ q : M, NormedSpace ℝ (E.Fiber q) := fun q => E.realNormedFiber q
  let _ : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) := fun q => E.scalarTower q
  let _ : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) := fun q => ASDAdjoint.fiberFiniteDimensional E q
  let _ : ∀ q : M, CompleteSpace (E.Fiber q) := fun q => ASDAdjoint.fiberCompleteSpace E q
  let Xn := originalNativeSobolevSubmodule S
  have hNative (p k : ℕ) :
      (Xn p k : Set (ASDDomains.JetSpace μ p k)) =
        ASDDomains.SobolevJetSet E J S.atlas g μ S.reference.val.val D p k :=
    originalNativeSobolevSubmodule_has_exactly_the_original_carrier S p k
  let Z := Xn 2 (m - 1)
  let read (p k : ℕ) (x : Xn p k) :
      ASDDomains.Sobolev E J S.atlas g μ S.reference.val.val D p k :=
    ⟨x.val, by
      rw [← hNative p k]
      exact x.property⟩
  have hm : 4 ≤ m := hGeom.order_admissible
  have hlt : m - 1 < m := by omega
  obtain ⟨B, block, hBlock, _, hPhysical⟩ :=
    OriginalASDUnweightedEndpointBracketKeepsItsActualHighestBackgroundJet.the_same_original_unweighted_endpoint_bracket_has_its_core_and_physical_values S hGeom q₀ Xn hNative 1 1 (m - 1) m (m - 1) le_rfl hlt hm
  obtain ⟨R, hR⟩ :=
    same_actual_all_order_hodge_rows_supply_the_original_high_target_return S hGeom
      (OriginalASDRegularSourcePRO002HigherHodgeWeightedJets.same_physical_selfdual_antisym_has_all_original_weighted_jet_rows S hGeom)
      Q₁ hQ₁ IY targetFrame hFrame m Z (hNative 2 (m - 1)) Q hQ
  let IX : P ≃L[ℝ] Xn 1 m := ContinuousLinearEquiv.ofEq _ _
    (SetLike.coe_injective (hP.trans (hNative 1 m).symm))
  let pre : (Xn 1 m →L[ℝ] Z) →L[ℝ] P →L[ℝ] Z :=
    (ContinuousLinearMap.compL ℝ P (Xn 1 m) Z).flip IX.toContinuousLinearMap
  let post : (P →L[ℝ] Z) →L[ℝ] P →L[ℝ] Q := ContinuousLinearMap.compL ℝ P Z Q R
  let C : U →L[ℝ] P →L[ℝ] Q := post.comp (pre.comp B)
  refine ⟨C, ?_⟩
  intro a b d hDelta v x hx
  let Δ : Tensor 1 := fun q => b q - a q
  let w : Tensor 1 := v.val.val
  let z : Z := B d (IX x)
  let y : Y := (R z : Y)
  have hy : y ∈ ASDLinearization.TargetSet E J S.atlas g μ S.reference D m := by
    rw [← hQ]
    exact (R z).property
  let u₀ : Sob 0 := ⟨(WithLp.ofLp y).1, actual_original_target_scalar_jet_mem_sobolev_set S m y hy⟩
  let u₂ : Sob 2 := ⟨(WithLp.ofLp y).2, actual_original_target_two_form_jet_mem_sobolev_set S m y hy⟩
  have hCore := same_original_core_has_its_literal_unweighted_physical_realization
    S 1 m v (read 1 m (IX x)) hx
  have hZero := same_original_unweighted_physical_realization_has_its_actual_zero_read
    S 2 (m - 1) (read 2 (m - 1) z) (block Δ w)
    (hPhysical d (IX x) Δ w hDelta hCore)
  obtain ⟨Comm, hComm, _, _⟩ :=
    OriginalASDLinearizationHasItsActualPointwiseNativeRows.the_original_weighted_variation_has_actual_trace_and_exterior_rows_on_its_core S
  let val (p : ℕ) (T : Tensor p) (q : M) :=
    CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis (T q)
  let r : Tensor 0 := fun q =>
    traceRow (Comm q) (CovariantSobolev.tangentFrame q) (CovariantSobolev.metricGram g q)⁻¹ (Δ q) (w q)
  let F₀ : ASDClosedGraph.TwoForm E := fun q => exteriorRow (Comm q) (Δ q) (w q)
  let r₀ : Tensor 0 := fun q => φ q • r q
  let F : ASDClosedGraph.TwoForm E := fun q => φ q • F₀ q
  let sd (H : ASDClosedGraph.TwoForm E) : Tensor 2 := fun q =>
    (ASDClosedGraph.selfDualPart E g H q).toContinuousMultilinearMap
  have hRows : (fun q => WithLp.toLp 2 ((WithLp.ofLp y).1 0 q, (WithLp.ofLp y).2 0 q)) =ᵐ[μ]
      fun q => WithLp.toLp 2 (val 0 r q, val 2 (sd F₀) q) := by
    filter_upwards [hR z, hZero] with q hq hq₀
    exact hq.trans ((congrArg (nativeFirstRows (preferredOrientationSign G q)) hq₀).trans
      ((same_original_bracket_block_has_the_same_actual_native_point_rows S block hBlock Δ w q).trans
        (literal_model_rows E J g Comm hComm ASDDomains.coefficientDimension ASDDomains.coefficientBasis Δ w q)))
  have hScale (q : M) : sd F q = φ q • sd F₀ q := by
    change (nativeSelfDualLinear G g q (ASDAdjoint.Fiber E q) (φ q • F₀ q)).toContinuousMultilinearMap =
      φ q • (nativeSelfDualLinear G g q (ASDAdjoint.Fiber E q) (F₀ q)).toContinuousMultilinearMap
    rw [map_smul]
    rfl
  have hVal (p : ℕ) (T : Tensor p) (q : M) :
      CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g
        ASDDomains.coefficientBasis (fun _ => 1) T q = val p T q := by
    ext i
    simp [CovariantWeakSobolev.weightedTensor, CFCMetricReadout.originalTensorReadout, val]
  let eval (q : M) (s : E.Fiber q) : ASDAdjoint.Fiber E q →L[ℝ] E.Fiber q :=
    (ContinuousLinearMap.apply ℝ (E.Fiber q) s).comp (ASDAdjoint.AdjointFiber.realEndInclusion (E.Fiber q))
  have hDiff (q : M) (e f : Tan q) (s : E.Fiber q) :
      eval q s (Comm q (Δ q ![e]) ((var v) q ![f])) =
        dv b (var v) q e f s - dv a (var v) q e f s := by
    change eval q s (Comm q (b q ![e] - a q ![e]) ((var v) q ![f])) = _
    simp only [map_sub, sub_apply]
    change ASDAdjoint.AdjointFiber.toEnd _ (Comm q (b q ![e]) ((var v) q ![f])) s -
      ASDAdjoint.AdjointFiber.toEnd _ (Comm q (a q ![e]) ((var v) q ![f])) s =
      ASDLinearization.covariantAction E J g S.reference D b (var v) q e f s -
        ASDLinearization.covariantAction E J g S.reference D a (var v) q e f s
    rw [hComm, hComm]
    unfold ASDLinearization.covariantAction
    abel
  have hWeightedDiff (q : M) (e f : Tan q) (s : E.Fiber q) :
      φ q • eval q s (Comm q (Δ q ![e]) (w q ![f])) =
        dv b (var v) q e f s - dv a (var v) q e f s := by
    rw [← hDiff q e f s]
    change φ q • eval q s (Comm q (Δ q ![e]) (w q ![f])) =
      eval q s (Comm q (Δ q ![e]) (φ q • w q ![f]))
    simp only [map_smul]
  refine ⟨u₀, u₂, r₀, F, rfl, ?_, ?_, ?_, ?_⟩
  · change (fun q => CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g
      ASDDomains.coefficientBasis (fun _ => 1) r₀ q) =ᵐ[μ]
      fun q => φ q • (WithLp.ofLp y).1 0 q
    filter_upwards [hRows] with q hq
    have hq₀ := congrArg (fun t : NativePointRows => (WithLp.ofLp t).1) hq
    change (WithLp.ofLp y).1 0 q = val 0 r q at hq₀
    rw [hVal, hq₀]
    exact map_smul (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis) _ _
  · change (fun q => CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g
      ASDDomains.coefficientBasis (fun _ => 1) (sd F) q) =ᵐ[μ]
      fun q => φ q • (WithLp.ofLp y).2 0 q
    filter_upwards [hRows] with q hq
    have hq₂ := congrArg (fun t : NativePointRows => (WithLp.ofLp t).2) hq
    change (WithLp.ofLp y).2 0 q = val 2 (sd F₀) q at hq₂
    rw [hVal, hq₂]
    change CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel g q
      ASDDomains.coefficientBasis (sd F q) = φ q • val 2 (sd F₀) q
    rw [hScale, map_smul]
  · apply Eventually.of_forall
    intro q s
    let e := CovariantSobolev.tangentFrame (n := 4) q
    let K := (CovariantSobolev.metricGram g q)⁻¹
    change eval q s (φ q • ∑ i : Fin 4, ∑ j : Fin 4, K i j • Comm q (Δ q ![e i]) (w q ![e j])) = _
    calc
      _ = ∑ i : Fin 4, ∑ j : Fin 4, K i j • (φ q • eval q s (Comm q (Δ q ![e i]) (w q ![e j]))) := by
        simp only [map_smul, map_sum, Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => smul_comm _ _ _
      _ = _ := by
        simp only [hWeightedDiff, cod, dv, ASDLinearization.negativeCodifferentialAction, e, K,
          smul_sub, Finset.sum_sub_distrib]
  · apply Eventually.of_forall
    intro q e f s
    change eval q s (φ q • exteriorRow (Comm q) (Δ q) (w q) ![e,f]) = _
    rw [exteriorRow_read, map_smul, map_sub, smul_sub,
      hWeightedDiff q e f s, hWeightedDiff q f e s]
    abel

end KnotHolonomy.ProofExecution20261113.OriginalASDUnitBackgroundDifferenceSuppliesItsActualHighShearRows
