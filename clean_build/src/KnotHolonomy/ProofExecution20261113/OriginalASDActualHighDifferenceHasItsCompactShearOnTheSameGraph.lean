import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherRealizationAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherHodgeWeightedJets
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeProjectionRows
import KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference
import KnotHolonomy.ProofExecution20261113.OriginalASDUnweightedEndpointBracketKeepsItsActualHighestBackgroundJet
import KnotHolonomy.ProofExecution20261113.OriginalASDUnitBackgroundDifferenceSuppliesItsActualHighShearRows
import KnotHolonomy.ProofExecution20261113.OriginalASDHighTargetIsDeterminedByItsActualZeroRows
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeBackgroundDifferenceActsCompactlyOnTheSameHighJets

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

namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualHighDifferenceHasItsCompactShearOnTheSameGraph
universe u

def ExpectedWholeB2281 : Prop :=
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
  ∀ (reducible : Bool → Prop), S.EndWeightConditions reducible →
  (∀ a : M, Measurable fun q : M =>
    Trivialization.continuousLinearMapAt ℝ
        (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q) q ∘SL
      Trivialization.symmL ℝ
        (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a) q) →
  (∀ a : M, Measurable fun q : M =>
    Trivialization.continuousLinearMapAt ℝ
        (trivializationAt (Model 4) (TangentSpace (𝓡 4)) a) q ∘SL
      Trivialization.symmL ℝ
        (trivializationAt (Model 4) (TangentSpace (𝓡 4)) q) q) →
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
      (∀ d : U, IsCompactOperator (C d : P → Q)) ∧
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

set_option linter.style.haveILetI false

open OriginalASDRegularSourcePRO002HigherNativeTargetReturn
open OriginalASDRegularSourcePRO002HigherNativeProjectionReads
open OriginalASDRegularSourcePRO002HigherOriginalBracketRows
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules

open private preferredOrientationSign literal_model_rows traceRow exteriorRow exteriorRow_read
  nativeSelfDualLinear from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference

/-- The compact bracket on the original completed source has the same physical
trace and self-dual rows as the original high difference on the original core. -/
theorem the_same_original_asd_actual_high_difference_has_its_compact_shear_on_the_same_graph :
    ExpectedWholeB2281.{u} := by
  intro K disk ν omega S G M
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace M := borel M
  intro E J g D μ m φ Tensor Tan X Y Core jet var cod dv Sob Phys U enc J0 J2 L2 Y1
    reducible hWeight hAdj hTan hGeom q₀ Q₁ hQ₁ IY targetFrame hFrame P Q hP hQ
  let _ : ∀ q : M, NormedAddCommGroup (E.Fiber q) := fun q => E.normedFiber q
  let _ : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) := fun q => E.hermitianFiber q
  let _ : ∀ q : M, NormedSpace ℝ (E.Fiber q) := fun q => E.realNormedFiber q
  let _ : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) := fun q => E.scalarTower q
  let _ : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) := fun q => ASDAdjoint.fiberFiniteDimensional E q
  let _ : ∀ q : M, CompleteSpace (E.Fiber q) := fun q => ASDAdjoint.fiberCompleteSpace E q
  have hRescaling := hWeight.1
  have hPositive (q : M) : 0 < φ q := (hRescaling.2.1 q).1
  obtain ⟨C, hC⟩ := OriginalASDUnitBackgroundDifferenceSuppliesItsActualHighShearRows.the_same_original_unit_background_difference_supplies_its_actual_high_shear_rows S hGeom q₀ Q₁ hQ₁ IY targetFrame hFrame P Q hP hQ
  let Xn := originalNativeSobolevSubmodule S
  have hNative (p k : ℕ) :
      (Xn p k : Set (ASDDomains.JetSpace μ p k)) =
        ASDDomains.SobolevJetSet E J S.atlas g μ S.reference.val.val D p k :=
    originalNativeSobolevSubmodule_has_exactly_the_original_carrier S p k
  let Z := Xn 2 (m - 1)
  let encNative (p k : ℕ) (x : Xn p k) :
      ASDDomains.Sobolev E J S.atlas g μ S.reference.val.val D p k :=
    ⟨x.val, by
      rw [← hNative p k]
      exact x.property⟩
  have hm : 4 ≤ m := hGeom.order_admissible
  have hlt : m - 1 < m := by omega
  obtain ⟨B, block, hBlock, hCoreBlock, hPhysical⟩ :=
    OriginalASDUnweightedEndpointBracketKeepsItsActualHighestBackgroundJet.the_same_original_unweighted_endpoint_bracket_has_its_core_and_physical_values
        S hGeom q₀ Xn hNative 1 1 (m - 1) m (m - 1) le_rfl hlt hm
  obtain ⟨R, hR⟩ :=
    same_actual_all_order_hodge_rows_supply_the_original_high_target_return S hGeom
      (OriginalASDRegularSourcePRO002HigherHodgeWeightedJets.same_physical_selfdual_antisym_has_all_original_weighted_jet_rows S hGeom)
      Q₁ hQ₁ IY targetFrame hFrame m Z (hNative 2 (m - 1)) Q hQ
  let IX : P ≃L[ℝ] Xn 1 m := ContinuousLinearEquiv.ofEq _ _
    (SetLike.coe_injective (hP.trans (hNative 1 m).symm))
  let pre : (Xn 1 m →L[ℝ] Z) →L[ℝ] P →L[ℝ] Z :=
    (ContinuousLinearMap.compL ℝ P (Xn 1 m) Z).flip IX.toContinuousLinearMap
  let post : (P →L[ℝ] Z) →L[ℝ] P →L[ℝ] Q := ContinuousLinearMap.compL ℝ P Z Q R
  let Cc : U →L[ℝ] P →L[ℝ] Q := post.comp (pre.comp B)
  have hCCompact (d : U) : IsCompactOperator (Cc d : P → Q) :=
    ((OriginalASDNativeBackgroundDifferenceActsCompactlyOnTheSameHighJets.the_original_asd_native_background_difference_acts_compactly_on_the_same_high_jets S hGeom hAdj hTan B block hBlock hCoreBlock d).comp_clm
      IX.toContinuousLinearMap).clm_comp R
  obtain ⟨read, hRead, _, hFaith⟩ :=
    OriginalASDHighTargetIsDeterminedByItsActualZeroRows.the_original_asd_high_target_is_determined_by_its_actual_zero_rows
      S hGeom m P Q hP hQ
  obtain ⟨Comm, hComm, _, _⟩ :=
    OriginalASDLinearizationHasItsActualPointwiseNativeRows.the_original_weighted_variation_has_actual_trace_and_exterior_rows_on_its_core S
  let val (p : ℕ) (T : Tensor p) (q : M) :=
    CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis (T q)
  let sd (H : ASDClosedGraph.TwoForm E) : Tensor 2 := fun q =>
    (ASDClosedGraph.selfDualPart E g H q).toContinuousMultilinearMap
  have hVal (p : ℕ) (T : Tensor p) (q : M) :
      CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g
        ASDDomains.coefficientBasis (fun _ => 1) T q = val p T q := by
    ext i
    simp [CovariantWeakSobolev.weightedTensor, CFCMetricReadout.originalTensorReadout, val]
  let eval (q : M) (s : E.Fiber q) : ASDAdjoint.Fiber E q →L[ℝ] E.Fiber q :=
    (ContinuousLinearMap.apply ℝ (E.Fiber q) s).comp (ASDAdjoint.AdjointFiber.realEndInclusion (E.Fiber q))
  have hSame (a b : Tensor 1) (d : U)
      (hDelta : ASDDomains.PhysicalRealization E J S.atlas g μ S.reference.val.val D 1 (m-1)
        (fun _ => 1) (enc d) (fun q => b q - a q)) : C d = Cc d := by
    apply hFaith (C d) (Cc d)
    intro v x hx
    obtain ⟨u₀, u₂, r₀, F, hCxy, hPhys₀, hPhys₂, hReadTrace, hReadExterior⟩ :=
      hC a b d hDelta v x hx
    let Δ : Tensor 1 := fun q => b q - a q
    let w : Tensor 1 := v.val.val
    let z : Z := B d (IX x)
    let y : Y := (R z : Y)
    let r : Tensor 0 := fun q =>
      traceRow (Comm q) (CovariantSobolev.tangentFrame q) (CovariantSobolev.metricGram g q)⁻¹ (Δ q) (w q)
    let F₀ : ASDClosedGraph.TwoForm E := fun q => exteriorRow (Comm q) (Δ q) (w q)
    have hCore := same_original_core_has_its_literal_unweighted_physical_realization
      S 1 m v (encNative 1 m (IX x)) hx
    have hZero := same_original_unweighted_physical_realization_has_its_actual_zero_read
      S 2 (m - 1) (encNative 2 (m - 1) z) (block Δ w)
      (hPhysical d (IX x) Δ w hDelta hCore)
    have hRows : (fun q => WithLp.toLp 2 ((WithLp.ofLp y).1 0 q, (WithLp.ofLp y).2 0 q)) =ᵐ[μ]
        fun q => WithLp.toLp 2 (val 0 r q, val 2 (sd F₀) q) := by
      filter_upwards [hR z, hZero] with q hq hq₀
      exact hq.trans ((congrArg (nativeFirstRows (preferredOrientationSign G q)) hq₀).trans
        ((same_original_bracket_block_has_the_same_actual_native_point_rows S block hBlock Δ w q).trans
          (literal_model_rows E J g Comm hComm ASDDomains.coefficientDimension ASDDomains.coefficientBasis Δ w q)))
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
    have hTrace (q : M) (s : E.Fiber q) :
        ASDAdjoint.AdjointFiber.toEnd _ ((φ q • r q) (fun i => Fin.elim0 i)) s =
          cod b (var v) q s - cod a (var v) q s := by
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
    have hExterior (q : M) (e f : Tan q) (s : E.Fiber q) :
        ASDAdjoint.AdjointFiber.toEnd _ ((φ q • F₀ q) ![e,f]) s =
          (dv b (var v) q e f s - dv b (var v) q f e s) -
          (dv a (var v) q e f s - dv a (var v) q f e s) := by
      change eval q s (φ q • exteriorRow (Comm q) (Δ q) (w q) ![e,f]) = _
      rw [exteriorRow_read, map_smul, map_sub, smul_sub,
        hWeightedDiff q e f s, hWeightedDiff q f e s]
      abel
    rw [hRead (C d x), hRead (Cc d x), hCxy]
    change (fun q => WithLp.toLp 2 (u₀.val 0 q, u₂.val 0 q)) =ᵐ[μ]
      fun q => WithLp.toLp 2 ((WithLp.ofLp y).1 0 q, (WithLp.ofLp y).2 0 q)
    change (fun q => CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g
      ASDDomains.coefficientBasis (fun _ => 1) r₀ q) =ᵐ[μ] (fun q => φ q • u₀.val 0 q) at hPhys₀
    change (fun q => CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g
      ASDDomains.coefficientBasis (fun _ => 1) (sd F) q) =ᵐ[μ]
      (fun q => φ q • u₂.val 0 q) at hPhys₂
    filter_upwards [hRows, hPhys₀, hPhys₂, hReadTrace, hReadExterior] with q hr hp₀ hp₂ ht he
    have hSameTrace : r₀ q = φ q • r q := by
      apply ContinuousMultilinearMap.ext
      intro v₀
      have hv₀ : v₀ = (fun i => Fin.elim0 i) := Subsingleton.elim _ _
      rw [hv₀]
      apply Subtype.ext
      apply ContinuousLinearMap.ext
      intro s
      exact (ht s).trans (hTrace q s).symm
    have hSameExterior : F q = φ q • F₀ q := by
      apply ContinuousAlternatingMap.ext
      intro v₂
      have hv₂ : ![v₂ 0, v₂ 1] = v₂ := by
        funext i
        fin_cases i <;> rfl
      rw [← hv₂]
      apply Subtype.ext
      apply ContinuousLinearMap.ext
      intro s
      exact (he (v₂ 0) (v₂ 1) s).trans (hExterior q (v₂ 0) (v₂ 1) s).symm
    have hSameSD : sd F q = φ q • sd F₀ q := by
      change (nativeSelfDualLinear G g q (ASDAdjoint.Fiber E q) (F q)).toContinuousMultilinearMap =
        φ q • (nativeSelfDualLinear G g q (ASDAdjoint.Fiber E q) (F₀ q)).toContinuousMultilinearMap
      rw [hSameExterior, map_smul]
      rfl
    have hr₀ : (WithLp.ofLp y).1 0 q = val 0 r q :=
      congrArg (fun row : NativePointRows => (WithLp.ofLp row).1) hr
    have hr₂ : (WithLp.ofLp y).2 0 q = val 2 (sd F₀) q :=
      congrArg (fun row : NativePointRows => (WithLp.ofLp row).2) hr
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · change u₀.val 0 q = (WithLp.ofLp y).1 0 q
      apply smul_right_injective _ (ne_of_gt (hPositive q))
      calc
        φ q • u₀.val 0 q = val 0 r₀ q := hp₀.symm.trans (hVal 0 r₀ q)
        _ = φ q • val 0 r q :=
          (congrArg (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel g q
            ASDDomains.coefficientBasis) hSameTrace).trans (map_smul _ _ _)
        _ = φ q • (WithLp.ofLp y).1 0 q := congrArg (fun z : J0 => φ q • z) hr₀.symm
    · change u₂.val 0 q = (WithLp.ofLp y).2 0 q
      apply smul_right_injective _ (ne_of_gt (hPositive q))
      calc
        φ q • u₂.val 0 q = val 2 (sd F) q := hp₂.symm.trans (hVal 2 (sd F) q)
        _ = φ q • val 2 (sd F₀) q :=
          (congrArg (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel g q
            ASDDomains.coefficientBasis) hSameSD).trans (map_smul _ _ _)
        _ = φ q • (WithLp.ofLp y).2 0 q := congrArg (fun z : J2 => φ q • z) hr₂.symm
  refine ⟨Cc, hCCompact, ?_⟩
  intro a b d hDelta
  rw [← hSame a b d hDelta]
  exact hC a b d hDelta

end KnotHolonomy.ProofExecution20261113.OriginalASDActualHighDifferenceHasItsCompactShearOnTheSameGraph
