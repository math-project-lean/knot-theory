import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002LowRealizations
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherClosedFibers
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherWeakEquationBridge

-- Preserved fragment namespace: OriginalASDRegularSourcePRO002HigherCompletedLowRows
noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002RealizationIntrinsicPairings
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDRegularSourcePRO002RealizationConnectionSpan
open scoped Topology ContDiff Manifold ENNReal BigOperators InnerProductSpace
open private preferredOrientationSign from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 100000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherCompletedLowRows
universe u

/-- A pointwise continuous linear row relation is closed in the same four
Lp slots. Joint measurability of its coefficient family is unnecessary. -/
theorem same_four_L2_slots_keep_their_pointwise_continuous_relation_closed
    {P X Y U0 U1 V0 V2 : Type*} [MeasurableSpace P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup U0] [NormedSpace ℝ U0]
    [NormedAddCommGroup U1] [NormedSpace ℝ U1]
    [NormedAddCommGroup V0] [NormedSpace ℝ V0]
    [NormedAddCommGroup V2] [NormedSpace ℝ V2]
    (μ : Measure P)
    (J0 : X →L[ℝ] Lp U0 2 μ) (J1 : X →L[ℝ] Lp U1 2 μ)
    (R0 : Y →L[ℝ] Lp V0 2 μ) (R2 : Y →L[ℝ] Lp V2 2 μ)
    (A : P → (U0 × U1) →ₗ[ℝ] (V0 × V2))
    (hA : ∀ q, Continuous (A q)) :
    IsClosed {z : X × Y | ∀ᵐ q ∂μ,
      (R0 z.2 q, R2 z.2 q) = A q (J0 z.1 q, J1 z.1 q)} := by
  refine IsSeqClosed.isClosed ?_
  intro z w hz hw
  have h0 := ((J0.continuous.comp continuous_fst).tendsto w).comp hw
  have h1 := ((J1.continuous.comp continuous_fst).tendsto w).comp hw
  have h2 := ((R0.continuous.comp continuous_snd).tendsto w).comp hw
  have h3 := ((R2.continuous.comp continuous_snd).tendsto w).comp hw
  obtain ⟨n0,hn0,h0ae⟩ := (tendstoInMeasure_of_tendsto_Lp h0).exists_seq_tendsto_ae
  obtain ⟨n1,hn1,h1ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (h1.comp hn0.tendsto_atTop)).exists_seq_tendsto_ae
  have hN01 := hn0.tendsto_atTop.comp hn1.tendsto_atTop
  obtain ⟨n2,hn2,h2ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (h2.comp hN01)).exists_seq_tendsto_ae
  have hN012 := hN01.comp hn2.tendsto_atTop
  obtain ⟨n3,hn3,h3ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (h3.comp hN012)).exists_seq_tendsto_ae
  filter_upwards [h0ae,h1ae,h2ae,h3ae,ae_all_iff.2 hz] with q hq0 hq1 hq2 hq3 hall
  have h0q := hq0.comp (hn1.tendsto_atTop.comp (hn2.tendsto_atTop.comp hn3.tendsto_atTop))
  have h1q := hq1.comp (hn2.tendsto_atTop.comp hn3.tendsto_atTop)
  have h2q := hq2.comp hn3.tendsto_atTop
  have hLeft := h2q.prodMk_nhds hq3
  have hRight := (hA q).continuousAt.tendsto.comp (h0q.prodMk_nhds h1q)
  apply tendsto_nhds_unique hLeft
  exact hRight.congr' (Eventually.of_forall fun n => (hall (n0 (n1 (n2 (n3 n))))).symm)

/-- The same graph-closure argument retains the complete original native
three-term Pa row on every low source vector. It does not use a smooth
representative of the vector, source full support, or a right parametrix. -/
theorem same_original_realized_low_solution_has_its_actual_native_three_term_rows
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    let μ := S.measure
    let XT := ASDLinearization.SourceSpace μ 1
    let YT := ASDLinearization.TargetSpace μ 1
    let Y := Lp (EuclideanSpace ℝ (Fin 12)) 2 μ
    let d : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ :=
      fun q => (S.weight q)⁻¹ • mfderiv (𝓡 4) 𝓘(ℝ,ℝ) S.weight q
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
      ∀ (endRegion : Bool → Set P),
        (∀ e, IsOpen (endRegion e)) →
        (∀ e p, p ∈ endRegion e ↔
          ∃ (z : KnotHolonomy.Dots.Development.ImmersedCobordism.UnitS3 × Completion.PositiveTime)
            (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
            1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = p) →
    ∀ (SX : Submodule ℝ XT) (TY : Submodule ℝ YT)
      (hTY : (TY : Set YT) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
        S.metricData.metric μ S.reference S.nativeAdjoint 1)
      (IY : Y ≃L[ℝ] TY)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      (∀ f : Y,
        (fun q => WithLp.toLp 2
          ((WithLp.ofLp (IY f : YT)).1 0 q, (WithLp.ofLp (IY f : YT)).2 0 q))
          =ᵐ[μ] fun q => targetFrame q (f q)) →
    ∀ (a : ASDAdjoint.CovariantTensor S.bundle 1) (L : SX →L[ℝ] TY),
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
        μ S.reference S.nativeAdjoint 1 S.weight a SX TY L →
      ∀ x : SX,
        (fun q => WithLp.toLp 2
          ((WithLp.ofLp (L x : YT)).1 0 q, (WithLp.ofLp (L x : YT)).2 0 q)) =ᵐ[μ]
        fun q =>
          nativeFirstRows (preferredOrientationSign G q) ((x : XT) (1 : Fin 2) q) +
            actualOriginalCutoffRows (preferredOrientationSign G q)
              (fun i => d q (CovariantSobolev.metricFrame S.metricData.metric q i))
                ((x : XT) (0 : Fin 2) q) +
            actualOriginalBracketRows (preferredOrientationSign G q)
              (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
                S.metricData.metric q ASDDomains.coefficientBasis (a q))
              ((x : XT) (0 : Fin 2) q) := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro μ XT YT Y d isR hRegular endRegion hOpen hRegion SX TY hTY IY targetFrame hRead a L hL x
  let CG := ASDLinearization.CoreGraph S.bundle S.adjoint S.atlas S.metricData.metric
    μ S.reference S.nativeAdjoint 1 S.weight a
  let J0 : XT →L[ℝ] Lp (NativeCoordinate 1) 2 μ :=
    PiLp.proj 2 (fun j : Fin 2 => Lp (CovariantSobolev.JetValue (n := 4)
      (r := ASDDomains.coefficientDimension) 1 j.val) 2 μ) 0
  let J1 : XT →L[ℝ] Lp (NativeCoordinate 2) 2 μ :=
    PiLp.proj 2 (fun j : Fin 2 => Lp (CovariantSobolev.JetValue (n := 4)
      (r := ASDDomains.coefficientDimension) 1 j.val) 2 μ) 1
  let R0 : YT →L[ℝ] Lp (NativeCoordinate 0) 2 μ :=
    (PiLp.proj 2 (fun j : Fin 1 => Lp (CovariantSobolev.JetValue (n := 4)
      (r := ASDDomains.coefficientDimension) 0 j.val) 2 μ) 0).comp (WithLp.fstL 2 ℝ _ _)
  let R2 : YT →L[ℝ] Lp (NativeCoordinate 2) 2 μ :=
    (PiLp.proj 2 (fun j : Fin 1 => Lp (CovariantSobolev.JetValue (n := 4)
      (r := ASDDomains.coefficientDimension) 2 j.val) 2 μ) 0).comp (WithLp.sndL 2 ℝ _ _)
  let A (q : P) : (NativeCoordinate 1 × NativeCoordinate 2) →ₗ[ℝ]
      (NativeCoordinate 0 × NativeCoordinate 2) :=
    (WithLp.linearEquiv 2 ℝ (NativeCoordinate 0 × NativeCoordinate 2)).toLinearMap.comp
      (((nativeFirstRows (preferredOrientationSign G q)).toLinearMap.comp (LinearMap.snd ℝ _ _)) +
       ((actualOriginalCutoffRows (preferredOrientationSign G q)
         (fun i => d q (CovariantSobolev.metricFrame S.metricData.metric q i))).toLinearMap.comp
           (LinearMap.fst ℝ _ _)) +
       ((actualOriginalBracketRows (preferredOrientationSign G q)
         (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
           S.metricData.metric q ASDDomains.coefficientBasis (a q))).toLinearMap.comp
             (LinearMap.fst ℝ _ _)))
  have hA (q : P) : Continuous (A q) := (A q).continuous_of_finiteDimensional
  have hClosed := same_four_L2_slots_keep_their_pointwise_continuous_relation_closed
    μ J0 J1 R0 R2 A hA
  have hFormula := same_original_connection_two_jet_formula_holds_on_its_graph_span
    S hGeom isR hRegular endRegion hOpen hRegion TY hTY IY targetFrame hRead a
  have hCore : CG ⊆ {w : XT × YT | ∀ᵐ q ∂μ,
      (R0 w.2 q,R2 w.2 q) = A q (J0 w.1 q,J1 w.1 q)} := by
    intro w hw
    filter_upwards [hFormula w (Submodule.subset_span hw)] with q hq
    exact congrArg (WithLp.ofLp (p := 2)) hq
  have hGraph : Set.range (fun z : SX => ((z : XT),(L z : YT))) = closure CG := hL.2.2.2.2
  have hAt : ((x : XT),(L x : YT)) ∈ closure CG := by
    rw [← hGraph]
    exact ⟨x,rfl⟩
  have hx := closure_minimal hCore hClosed hAt
  filter_upwards [hx] with q hq
  exact (WithLp.equiv 2 _).injective hq

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherCompletedLowRows

end -- noncomputable section for this fragment

-- Preserved fragment namespace: OriginalASDRegularSourcePRO002HigherRoughPhysicalMultiplier
noncomputable section
open Set Filter Function MeasureTheory
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherAsymmetricPhysicalProducts
open scoped Topology ContDiff ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 100000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherRoughPhysicalMultiplier

/-- The actual asymmetric product at order zero makes a fixed high weak
connection a bounded local L2 multiplier, with its literal pointwise value.
The connection is not replaced by a smooth one. -/
theorem same_higher_weak_connection_has_its_literal_bounded_local_L2_multiplier
    (rA rB rC : ℕ) (x₀ : E4) (R r : ℝ) (hr : 0 < r) (hrR : r < R)
    (hBox : Metric.closedBall x₀ R ⊆
      {x : E4 | ∀ i : Fin 4, WithLp.ofLp x i ∈ Ioo (-Real.pi) Real.pi})
    (U : Set E4) (hU : IsOpen U) (hRU : Metric.closedBall x₀ R ⊆ U)
    (Min : E4 → F rB →L[ℝ] F rB) (Mout : E4 → F rC →L[ℝ] F rC)
    (hMin : ContDiffOn ℝ ∞ Min U) (hMout : ContDiffOn ℝ ∞ Mout U)
    (s : ℕ) (hs : 4 ≤ s) :
    ∃ D > 0, ∀ (T : F rA →L[ℝ] F rB →L[ℝ] F rC)
      (a : FlatJets rA (Metric.ball x₀ R)),
      WeakOrdered rA (Metric.ball x₀ R) s a →
      ∃ B : Lp (F rB) 2 ((volume : Measure E4).restrict (Metric.ball x₀ R)) →L[ℝ]
        Lp (F rC) 2 ((volume : Measure E4).restrict (Metric.ball x₀ r)),
        (∀ u, (fun x => B u x) =ᵐ[(volume : Measure E4).restrict (Metric.ball x₀ r)]
          fun x => Mout x (T (a [] x) (Min x (u x)))) ∧
        ∀ u, ‖B u‖ ≤ D * ‖T‖ * orderedJetSize rA s (Metric.ball x₀ R) a * ‖u‖ := by
  classical
  obtain ⟨D,hD,hProduct⟩ := same_higher_connection_preserves_the_current_physical_weak_order
    rA rB rC x₀ R r hr hrR hBox U hU hRU Min Mout hMin hMout s 0 hs (by omega)
  refine ⟨D,hD,?_⟩
  intro T a ha
  let outer := (volume : Measure E4).restrict (Metric.ball x₀ R)
  let innerM := (volume : Measure E4).restrict (Metric.ball x₀ r)
  let zeroJets (u : Lp (F rB) 2 outer) : FlatJets rB (Metric.ball x₀ R) :=
    fun word => if word = [] then u else 0
  have hZeroWeak (u : Lp (F rB) 2 outer) :
      WeakOrdered rB (Metric.ball x₀ R) 0 (zeroJets u) := by
    intro word i hi
    omega
  have hGet (u : Lp (F rB) 2 outer) := hProduct T a (zeroJets u) ha (hZeroWeak u)
  choose out hWeak hRead hNorm using hGet
  let Bfun (u : Lp (F rB) 2 outer) : Lp (F rC) 2 innerM := out u []
  have hValue (u : Lp (F rB) 2 outer) : (fun x => Bfun u x) =ᵐ[innerM]
      fun x => Mout x (T (a [] x) (Min x (u x))) := by
    simpa only [Bfun,zeroJets,if_pos rfl] using hRead u
  have hRestriction : ae innerM ≤ ae outer :=
    ae_mono (Measure.restrict_mono (Metric.ball_subset_ball hrR.le) le_rfl)
  have hAdd (u v : Lp (F rB) 2 outer) : Bfun (u+v) = Bfun u + Bfun v := by
    apply Lp.ext
    filter_upwards [hValue (u+v),hValue u,hValue v,
      (Lp.coeFn_add u v).filter_mono hRestriction,
      Lp.coeFn_add (Bfun u) (Bfun v)] with x huv hu hv hin hout
    simp only [Pi.add_apply] at hin hout
    rw [huv,hout,hu,hv,hin,map_add,map_add,map_add]
  have hSmul (c : ℝ) (u : Lp (F rB) 2 outer) : Bfun (c • u) = c • Bfun u := by
    apply Lp.ext
    filter_upwards [hValue (c•u),hValue u,
      (Lp.coeFn_smul c u).filter_mono hRestriction,
      Lp.coeFn_smul c (Bfun u)] with x hcu hu hin hout
    simp only [Pi.smul_apply] at hin hout
    rw [hcu,hout,hu,hin,map_smul,map_smul,map_smul]
  let BL : Lp (F rB) 2 outer →ₗ[ℝ] Lp (F rC) 2 innerM :=
    { toFun := Bfun, map_add' := hAdd, map_smul' := hSmul }
  have hSize (u : Lp (F rB) 2 outer) :
      orderedJetSize rB 0 (Metric.ball x₀ R) (zeroJets u) = ‖u‖ := by
    simp [orderedJetSize,zeroJets,Fin.sum_univ_succ]
  have hBound (u : Lp (F rB) 2 outer) :
      ‖BL u‖ ≤ (D * ‖T‖ * orderedJetSize rA s (Metric.ball x₀ R) a) * ‖u‖ := by
    change ‖out u []‖ ≤ (D * ‖T‖ * orderedJetSize rA s (Metric.ball x₀ R) a) * ‖u‖
    have h := hNorm u 0 (fun i : Fin 0 => Fin.elim0 i) (by omega)
    simpa only [List.ofFn_zero,hSize] using h
  let B := BL.mkContinuous (D * ‖T‖ * orderedJetSize rA s (Metric.ball x₀ R) a) hBound
  exact ⟨B,hValue,hBound⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherRoughPhysicalMultiplier

end -- noncomputable section for this fragment
