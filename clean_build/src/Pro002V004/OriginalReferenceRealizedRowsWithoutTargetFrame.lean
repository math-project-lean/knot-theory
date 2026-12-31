import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherCompletedPhysicalRows

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002RealizationIntrinsicPairings
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDRegularSourcePRO002RealizationConnectionSpan
open OriginalASDRegularSourcePRO002RealizationNormalizedFirstTensor
open OriginalASDRegularSourcePRO002RealizationNormalizedRowNorm
open OriginalASDRegularSourcePRO002RealizationSmoothDifferential
open OriginalASDRegularSourcePRO002RealizationSmoothLowRows
open OriginalASDRegularSourcePRO002RealizationReferenceRows
open OriginalASDRegularSourcePRO002HigherCompletedLowRows
open scoped Topology ContDiff Manifold ENNReal BigOperators InnerProductSpace
open private preferredOrientationSign nativeSelfDualLinear from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 100000

namespace Pro002V004.OriginalReferenceRealizedRowsWithoutTargetFrame
universe u

/-- A member already in the actual reference core graph retains its actual
trace and self-dual exterior rows. No coordinate realization of the target
is needed: the graph's physical witnesses determine these rows directly. -/
private theorem same_reference_core_graph_has_its_native_two_term_rows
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
    let φ := S.weight
    let μ := S.measure
    let XT := ASDLinearization.SourceSpace μ 1
    let YT := ASDLinearization.TargetSpace μ 1
    let Core := ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
      μ S.reference S.nativeAdjoint 1
    let jet := ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric μ
      S.reference.val.val S.nativeAdjoint 1 1
    let d : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ :=
      fun q => (φ q)⁻¹ • mfderiv (𝓡 4) 𝓘(ℝ,ℝ) φ q
    let R := fun (y : YT) (q : P) => WithLp.toLp 2
      ((WithLp.ofLp y).1 0 q, (WithLp.ofLp y).2 0 q)
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ →
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q => (φ q)⁻¹) →
    (∀ q, 0 < φ q) →
    ∀ (w : XT × YT),
      w ∈ ASDLinearization.CoreGraph S.bundle S.adjoint S.atlas S.metricData.metric
        μ S.reference S.nativeAdjoint 1 φ 0 →
      (fun q => R w.2 q) =ᵐ[μ] fun q =>
        nativeFirstRows (preferredOrientationSign G q) (w.1 (1 : Fin 2) q) +
          actualOriginalCutoffRows (preferredOrientationSign G q)
            (fun i => d q (CovariantSobolev.metricFrame S.metricData.metric q i))
              (w.1 (0 : Fin 2) q) := by
  classical
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro φ μ XT YT Core jet d R hφ hiφ hpos w hw
  rcases hw with ⟨b,u0,u2,r0,r2,F,hIn,hOut,_hY,hP0,hP2,hExterior,hDiv,hSD⟩
  obtain ⟨Tb,Tn,hTb,hTn,hTbval,hTnval,hProduct⟩ :=
    same_weight_has_the_actual_smooth_normalized_first_tensor
      S hGeom φ hφ hiφ hpos b.val.val b.val.property.1
  obtain ⟨T,r0',F',_hT,hTval,hTrace,hExteriorValue,hExterior',hDiv'⟩ :=
    the_same_reference_core_has_its_actual_smooth_differential_rows S hφ b
  let val := fun (p : ℕ) (A : ASDAdjoint.CovariantTensor S.bundle p) (q : P) =>
    CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
      S.metricData.metric q ASDDomains.coefficientBasis (A q)
  let r2' : ASDAdjoint.CovariantTensor S.bundle 2 := fun q =>
    (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric F' q).toContinuousMultilinearMap
  let rn : P → NativePointRows := fun q =>
    nativeFirstRows (preferredOrientationSign G q) (val 2 Tn q)
  have hNormalize (q : P) : Tn q = (φ q)⁻¹ • T q := by
    apply ContinuousMultilinearMap.ext
    intro v
    rw [hTnval]
    change (φ q)⁻¹ • CovariantSobolev.jetAt ASDAdjoint.AdjointModel
      S.metricData.metric S.nativeAdjoint.val (fun z => φ z • b.val.val z) 1 q v =
        (φ q)⁻¹ • T q v
    rw [hTval]
    rfl
  have hReferenceRow (q : P) :
      nativeFirstRows (preferredOrientationSign G q) (val 2 T q) =
        WithLp.toLp 2 (val 0 r0' q,val 2 r2' q) := by
    dsimp only [r2']
    rw [hTrace,hExteriorValue]
    exact same_native_first_rows_are_the_actual_trace_and_selfdual_exterior S T q
  have hPhysicalRead (q : P) : rn q = WithLp.toLp 2
      ((φ q)⁻¹ • val 0 r0' q,(φ q)⁻¹ • val 2 r2' q) := by
    change nativeFirstRows (preferredOrientationSign G q)
      (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
        S.metricData.metric q ASDDomains.coefficientBasis (Tn q)) = _
    rw [hNormalize,map_smul,map_smul]
    exact congrArg (fun z : NativePointRows => (φ q)⁻¹ • z) (hReferenceRow q)
  have to_read (p : ℕ) (A : ASDAdjoint.CovariantTensor S.bundle p) (q : P) :
      CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
        ASDDomains.coefficientBasis (fun _ => 1) A q = val p A q := by
    simp [CovariantWeakSobolev.weightedTensor,CFCMetricReadout.originalTensorReadout,val]
  have hZero := (b.val.property.2 (0 : Fin 2)).coeFn_toLp
  have hFirst := (b.val.property.2 (1 : Fin 2)).coeFn_toLp
  filter_upwards [hExterior,hExterior',hDiv,hSD,hP0,hP2,hZero,hFirst] with
    q hExt hExt' hDivq hSDq hP0q hP2q hZeroq hFirstq
  have hR0 : r0 q = r0' q := by
    apply ContinuousMultilinearMap.ext
    intro v
    have hv : v = 0 := Subsingleton.elim _ _
    rw [hv]
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro s
    have hz : (0 : Fin 0 → TangentSpace (𝓡 4) q) = Fin.elim0 := Subsingleton.elim _ _
    change ASDAdjoint.AdjointFiber.toEnd _ (r0 q 0) s =
      ASDAdjoint.AdjointFiber.toEnd _ (r0' q 0) s
    calc
      _ = ASDLinearization.negativeCodifferentialAction S.bundle S.adjoint
          S.metricData.metric S.reference S.nativeAdjoint 0
          (ASDLinearization.physicalVariation S.bundle S.adjoint S.atlas S.metricData.metric
            μ S.reference S.nativeAdjoint 1 φ b) q s := by
        simpa only [← hz] using hDivq s
      _ = _ := (hDiv' q s).symm
  have hF : F q = F' q := by
    apply ContinuousAlternatingMap.ext
    intro v
    have hv : v = ![v 0,v 1] := by funext i; fin_cases i <;> rfl
    rw [hv]
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro s
    exact (hExt (v 0) (v 1) s).trans (hExt' (v 0) (v 1) s).symm
  have hR2 : r2 q = r2' q := by
    rw [hSDq]
    exact congrArg ContinuousAlternatingMap.toContinuousMultilinearMap
      (congrArg (nativeSelfDualLinear G S.metricData.metric q (ASDAdjoint.Fiber S.bundle q)) hF)
  have h0' : val 0 r0 q = φ q • (u0.val (0 : Fin 1) q) := by
    simpa only [to_read,ASDDomains.zeroJet] using hP0q
  have h2' : val 2 r2 q = φ q • (u2.val (0 : Fin 1) q) := by
    simpa only [to_read,ASDDomains.zeroJet] using hP2q
  have h0 : u0.val (0 : Fin 1) q = (φ q)⁻¹ • val 0 r0' q := by
    have he := congrArg (fun a : NativeCoordinate 0 => (φ q)⁻¹ • a) h0'
    rw [smul_smul,inv_mul_cancel₀ (ne_of_gt (hpos q)),one_smul] at he
    exact he.symm.trans (congrArg (fun A => (φ q)⁻¹ •
      CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
        S.metricData.metric q ASDDomains.coefficientBasis A) hR0)
  have h2 : u2.val (0 : Fin 1) q = (φ q)⁻¹ • val 2 r2' q := by
    have he := congrArg (fun a : NativeCoordinate 2 => (φ q)⁻¹ • a) h2'
    rw [smul_smul,inv_mul_cancel₀ (ne_of_gt (hpos q)),one_smul] at he
    exact he.symm.trans (congrArg (fun A => (φ q)⁻¹ •
      CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
        S.metricData.metric q ASDDomains.coefficientBasis A) hR2)
  have hTarget : R w.2 q = rn q := by
    rw [hOut]
    change WithLp.toLp 2 (u0.val (0 : Fin 1) q,u2.val (0 : Fin 1) q) = rn q
    rw [h0,h2]
    exact (hPhysicalRead q).symm
  rw [hTarget,hIn]
  change (jet b) (0 : Fin 2) q = _ at hZeroq
  change (jet b) (1 : Fin 2) q = _ at hFirstq
  rw [hZeroq,hFirstq]
  exact same_normalized_first_rows_are_the_actual_two_jet_formula
    S d b.val.val Tb Tn hTbval hProduct q

/-- Original graph closure transports the actual two native reference rows
to every realized low source vector, with no target frame or IY premise. -/
theorem same_original_reference_realization_has_its_actual_native_two_term_rows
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
        S.metricData.metric μ S.reference S.nativeAdjoint 1),
    ∀ (Pref : SX →L[ℝ] TY),
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
        μ S.reference S.nativeAdjoint 1 S.weight 0 SX TY Pref →
      ∀ x : SX,
        (fun q => WithLp.toLp 2
          ((WithLp.ofLp (Pref x : YT)).1 0 q, (WithLp.ofLp (Pref x : YT)).2 0 q)) =ᵐ[μ]
        fun q =>
          nativeFirstRows (preferredOrientationSign G q) ((x : XT) (1 : Fin 2) q) +
            actualOriginalCutoffRows (preferredOrientationSign G q)
              (fun i => d q (CovariantSobolev.metricFrame S.metricData.metric q i))
                ((x : XT) (0 : Fin 2) q) := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro μ XT YT d isR hRegular endRegion hOpen hRegion SX TY hTY Pref hPref x
  let CG := ASDLinearization.CoreGraph S.bundle S.adjoint S.atlas S.metricData.metric
    μ S.reference S.nativeAdjoint 1 S.weight 0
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
           (LinearMap.fst ℝ _ _)))

  have hA (q : P) : Continuous (A q) := (A q).continuous_of_finiteDimensional
  have hClosed := same_four_L2_slots_keep_their_pointwise_continuous_relation_closed
    μ J0 J1 R0 R2 A hA
  obtain ⟨_hEnd,hpos,hφ,hiφ,_hAll⟩ :=
    OriginalASDRegularSourcePRO002Realizations.regular_source_has_the_actual_all_order_weight_and_reciprocal_bounds
      S hGeom isR hRegular endRegion hOpen hRegion
  have hFormula := same_reference_core_graph_has_its_native_two_term_rows S hGeom hφ hiφ hpos
  have hCore : CG ⊆ {w : XT × YT | ∀ᵐ q ∂μ,
      (R0 w.2 q,R2 w.2 q) = A q (J0 w.1 q,J1 w.1 q)} := by
    intro w hw
    filter_upwards [hFormula w hw] with q hq
    exact congrArg (WithLp.ofLp (p := 2)) hq
  have hGraph : Set.range (fun z : SX => ((z : XT),(Pref z : YT))) = closure CG := hPref.2.2.2.2
  have hAt : ((x : XT),(Pref x : YT)) ∈ closure CG := by
    rw [← hGraph]
    exact ⟨x,rfl⟩
  have hx := closure_minimal hCore hClosed hAt
  filter_upwards [hx] with q hq
  exact (WithLp.equiv 2 _).injective hq

end Pro002V004.OriginalReferenceRealizedRowsWithoutTargetFrame
end
