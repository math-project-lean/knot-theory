import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AxisBodyNativeAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryNativeFirstReturnAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002SignedBodyAssembly

/- BEGIN preserved fragment KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AffineBodyLiteralZero -/
section
noncomputable section
open Set Function Filter MeasureTheory ContinuousLinearMap
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open OriginalASDRegularSourcePRO002NativeBodyPeriodicRead
open OriginalASDRegularSourcePRO002BodyFirstGraphEquivalence
open OriginalASDRegularSourcePRO002BodyNativeReturnCompletion
open OriginalASDMeasuredPRO002AffineBodyFirstReads
open scoped Topology ContDiff ENNReal BigOperators

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

open private affine_chart_transfers_ae from
  KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AxisBodyNativeAssembly

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AffineBodyLiteralZero

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

/-- The completed zero read is the literal cutoff of the same affine Haar
pullback on every vector of the original Riesz graph. Its first reads and
smooth dense representatives are retained from the original construction. -/
theorem same_actual_affine_cutoff_body_reads_its_literal_completed_zero
    (x0 : Model 4) (L : Model 4 ≃L[ℝ] Model 4)
    (hJac : 0 < |LinearMap.det L.toLinearEquiv.toLinearMap|)
    (hMap : Measure.map (fun x : Model 4 => x0 + L x) (volume : Measure (Model 4)) =
      ENNReal.ofReal |LinearMap.det L.toLinearEquiv.toLinearMap|⁻¹ • volume)
    (Q : Set (Model 4)) (hQ : IsCompact Q)
    (hBox : Q ⊆ (fun x : Model 4 => x0 + L x) ''
      {x : Model 4 | ∀ i : Fin 4, x.ofLp i ∈ Ioc (-Real.pi) Real.pi})
    (eta : Model 4 → ℝ) (hEta : ContDiff ℝ ∞ eta)
    (hEtaCompact : HasCompactSupport eta) (hEtaSupport : tsupport eta ⊆ Q)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : BodyValue →L[ℝ] F) :
    let flat := (volume : Measure (Model 4)).restrict Q
    let back := fun x : Model 4 => L.symm (x-x0)
    let theta := fun (c : BodyDenseCoefficients) (x : Model 4) =>
      eta x • B (bodyDenseSmooth c (back x))
    ∃ J : actualRieszFirstBodyGraph →L[ℝ] Lp F 2 flat,
    ∃ W : Fin 4 → actualRieszFirstBodyGraph →L[ℝ] Lp F 2 flat,
      (∀ c, ContDiff ℝ ∞ (theta c)) ∧
      (∀ c, tsupport (theta c) ⊆ Q) ∧
      (∀ c, (fun x => J (actualBodyFourierCoefficients c) x) =ᵐ[flat] theta c) ∧
      (∀ (c : BodyDenseCoefficients) (j : Fin 4),
        (fun x => W j (actualBodyFourierCoefficients c) x) =ᵐ[flat]
          fun x => fderiv ℝ (theta c) x (EuclideanSpace.single j (1 : ℝ))) ∧
      ∀ u : actualRieszFirstBodyGraph,
        (fun x => J u x) =ᵐ[flat]
          fun x => eta x • B (actualRieszFirstBodyValue u (physicalToTorus (back x))) := by
  classical
  intro flat back theta
  obtain ⟨J,W,hSmooth,hSupport,hZero,hFirst⟩ :=
    same_actual_affine_cutoff_body_has_bounded_dense_zero_and_first_reads
      x0 L hJac hMap Q hQ hBox eta hEta hEtaCompact hEtaSupport B
  let coord := fun x : Model 4 => x0 + L x
  let chart := coord ∘ physicalBoxRead
  let chartInv := fun x : Model 4 => physicalToTorus (back x)
  let mass : ℝ := ((2 * Real.pi)^4)⁻¹ *
    |LinearMap.det L.toLinearEquiv.toLinearMap|⁻¹
  obtain ⟨hEmb,hMP,hLeft,hRight,read,ret,hRead,hRet,hRetNorm,hReadNorm,hReadRet,hRetRead⟩ :=
    OriginalASDScalarSameAffineHaarChartReadsAndReturnsItsPhysicalL2.the_same_affine_physical_Haar_chart_has_its_exact_measured_read_and_return
      BodyValue x0 L hJac hMap Q hQ hBox
  have hMass : 0 < mass := mul_pos
    (inv_pos.mpr (pow_pos (mul_pos (by norm_num) Real.pi_pos) _)) (inv_pos.mpr hJac)
  have hPull {P : PeriodicBodyTorus → Prop}
      (hP : ∀ᵐ z ∂(volume : Measure PeriodicBodyTorus), P z) :
      ∀ᵐ x ∂flat, P (chartInv x) :=
    affine_chart_transfers_ae volume Q chart chartInv hEmb (ENNReal.ofReal mass)
      (ne_of_gt (ENNReal.ofReal_pos.mpr hMass)) hMP hLeft P hP
  have hBoxRead (x : Model 4) (hx : x ∈ Q) :
      physicalBoxRead (chartInv x) = back x := by
    have h := congrArg (fun y : Model 4 => L.symm (y-x0)) (hRight x hx)
    change L.symm (x0 + L (physicalBoxRead (chartInv x)) - x0) = back x at h
    simpa only [add_sub_cancel_left,ContinuousLinearEquiv.symm_apply_apply] using h
  let Z : actualRieszFirstBodyGraph →L[ℝ] Lp F 2 flat :=
    ((B.compLpL 2 flat).comp read).comp actualRieszFirstBodyValue
  let Jliteral := (compactScalarL2 (F := F) flat eta hEta.continuous hEtaCompact).comp Z
  have hLiteral (u : actualRieszFirstBodyGraph) :
      (fun x => Jliteral u x) =ᵐ[flat]
        fun x => eta x • B (actualRieszFirstBodyValue u (chartInv x)) := by
    filter_upwards [compactScalarL2_value flat eta hEta.continuous hEtaCompact (Z u),
      B.coeFn_compLpL (read (actualRieszFirstBodyValue u)),
      hRead (actualRieszFirstBodyValue u)] with x hmul hb hr
    change compactScalarL2 flat eta hEta.continuous hEtaCompact (Z u) x = _
    rw [hmul]
    change eta x • B.compLpL 2 flat (read (actualRieszFirstBodyValue u)) x = _
    rw [hb,hr]
    rfl
  have hSame : (J : actualRieszFirstBodyGraph → Lp F 2 flat) = Jliteral := by
    apply same_actual_body_fourier_coefficients_are_dense.equalizer
      J.continuous Jliteral.continuous
    funext c
    apply Lp.ext
    filter_upwards [hZero c,hLiteral (actualBodyFourierCoefficients c),
      hPull (bodyDenseSmooth_zero_read c),ae_restrict_mem hQ.measurableSet]
      with x hz hl hs hx
    change J (actualBodyFourierCoefficients c) x =
      Jliteral (actualBodyFourierCoefficients c) x
    rw [hz,hl,hs,hBoxRead x hx]
  refine ⟨J,W,hSmooth,hSupport,hZero,hFirst,?_⟩
  intro u
  change (fun x => J u x) =ᵐ[flat]
    fun x => eta x • B (actualRieszFirstBodyValue u (chartInv x))
  rw [congrFun hSame u]
  exact hLiteral u

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AffineBodyLiteralZero

end -- original noncomputable section
end -- isolated fragment
/- END preserved fragment -/

/- BEGIN preserved fragment KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryBodyNativeMaps -/
section
noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle ContinuousLinearMap
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDSelectedSourceUsesItsActualFrames
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open OriginalASDRegularSourcePRO002NativeBodyPeriodicRead
open OriginalASDRegularSourcePRO002BodyFirstGraphEquivalence
open OriginalASDRegularSourcePRO002BodyNativeReturnCompletion
open OriginalASDRegularSourcePRO002OrdinaryHomCoordinates
open OriginalASDRegularSourcePRO002OrdinaryRankOneTensorReturn
open OriginalASDMeasuredPRO002OrdinaryRankOneTensorReturn
open OriginalASDRegularSourcePRO002OrdinaryAffineHomRead
open OriginalASDMeasuredPRO002AffineBodyFirstReads
open OriginalASDMeasuredPRO002AffineBodyLiteralZero
open OriginalASDMeasuredPRO002OrdinaryNativeZeroReturn
open OriginalASDMeasuredPRO002OrdinaryNativeWeakReturn
open OriginalASDMeasuredPRO002NativeCoordinateReturnCompletion
open scoped Topology ContDiff Manifold ENNReal BigOperators

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 150000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryBodyNativeMaps
universe u v

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : NormedAddCommGroup BodyHom := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ BodyHom := ContinuousLinearMap.toNormedSpace

/-- The original chart measure and original zero-jet faithfulness make the
same bounded native admissions into one linear return. All pointwise frame
maps are the supplied original maps, and the zero outside the same cutoff is
used when passing from the chart measure to the global measure. -/
theorem same_supported_ordinary_coordinate_values_define_the_bounded_return
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    let J0 := CovariantSobolev.JetValue (n := 4)
      (r := ASDDomains.coefficientDimension) 1 0
    ∀ (k : ℕ) (anchor : P) (Q : Set (Model 4)), IsCompact Q →
      Q ⊆ (extChartAt (𝓡 4) anchor).target →
    let e := extChartAt (𝓡 4) anchor
    let V := e.source ∩ e ⁻¹' Q
    let flat := (volume : Measure (Model 4)).restrict Q
    let Native := originalNativeSobolevSubmodule S 1 k
    ∀ (χ : P → ℝ), tsupport χ ⊆ V →
    ∀ (ret : P → BodyHom →L[ℝ] J0),
      (∀ q H, χ q = 0 → ret q H = 0) →
    ∀ (XL : Type v) [NormedAddCommGroup XL] [NormedSpace ℝ XL]
      (J : XL →L[ℝ] Lp BodyHom 2 flat) (bound : ℝ),
      (∀ u : XL, ∃ x : Native,
        ‖x‖ ≤ bound * ‖u‖ ∧
        ((fun q => (x : ASDDomains.JetSpace S.measure 1 k) 0 q) =ᵐ[S.measure]
          fun q => ret q (J u (e q))) ∧
        (∀ j : Fin (k+1), ∀ᵐ q ∂S.measure, q ∉ tsupport χ →
          (x : ASDDomains.JetSpace S.measure 1 k) j q = 0)) →
      ∃ R : XL →L[ℝ] Native,
        (∀ u, ‖R u‖ ≤ bound * ‖u‖) ∧
        (∀ u, (fun q => (R u : ASDDomains.JetSpace S.measure 1 k) 0 q) =ᵐ[S.measure]
          fun q => ret q (J u (e q))) ∧
        ∀ (u : XL) (j : Fin (k+1)), ∀ᵐ q ∂S.measure, q ∉ tsupport χ →
          (R u : ASDDomains.JetSpace S.measure 1 k) j q = 0 := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro J0 k anchor Q hQ hQt e V flat Native χ hχV ret hRetZero XL _ _ J bound hNative
  choose R hBound hZero hSupport using hNative
  obtain ⟨hV,eLocal,hLocalEq,hCoord⟩ :=
    same_compact_ordinary_coordinate_is_nonsingular_for_its_original_measure
      S hGeom anchor Q hQ hQt
  have hAdd (a b : XL) : R (a+b) = R a + R b := by
    apply AdjointZeroJetFaithfulness.zeroJet_injective S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint 1 k hGeom.volume
    apply Lp.ext
    have hJ : ∀ᵐ q ∂S.measure.restrict V,
        J (a+b) (e q) = J a (e q) + J b (e q) := by
      filter_upwards [hCoord.ae (Lp.coeFn_add (J a) (J b)),hLocalEq] with q hj he
      change (J a + J b) (eLocal q) = J a (eLocal q) + J b (eLocal q) at hj
      change eLocal q = e q at he
      rw [he] at hj
      rw [map_add]
      exact hj
    filter_upwards [hZero (a+b),hZero a,hZero b,
      Lp.coeFn_add ((R a : ASDDomains.JetSpace S.measure 1 k) 0)
        ((R b : ASDDomains.JetSpace S.measure 1 k) 0),
      (ae_restrict_iff' hV.measurableSet).mp hJ] with q hab ha hb hn hj
    change (R (a+b) : ASDDomains.JetSpace S.measure 1 k) 0 q =
      (((R a : ASDDomains.JetSpace S.measure 1 k) 0) +
        ((R b : ASDDomains.JetSpace S.measure 1 k) 0)) q
    change (((R a : ASDDomains.JetSpace S.measure 1 k) 0) +
      ((R b : ASDDomains.JetSpace S.measure 1 k) 0)) q =
      (R a : ASDDomains.JetSpace S.measure 1 k) 0 q +
        (R b : ASDDomains.JetSpace S.measure 1 k) 0 q at hn
    rw [hn,hab,ha,hb]
    by_cases hq : q ∈ V
    · rw [hj hq,map_add]
    · have hz : χ q = 0 := image_eq_zero_of_notMem_tsupport (fun h => hq (hχV h))
      rw [hRetZero q _ hz,hRetZero q _ hz,hRetZero q _ hz,add_zero]
  have hSmul (a : ℝ) (b : XL) : R (a • b) = a • R b := by
    apply AdjointZeroJetFaithfulness.zeroJet_injective S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint 1 k hGeom.volume
    apply Lp.ext
    have hJ : ∀ᵐ q ∂S.measure.restrict V,
        J (a • b) (e q) = a • J b (e q) := by
      filter_upwards [hCoord.ae (Lp.coeFn_smul a (J b)),hLocalEq] with q hj he
      change (a • J b) (eLocal q) = a • J b (eLocal q) at hj
      change eLocal q = e q at he
      rw [he] at hj
      rw [map_smul]
      exact hj
    filter_upwards [hZero (a • b),hZero b,
      Lp.coeFn_smul a ((R b : ASDDomains.JetSpace S.measure 1 k) 0),
      (ae_restrict_iff' hV.measurableSet).mp hJ] with q hab hb hn hj
    change (R (a • b) : ASDDomains.JetSpace S.measure 1 k) 0 q =
      (a • ((R b : ASDDomains.JetSpace S.measure 1 k) 0)) q
    change (a • ((R b : ASDDomains.JetSpace S.measure 1 k) 0)) q =
      a • (R b : ASDDomains.JetSpace S.measure 1 k) 0 q at hn
    rw [hn,hab,hb]
    by_cases hq : q ∈ V
    · rw [hj hq,map_smul]
    · have hz : χ q = 0 := image_eq_zero_of_notMem_tsupport (fun h => hq (hχV h))
      rw [hRetZero q _ hz,hRetZero q _ hz,smul_zero]
  let Rlin : XL →ₗ[ℝ] Native :=
    { toFun := R
      map_add' := hAdd
      map_smul' := fun a b => by simpa only [RingHom.id_apply] using hSmul a b }
  exact ⟨Rlin.mkContinuous bound hBound,hBound,hZero,hSupport⟩

/-- The actual affine Fourier approximants are returned through the actual
ordinary Hom bundle of this same Raw. Their uniform native core bound closes
every original Riesz graph vector in the original SourceSet; no native
admission, density, or return estimate is assumed. -/
theorem actual_source_frames_return_the_same_ordinary_periodic_graph
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hFrame : ActualSourceFrameReads S)
    (hGeom : S.GeometryConditions) (hν : ν ≠ 0) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    ∀ (anchor : P) (x0 : Model 4) (L : Model 4 ≃L[ℝ] Model 4)
      (Q : Set (Model 4)), IsCompact Q →
      Q ⊆ AdjointTensorChartReadout.chartDomain S.bundle S.adjoint anchor →
      Q ⊆ (fun x : Model 4 => x0+L x) ''
        {x : Model 4 | ∀ i : Fin 4, x.ofLp i ∈ Ioc (-Real.pi) Real.pi} →
    let e := extChartAt (𝓡 4) anchor
    let V := e.source ∩ e ⁻¹' Q
    let flat := (volume : Measure (Model 4)).restrict Q
    let Native := originalNativeSobolevSubmodule S 1 1
    ∀ (χ : P → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ → tsupport χ ⊆ V →
    ∀ (eta : Model 4 → ℝ), ContDiff ℝ ∞ eta →
      HasCompactSupport eta → tsupport eta ⊆ Q →
    ∃ (J : actualRieszFirstBodyGraph →L[ℝ] Lp BodyHom 2 flat)
      (R : actualRieszFirstBodyGraph →L[ℝ] Native),
      (∀ u : actualRieszFirstBodyGraph,
        (fun z => J u z) =ᵐ[flat] fun z => eta z • affineBodyHomReturn L
          (actualRieszFirstBodyValue u (physicalToTorus (L.symm (z-x0))))) ∧
      (∀ u : actualRieszFirstBodyGraph,
        (fun q => (R u : ASDDomains.JetSpace S.measure 1 1) 0 q) =ᵐ[S.measure]
          fun q => CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
            S.metricData.metric q ASDDomains.coefficientBasis
            (tensorOfActualHom S.completion S.bundle
              (fun p => χ p • actualHomChartReturn S.completion S.bundle S.adjoint anchor
                (fun _ => J u (e q)) p) q)) ∧
      (∀ (u : actualRieszFirstBodyGraph) (j : Fin 2), ∀ᵐ q ∂S.measure,
        q ∉ tsupport χ → (R u : ASDDomains.JetSpace S.measure 1 1) j q = 0) ∧
      ∀ (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
        (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure 1))
        (hSX : (SX : Set (ASDLinearization.SourceSpace S.measure 1)) =
          ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference S.nativeAdjoint 1)
        (IX : X ≃L[ℝ] SX),
        ∃ sOut : actualRieszFirstBodyGraph →L[ℝ] X,
          ∀ u, (IX (sOut u) : ASDLinearization.SourceSpace S.measure 1) =
            (R u : ASDDomains.JetSpace S.measure 1 1) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro anchor x0 L Q hQ hQU hBox e V flat Native χ hχ hχV eta hEta hEtaCompact hEtaQ
  have hJac : 0 < |LinearMap.det L.toLinearEquiv.toLinearMap| :=
    abs_pos.mpr L.toLinearEquiv.isUnit_det'.ne_zero
  have hMap :=
    OriginalASDRegularSourcePRO002OrdinaryAffineMeasure.same_affine_coordinate_pushes_volume_by_its_original_determinant x0 L
  obtain ⟨J,W,hSmooth,hSupport,hZero,hFirst,hLiteral⟩ :=
    same_actual_affine_cutoff_body_reads_its_literal_completed_zero
      x0 L hJac hMap Q hQ hBox eta hEta hEtaCompact hEtaQ (affineBodyHomReturn L)
  let theta := fun (c : BodyDenseCoefficients) (z : Model 4) =>
    eta z • affineBodyHomReturn L (bodyDenseSmooth c (L.symm (z-x0)))
  let jets : List (Fin 4) → actualRieszFirstBodyGraph →L[ℝ] Lp BodyHom 2 flat :=
    fun word => match word with
      | [] => J
      | [i] => W i
      | _ => 0
  have hReads (word : List (Fin 4)) (hw : word.length ≤ 1) (c : BodyDenseCoefficients) :
      (fun z => jets word (actualBodyFourierCoefficients c) z) =ᵐ[flat]
        OriginalASDMeasuredPRO002OrdinaryAllRankJetBounds.sameOrdinaryWord word (theta c) := by
    cases word with
    | nil => simpa only [jets,OriginalASDMeasuredPRO002OrdinaryAllRankJetBounds.sameOrdinaryWord,
        List.foldr_nil] using hZero c
    | cons i rest =>
      cases rest with
      | nil =>
        simpa only [jets,OriginalASDMeasuredPRO002OrdinaryAllRankJetBounds.sameOrdinaryWord,
          List.foldr_cons,List.foldr_nil,EuclideanSpace.basisFun_apply] using hFirst c i
      | cons j tail => simp only [List.length_cons] at hw; omega
  obtain ⟨D,ret,hRet,hRetZero,hComplete⟩ :=
    actual_source_frames_return_the_same_compact_ordinary_weak_approximation
      S hFrame hGeom hν 1 anchor Q hQ hQU χ hχ hχV
  let bound := |D| * ∑ j : Fin 2, ∑ i : Fin j.val → Fin 4, ‖jets (List.ofFn i)‖
  have hAdmission (u : actualRieszFirstBodyGraph) :
      ∃ x : Native, ‖x‖ ≤ bound * ‖u‖ ∧
        ((fun q => (x : ASDDomains.JetSpace S.measure 1 1) 0 q) =ᵐ[S.measure]
          fun q => ret q (J u (e q))) ∧
        (∀ j : Fin 2, ∀ᵐ q ∂S.measure, q ∉ tsupport χ →
          (x : ASDDomains.JetSpace S.measure 1 1) j q = 0) := by
    obtain ⟨seq,hSeqRange,hSeq⟩ :=
      mem_closure_iff_seq_limit.mp (same_actual_body_fourier_coefficients_are_dense u)
    choose c hc using hSeqRange
    have hDenseLimit : Tendsto (fun n => actualBodyFourierCoefficients (c n)) atTop (𝓝 u) := by
      have hEq : (fun n => actualBodyFourierCoefficients (c n)) = seq := funext hc
      rw [hEq]
      exact hSeq
    obtain ⟨x,hNativeZero,hNativeSupport,hNorm⟩ := hComplete
      (fun n => theta (c n)) (fun n => hSmooth (c n))
      (fun word n => jets word (actualBodyFourierCoefficients (c n))) (fun word => jets word u)
      (fun word hw n => hReads word hw (c n))
      (fun word _ => ((jets word).continuous.tendsto u).comp hDenseLimit)
    refine ⟨x,?_,hNativeZero,hNativeSupport⟩
    calc
      ‖(x : ASDDomains.JetSpace S.measure 1 1)‖ ≤
          D * ∑ j : Fin 2, ∑ i : Fin j.val → Fin 4, ‖jets (List.ofFn i) u‖ := hNorm
      _ ≤ |D| * ∑ j : Fin 2, ∑ i : Fin j.val → Fin 4, ‖jets (List.ofFn i) u‖ :=
        mul_le_mul_of_nonneg_right (le_abs_self D)
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
      _ ≤ |D| * ∑ j : Fin 2, ∑ i : Fin j.val → Fin 4,
          ‖jets (List.ofFn i)‖ * ‖u‖ := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg D)
        exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum
          fun i _ => (jets (List.ofFn i)).le_opNorm u
      _ = bound * ‖u‖ := by simp only [bound,Finset.sum_mul,mul_assoc]
  obtain ⟨R,hBound,hRZero,hRSupport⟩ :=
    same_supported_ordinary_coordinate_values_define_the_bounded_return
      S hGeom 1 anchor Q hQ (fun z hz => (hQU hz).1) χ hχV ret hRetZero
      actualRieszFirstBodyGraph J bound hAdmission
  refine ⟨J,R,hLiteral,?_,hRSupport,?_⟩
  · intro u
    filter_upwards [hRZero u] with q hq
    change (R u : ASDDomains.JetSpace S.measure 1 1) 0 q = ret q (J u (e q)) at hq
    exact hq.trans (hRet q (J u (e q)))
  · intro X _ _ SX hSX IX
    obtain ⟨transfer,hTransfer⟩ :=
      same_native_source_return_transfers_to_the_given_source_carrier S X SX hSX IX
    exact ⟨transfer.comp R,fun u => hTransfer (R u)⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryBodyNativeMaps

end -- original noncomputable section
end -- isolated fragment
/- END preserved fragment -/

/- BEGIN preserved fragment KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualOrdinaryNativeSolutionReturn -/
section
noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle ContinuousLinearMap
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDSelectedSourceUsesItsActualFrames
open OriginalASDMeasuredPRO002OrdinaryBodyNativeMaps
open OriginalASDMeasuredPRO002NativeCoordinateReturnCompletion
open OriginalASDMeasuredPRO002SignedBodyParametrices
open OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open OriginalASDRegularSourcePRO002NativeBodyPeriodicRead
open OriginalASDRegularSourcePRO002BodyFirstGraphEquivalence
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDRegularSourcePRO002OrdinaryHomCoordinates
open OriginalASDRegularSourcePRO002OrdinaryRankOneTensorReturn
open OriginalASDMeasuredPRO002OrdinaryRankOneTensorReturn
open OriginalASDRegularSourcePRO002ActualPeriodicFirstCommutator
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
open scoped Topology ContDiff Manifold ENNReal BigOperators InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 160000

open private lattice graph2 lower21 read0 periodicFormalAdjoint from
  KnotHolonomy.ProofExecution20261113.OriginalASDBodyChartParametrix

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualOrdinaryNativeSolutionReturn
universe u v
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : NormedAddCommGroup BodyHom := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ BodyHom := ContinuousLinearMap.toNormedSpace

/-- The original ordinary Hom return is constructed from the same Raw and
its actual measured frames. Both actual signed Riesz solutions enter that
identical SourceSet and are transferred through the caller's original IX.
The literal Fourier/Hom zero, every native support slot, both Riesz equations
and both local defects are retained. Native admission and an inverse are
constructed by the two actual calls, rather than supplied as hypotheses.
The later cutoff composition, reference rows and global gluing remain
separate duties. -/
theorem same_actual_ordinary_native_return_admits_its_signed_riesz_solutions
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hFrame : ActualSourceFrameReads S)
    (hGeom : S.GeometryConditions) (hν : ν ≠ 0) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let M := ASDGeometry.Complement S.completion
    letI : MeasurableSpace M := borel M
    ∀ (anchor : M) (x0 : Model 4) (L : Model 4 ≃L[ℝ] Model 4)
      (Q : Set (Model 4)), IsCompact Q →
      Q ⊆ AdjointTensorChartReadout.chartDomain S.bundle S.adjoint anchor →
      Q ⊆ (fun x : Model 4 => x0+L x) ''
        {x : Model 4 | ∀ i : Fin 4, x.ofLp i ∈ Ioc (-Real.pi) Real.pi} →
    let e := extChartAt (𝓡 4) anchor
    let V := e.source ∩ e ⁻¹' Q
    let flat := (volume : Measure (Model 4)).restrict Q
    let Native := originalNativeSobolevSubmodule S 1 1
    ∀ (χ : M → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ → tsupport χ ⊆ V →
    ∀ (eta : Model 4 → ℝ), ContDiff ℝ ∞ eta →
      HasCompactSupport eta → tsupport eta ⊆ Q →
    ∃ (J : actualRieszFirstBodyGraph →L[ℝ] Lp BodyHom 2 flat)
      (R : actualRieszFirstBodyGraph →L[ℝ] Native),
      (∀ u : actualRieszFirstBodyGraph,
        (fun z => J u z) =ᵐ[flat] fun z => eta z • affineBodyHomReturn L
          (actualRieszFirstBodyValue u (physicalToTorus (L.symm (z-x0))))) ∧
      (∀ u : actualRieszFirstBodyGraph,
        (fun q => (R u : ASDDomains.JetSpace S.measure 1 1) 0 q) =ᵐ[S.measure]
          fun q => CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
            S.metricData.metric q ASDDomains.coefficientBasis
            (tensorOfActualHom S.completion S.bundle
              (fun p => χ p • actualHomChartReturn S.completion S.bundle S.adjoint anchor
                (fun _ => J u (e q)) p) q)) ∧
      (∀ (u : actualRieszFirstBodyGraph) (j : Fin 2), ∀ᵐ q ∂S.measure,
        q ∉ tsupport χ → (R u : ASDDomains.JetSpace S.measure 1 1) j q = 0) ∧
      ∀ (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure 1))
        (hSX : (SX : Set (ASDLinearization.SourceSpace S.measure 1)) =
          ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference S.nativeAdjoint 1)
        (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X] (IX : X ≃L[ℝ] SX),
      ∀ (epsilon : ℝ), epsilon = 1 ∨ epsilon = -1 →
      ∀ (Aper : Fin 4 → Model 4 → BodyValue →L[ℝ] BodyValue)
        (hAper : ∀ j, ContDiff ℝ ∞ (Aper j)),
        (∀ j n x, Aper j (x+lattice n) = Aper j x) →
      ∀ (Bper : Model 4 → BodyValue →L[ℝ] BodyValue) (hBper : ContDiff ℝ ∞ Bper),
        (∀ n x, Bper (x+lattice n) = Bper x) →
        (∀ j x, ‖Aper j x-signedPrincipal (1 : Matrix (Fin 4) (Fin 4) ℝ) epsilon j‖ ≤
          (1/16 : ℝ)) →
      let P := actualPeriodicFirstBodyOperator Aper (fun j => (hAper j).continuous)
        Bper hBper.continuous
      let Qop := periodicFormalAdjoint Aper hAper Bper hBper.continuous
      ∃ (transfer : Native →L[ℝ] X),
        (∀ x : Native,
          (IX (transfer x) : ASDLinearization.SourceSpace S.measure 1) = x.val) ∧
      ∃ (GS GT : PeriodicBodyL2 →L[ℝ] graph2)
        (RL RR : PeriodicBodyL2 →L[ℝ] actualRieszFirstBodyGraph),
        (∀ f v, inner ℝ (P (lower21 (GS f))) (P v) +
          inner ℝ (read0 (lower21 (GS f))) (read0 v) = inner ℝ f (read0 v)) ∧
        (∀ f v, inner ℝ (Qop (lower21 (GT f))) (Qop v) +
          inner ℝ (read0 (lower21 (GT f))) (read0 v) = inner ℝ f (read0 v)) ∧
        (∀ y v, inner ℝ (P (RL y)) (P v) +
          inner ℝ (read0 (RL y)) (read0 v) = inner ℝ y (P v)) ∧
        (∀ y, read0 (RR y) = Qop (lower21 (GT y))) ∧
        ContinuousLinearMap.id ℝ actualRieszFirstBodyGraph - RL.comp P =
          lower21.comp (GS.comp actualRieszFirstBodyValue) ∧
        ContinuousLinearMap.id ℝ PeriodicBodyL2 - P.comp RR =
          actualRieszFirstBodyValue.comp (lower21.comp GT) ∧
        IsCompactOperator (ContinuousLinearMap.id ℝ actualRieszFirstBodyGraph - RL.comp P) ∧
        IsCompactOperator (ContinuousLinearMap.id ℝ PeriodicBodyL2 - P.comp RR) ∧
        (∀ f : PeriodicBodyL2,
          (R (RL f)).val ∈ ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
            S.metricData.metric S.measure S.reference S.nativeAdjoint 1 ∧
          (R (RR f)).val ∈ ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
            S.metricData.metric S.measure S.reference S.nativeAdjoint 1 ∧
          (IX (transfer (R (RL f))) : ASDLinearization.SourceSpace S.measure 1) =
            (R (RL f)).val ∧
          (IX (transfer (R (RR f))) : ASDLinearization.SourceSpace S.measure 1) =
            (R (RR f)).val) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro M
  letI : MeasurableSpace M := borel M
  intro anchor x0 L Q hQ hQU hBox e V flat Native χ hχ hχV eta hEta hEtaCompact hEtaQ
  obtain ⟨J,R,hLiteral,hZero,hSupport,_hToGiven⟩ :=
    actual_source_frames_return_the_same_ordinary_periodic_graph.{u,v}
      S hFrame hGeom hν anchor x0 L Q hQ hQU hBox χ hχ hχV eta hEta hEtaCompact hEtaQ
  refine ⟨J,R,hLiteral,hZero,hSupport,?_⟩
  intro SX hSX X _ _ IX epsilon hSign Aper hAper hAp Bper hBper hBp hSmall P Qop
  obtain ⟨transfer,hTransfer⟩ :=
    same_native_source_return_transfers_to_the_given_source_carrier S X SX hSX IX
  obtain ⟨GS,GT,RL,RR,hGS,hGT,hRL,hRR,hLeftValue,hRightValue,hLeft,hRight⟩ :=
    same_retained_signed_body_operator_has_two_riesz_parametrices
      epsilon hSign Aper hAper hAp Bper hBper hBp hSmall
  refine ⟨transfer,hTransfer,GS,GT,RL,RR,hGS,hGT,hRL,hRR,hLeftValue,hRightValue,hLeft,hRight,?_⟩
  intro f
  exact ⟨(R (RL f)).property,(R (RR f)).property,hTransfer (R (RL f)),hTransfer (R (RR f))⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualOrdinaryNativeSolutionReturn

end -- original noncomputable section
end -- isolated fragment
/- END preserved fragment -/

