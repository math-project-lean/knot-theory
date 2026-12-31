import KnotHolonomy.ProofExecution20261113.OriginalASDTheIdentityIntertwinesEveryActualReferenceCurvature
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredChartsKeepTheActualKappaAndItsRestrictedTests
import KnotHolonomy.ProofExecution20261113.ASDMetricVolumeConstruction

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 16000000
set_option linter.style.haveILetI false
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle _root_.Topology ENNReal BigOperators
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113

namespace KnotHolonomy.ProofExecution20261113.OriginalASDTheMeasuredRawReferenceRetainsItsActualCharge

universe u

/-- The real test may have arbitrary support and need not be positive.
Compare the signed integrals and their absolute integrals separately. -/
private theorem actual_weighted_tests
    {P : Type} [MeasurableSpace P]
    (μ' μ : Measure P) (hμ : μ' = μ)
    (f' f : P → ℝ)
    (h : ∀ (w : P → ℝ) (s : Set P),
      (IntegrableOn (fun q => w q * f' q) s μ' ↔
        IntegrableOn (fun q => w q * f q) s μ') ∧
      (∫ q in s, w q * f' q ∂μ') = (∫ q in s, w q * f q ∂μ') ∧
      (∫ q in s, |w q * f' q| ∂μ') = ∫ q in s, |w q * f q| ∂μ') :
    ∀ (s : Set P) (w : P → ℝ),
      (IntegrableOn (fun q => w q * f' q) s μ' ↔
        IntegrableOn (fun q => w q * f q) s μ) ∧
      (∫ q in s, w q * f' q ∂μ') = (∫ q in s, w q * f q ∂μ) ∧
      (∫ q in s, |w q * f' q| ∂μ') = ∫ q in s, |w q * f q| ∂μ := by
  subst μ
  exact fun s w => h w s

/-- Change the measure in just the old configuration. This comparison
also applies to the measure restricted to a possibly nonmeasurable set. -/
private theorem old_reference_on_equal_measures
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega)
    (μ' μ : ASDGeometry.VolumeMeasure S.completion) (hμ : μ' = μ) :
    (ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric μ' S.reference ↔
      ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric μ S.reference) ∧
    ASDConfiguration.kappa S.bundle S.metricData.metric μ' S.reference =
      ASDConfiguration.kappa S.bundle S.metricData.metric μ S.reference := by
  subst μ
  exact ⟨Iff.rfl, rfl⟩

/-- Neither the Sobolev order nor the analytic weight changes the reference
connection. Metric-volume uniqueness identifies the measure even if a new
witness was chosen after those changes. -/
private theorem charge_at_every_order
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S R : ASDSetup.Raw.{u} d ν omega)
    (hGeometry : R.GeometryConditions)
    (hMeasure : R.measure = S.measure)
    (hi : ASDConfiguration.KappaIntegrable R.bundle R.metricData.metric R.measure R.reference ↔
      ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric S.measure S.reference)
    (hk : ASDConfiguration.kappa R.bundle R.metricData.metric R.measure R.reference =
      ASDConfiguration.kappa S.bundle S.metricData.metric S.measure S.reference) :
    let P' := ASDGeometry.Complement R.completion
    ∀ (order : ℕ) (δ : Bool → ℝ) (φ : P' → ℝ),
      let T : ASDSetup.Raw.{u} d ν omega :=
        { R with order := order, delta := δ, weight := φ }
      ∀ μ : ASDGeometry.VolumeMeasure T.completion,
        ASDGeometry.MetricVolumeCondition T.completion T.metricData.metric μ →
        μ = S.measure ∧
        (ASDConfiguration.KappaIntegrable T.bundle T.metricData.metric μ T.reference ↔
          ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric S.measure S.reference) ∧
        ASDConfiguration.kappa T.bundle T.metricData.metric μ T.reference =
          ASDConfiguration.kappa S.bundle S.metricData.metric S.measure S.reference ∧
        (ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric S.measure S.reference →
          ASDConfiguration.kappa S.bundle S.metricData.metric S.measure S.reference =
            4 * (positiveDoublePointCount d : ℝ) * omega ^ 2 →
          ASDConfiguration.KappaIntegrable T.bundle T.metricData.metric μ T.reference ∧
          ASDConfiguration.kappa T.bundle T.metricData.metric μ T.reference =
            4 * (positiveDoublePointCount d : ℝ) * omega ^ 2 ∧
          ∀ ell : ℕ, (ν : ℝ) * omega = (ell : ℝ) →
            (ν : ℝ) ^ 2 * ASDConfiguration.kappa T.bundle T.metricData.metric μ T.reference =
              4 * (positiveDoublePointCount d : ℝ) * (ell : ℝ) ^ 2) := by
  intro P' order δ φ T μ hVolume
  have hμ : μ = R.measure :=
    ASDMetricVolumeConstruction.metricVolume_unique (G := R.completion)
      R.metricData.metric μ R.measure hVolume hGeometry.volume
  have hIntegrable :
      ASDConfiguration.KappaIntegrable T.bundle T.metricData.metric μ T.reference ↔
        ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric S.measure S.reference :=
    (old_reference_on_equal_measures R μ R.measure hμ).1.trans hi
  have hCharge :
      ASDConfiguration.kappa T.bundle T.metricData.metric μ T.reference =
        ASDConfiguration.kappa S.bundle S.metricData.metric S.measure S.reference :=
    (old_reference_on_equal_measures R μ R.measure hμ).2.trans hk
  refine ⟨hμ.trans hMeasure, hIntegrable, hCharge, ?_⟩
  intro hAdmit hValue
  have hExact := hCharge.trans hValue
  refine ⟨hIntegrable.mpr hAdmit, hExact, ?_⟩
  intro ell hLattice
  rw [hExact, ← hLattice]
  ring

/-- The cast of a curvature action, the physical kappa density and the two
integrals all use the same raw setups. No chart measurability enters the
pointwise comparison, and the integrability equivalence is unconditional. -/
theorem the_measured_raw_reference_retains_its_actual_charge :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S R : ASDSetup.Raw.{u} d ν omega)
    (hF : R.bundle.AmbientFiber = S.bundle.AmbientFiber),
    R.GeometryConditions → R.measure = S.measure →
    let G := S.completion
    let A := G.ambientCharts
    let W := Completion.Ambient d
    let P := ASDGeometry.Complement G
    let Z := Model 4
    let outer := Completion.outerEnd d
    let inner := Completion.innerEndMap d
    let oldBundle := @FramedSU2BundleData.bundle W _ A outer inner S.bundle
    let evalRef {I : Completion.Geometry d} (V : FramedSU2Bundle.{u} d I)
        (C : ASDConfiguration.SmoothSU2Connection V) (s : ASDConfiguration.Section V)
        (q : ASDGeometry.Complement I) (v : Z) : V.Fiber q :=
      letI := I.ambientCharts
      C.val.val s q v
    let G' := R.completion
    let B := G'.ambientCharts
    let P' := ASDGeometry.Complement G'
    let newBundle := @FramedSU2BundleData.bundle W _ B outer inner R.bundle
    let dComp := fun q : P' =>
      @mfderiv ℝ _ Z _ _ Z _ (𝓡 4) P' (ASDGeometry.complementTopology G')
        (ASDGeometry.complementCharts G') Z _ _ Z _ (𝓡 4) P
        (ASDGeometry.complementTopology G) (ASDGeometry.complementCharts G) (id : P' → P) q
    B.atlas = A.atlas →
    HEq (@NativeSU2Bundle.normedFiber W _ B newBundle)
      (@NativeSU2Bundle.normedFiber W _ A oldBundle) →
    HEq (@NativeSU2Bundle.hermitianFiber W _ B newBundle)
      (@NativeSU2Bundle.hermitianFiber W _ A oldBundle) →
    HEq (@NativeSU2Bundle.realNormedFiber W _ B newBundle)
      (@NativeSU2Bundle.realNormedFiber W _ A oldBundle) →
    HEq (@NativeSU2Bundle.scalarTower W _ B newBundle)
      (@NativeSU2Bundle.scalarTower W _ A oldBundle) →
    HEq (@NativeSU2Bundle.totalTopology W _ B newBundle)
      (@NativeSU2Bundle.totalTopology W _ A oldBundle) →
    HEq (@NativeSU2Bundle.fiberBundle W _ B newBundle)
      (@NativeSU2Bundle.fiberBundle W _ A oldBundle) →
    HEq (@NativeSU2Bundle.complexVectorBundle W _ B newBundle)
      (@NativeSU2Bundle.complexVectorBundle W _ A oldBundle) →
    HEq (@NativeSU2Bundle.realVectorBundle W _ B newBundle)
      (@NativeSU2Bundle.realVectorBundle W _ A oldBundle) →
    (∀ (s : ASDConfiguration.Section S.bundle) (q : P') (v : Z),
      let s' : ASDConfiguration.Section R.bundle := fun p => cast (congrFun hF.symm p.val) (s p)
      HEq (evalRef R.bundle R.reference s' q v)
        (evalRef S.bundle S.reference s q (dComp q v))) →
    (∀ (q : P') (v w : Z),
      @SmoothMetric.tensor 4 P' _ (ASDGeometry.complementCharts G') R.metricData.metric q v w =
      @SmoothMetric.tensor 4 P _ (ASDGeometry.complementCharts G) S.metricData.metric q
        (dComp q v) (dComp q w)) →
    (∀ (q : P') (v : Fin 4 → Z),
      ASDGeometry.orientationForm G' q v =
        ASDGeometry.orientationForm G q (fun i => dComp q (v i))) →
    letI : MeasurableSpace P' := borel P'
    let f' : P' → ℝ := ASDConfiguration.kappaDensity R.bundle R.metricData.metric R.reference
    let f : P' → ℝ := ASDConfiguration.kappaDensity (G := G) S.bundle S.metricData.metric S.reference
    (∀ q : P', f' q = f q) ∧
    (ASDConfiguration.KappaIntegrable R.bundle R.metricData.metric R.measure R.reference ↔
      ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric S.measure S.reference) ∧
    ASDConfiguration.kappa R.bundle R.metricData.metric R.measure R.reference =
      ASDConfiguration.kappa S.bundle S.metricData.metric S.measure S.reference ∧
    (∀ s : Set P',
      (ASDConfiguration.KappaIntegrable R.bundle R.metricData.metric
          (R.measure.restrict s) R.reference ↔
        ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric
          (S.measure.restrict s) S.reference) ∧
      ASDConfiguration.kappa R.bundle R.metricData.metric (R.measure.restrict s) R.reference =
        ASDConfiguration.kappa S.bundle S.metricData.metric (S.measure.restrict s) S.reference ∧
      (∫ q in s, f' q ∂R.measure) = ∫ q in s, f q ∂S.measure) ∧
    (∀ ρ : P' → ℝ≥0∞,
      (ASDConfiguration.KappaIntegrable R.bundle R.metricData.metric
          (R.measure.withDensity ρ) R.reference ↔
        ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric
          (S.measure.withDensity ρ) S.reference) ∧
      ASDConfiguration.kappa R.bundle R.metricData.metric (R.measure.withDensity ρ) R.reference =
        ASDConfiguration.kappa S.bundle S.metricData.metric (S.measure.withDensity ρ) S.reference) ∧
    (∀ (s : Set P') (w : P' → ℝ),
      (IntegrableOn (fun q => w q * f' q) s R.measure ↔
        IntegrableOn (fun q => w q * f q) s S.measure) ∧
      (∫ q in s, w q * f' q ∂R.measure) = (∫ q in s, w q * f q ∂S.measure) ∧
      (∫ q in s, |w q * f' q| ∂R.measure) = ∫ q in s, |w q * f q| ∂S.measure) ∧
    (∀ (order : ℕ) (δ : Bool → ℝ) (φ : P' → ℝ),
      let T : ASDSetup.Raw.{u} d ν omega :=
        { R with order := order, delta := δ, weight := φ }
      ∀ μ : ASDGeometry.VolumeMeasure T.completion,
        ASDGeometry.MetricVolumeCondition T.completion T.metricData.metric μ →
        μ = S.measure ∧
        (ASDConfiguration.KappaIntegrable T.bundle T.metricData.metric μ T.reference ↔
          ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric S.measure S.reference) ∧
        ASDConfiguration.kappa T.bundle T.metricData.metric μ T.reference =
          ASDConfiguration.kappa S.bundle S.metricData.metric S.measure S.reference ∧
        (ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric S.measure S.reference →
          ASDConfiguration.kappa S.bundle S.metricData.metric S.measure S.reference =
            4 * (positiveDoublePointCount d : ℝ) * omega ^ 2 →
          ASDConfiguration.KappaIntegrable T.bundle T.metricData.metric μ T.reference ∧
          ASDConfiguration.kappa T.bundle T.metricData.metric μ T.reference =
            4 * (positiveDoublePointCount d : ℝ) * omega ^ 2 ∧
          ∀ ell : ℕ, (ν : ℝ) * omega = (ell : ℝ) →
            (ν : ℝ) ^ 2 * ASDConfiguration.kappa T.bundle T.metricData.metric μ T.reference =
              4 * (positiveDoublePointCount d : ℝ) * (ell : ℝ) ^ 2)) ∧
    ∃ (F : ASDClosedGraph.TwoForm S.bundle) (F' : ASDClosedGraph.TwoForm R.bundle),
      ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val F ∧
      ASDClosedGraph.CurvatureRepresents R.bundle R.reference.val.val F' ∧
      let c : P' → ℝ := ASDClosedGraph.curvatureKappaDensity (G := G) S.bundle S.metricData.metric F
      let c' : P' → ℝ := ASDClosedGraph.curvatureKappaDensity R.bundle R.metricData.metric F'
      (∀ q : P', c' q = c q) ∧
      (∫ q, c' q ∂R.measure) =
        ASDConfiguration.kappa S.bundle S.metricData.metric S.measure S.reference ∧
      (∫ q, c q ∂S.measure) =
        ASDConfiguration.kappa R.bundle R.metricData.metric R.measure R.reference ∧
      ∀ q : P',
        let T' := fun v w : Z => ASDAdjoint.AdjointFiber.toEnd _ (F' q ![v,w])
        let T := fun v w : Z =>
          ASDAdjoint.AdjointFiber.toEnd _ (F q ![dComp q v,dComp q w])
        (∀ (v w : Z) (z : R.bundle.Fiber q),
          cast (congrFun hF q.val) (T' v w z) = T v w (cast (congrFun hF q.val) z)) ∧
        (∀ (v w : Z) (z : S.bundle.Fiber q),
          cast (congrFun hF.symm q.val) (T v w z) =
            T' v w (cast (congrFun hF.symm q.val) z)) ∧
        (∀ v w : Z, ‖T' v w‖ = ‖T v w‖) ∧
        ∀ v w x y : Z,
          LinearMap.trace ℂ (R.bundle.Fiber q)
            ((T' v w).toLinearMap.comp (T' x y).toLinearMap) =
          LinearMap.trace ℂ (S.bundle.Fiber q)
            ((T v w).toLinearMap.comp (T x y).toLinearMap) := by
  intro K d ν omega S R hF hGeometry hMeasure G A W P Z outer inner oldBundle
    evalRef G' B P' newBundle dComp hAtlas hNorm hHermitian hReal hTower hTotal
    hFB hComplexVector hRealVector hReference hMetric hOrientation
  let _ : MeasurableSpace P' := borel P'
  intro f' f
  obtain ⟨D, L, _hD, _hL, hAll⟩ :=
    OriginalASDTheIdentityIntertwinesEveryActualReferenceCurvature.the_identity_intertwines_every_actual_reference_curvature
      K d G G' S.metricData.metric R.metricData.metric S.bundle R.bundle
      S.reference R.reference hF hAtlas hNorm hHermitian hReal hTower hTotal hFB
      hComplexVector hRealVector hReference hMetric hOrientation
  have hTransport : ∀ q : P',
      ∃ (e : Z ≃L[ℝ] Z) (l : R.bundle.Fiber q ≃ₗᵢ[ℂ] S.bundle.Fiber q),
        (∀ v : Fin 4 → Z,
          ASDGeometry.orientationForm G' q v =
            ASDGeometry.orientationForm G q (fun i => e (v i))) ∧
        (∀ v w : Z,
          @SmoothMetric.tensor 4 P' _ (ASDGeometry.complementCharts G')
            R.metricData.metric q v w =
          @SmoothMetric.tensor 4 P _ (ASDGeometry.complementCharts G)
            S.metricData.metric q (e v) (e w)) ∧
        ∀ (F : ASDClosedGraph.TwoForm S.bundle) (F' : ASDClosedGraph.TwoForm R.bundle),
          ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val F →
          ASDClosedGraph.CurvatureRepresents R.bundle R.reference.val.val F' →
          ∀ (v w : Z) (z : R.bundle.Fiber q),
            l (ASDAdjoint.AdjointFiber.toEnd _ (F' q ![v,w]) z) =
              ASDAdjoint.AdjointFiber.toEnd _ (F q ![e v,e w]) (l z) := by
    intro q
    obtain ⟨ho, hg, hCurv⟩ := hAll q
    refine ⟨D q, L q, ho, hg, ?_⟩
    intro F F' hRep hRep'
    exact (hCurv F F' hRep hRep').1
  obtain ⟨hPoint, hi, hk, hRestrict, hDensity, hWeight, hForms⟩ :=
    OriginalASDMeasuredChartsKeepTheActualKappaAndItsRestrictedTests.measured_charts_keep_the_actual_kappa_and_its_restricted_tests
      G G' S.metricData.metric R.metricData.metric S.bundle R.bundle S.reference
      R.reference R.measure hTransport
  obtain ⟨hOldI, hOldK⟩ :=
    old_reference_on_equal_measures S R.measure S.measure hMeasure
  have hIntegrable := hi.trans hOldI
  have hCharge := hk.trans hOldK
  refine ⟨hPoint, hIntegrable, hCharge, ?_, ?_, ?_,
    charge_at_every_order S R hGeometry hMeasure hIntegrable hCharge, ?_⟩
  · intro s
    obtain ⟨hiS, hkS, heS⟩ := hRestrict s
    have hs : R.measure.restrict s = S.measure.restrict s :=
      congrArg (fun μ : Measure P' => μ.restrict s) hMeasure
    obtain ⟨hiOld, hkOld⟩ :=
      old_reference_on_equal_measures S (R.measure.restrict s) (S.measure.restrict s) hs
    have heOld : (∫ q in s, f q ∂R.measure) = ∫ q in s, f q ∂S.measure :=
      congrArg (fun μ : Measure P' => ∫ q, f q ∂μ) hs
    exact ⟨hiS.trans hiOld, hkS.trans hkOld, heS.trans heOld⟩
  · intro ρ
    obtain ⟨hiρ, hkρ⟩ := hDensity ρ
    have hρ : R.measure.withDensity ρ = S.measure.withDensity ρ :=
      congrArg (fun μ : Measure P' => μ.withDensity ρ) hMeasure
    obtain ⟨hiOld, hkOld⟩ :=
      old_reference_on_equal_measures S (R.measure.withDensity ρ) (S.measure.withDensity ρ) hρ
    exact ⟨hiρ.trans hiOld, hkρ.trans hkOld⟩
  · exact actual_weighted_tests R.measure S.measure hMeasure f' f
      (fun w => (hWeight w).2.2)
  · obtain ⟨F, F', hRep, hRep', hAgreement, hVolumes⟩ := hForms
    refine ⟨F, F', hRep, hRep', ?_⟩
    intro c c'
    obtain ⟨_, hNew, hOld, _⟩ := hVolumes R.measure
    have hOldMeasure : (∫ q, c q ∂S.measure) = ∫ q, c q ∂R.measure :=
      congrArg (fun μ : Measure P' => ∫ q, c q ∂μ) hMeasure.symm
    refine ⟨hAgreement, hNew.trans hOldK, hOldMeasure.trans hOld, ?_⟩
    intro q
    exact ((hAll q).2.2 F F' hRep hRep').2

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S R : ASDSetup.Raw.{u} d ν omega)
    (hF : R.bundle.AmbientFiber = S.bundle.AmbientFiber),
    R.GeometryConditions → R.measure = S.measure →
    let G := S.completion
    let A := G.ambientCharts
    let W := Completion.Ambient d
    let P := ASDGeometry.Complement G
    let Z := Model 4
    let outer := Completion.outerEnd d
    let inner := Completion.innerEndMap d
    let oldBundle := @FramedSU2BundleData.bundle W _ A outer inner S.bundle
    let evalRef {I : Completion.Geometry d} (V : FramedSU2Bundle.{u} d I)
        (C : ASDConfiguration.SmoothSU2Connection V) (s : ASDConfiguration.Section V)
        (q : ASDGeometry.Complement I) (v : Z) : V.Fiber q :=
      letI := I.ambientCharts
      C.val.val s q v
    let G' := R.completion
    let B := G'.ambientCharts
    let P' := ASDGeometry.Complement G'
    let newBundle := @FramedSU2BundleData.bundle W _ B outer inner R.bundle
    let dComp := fun q : P' =>
      @mfderiv ℝ _ Z _ _ Z _ (𝓡 4) P' (ASDGeometry.complementTopology G')
        (ASDGeometry.complementCharts G') Z _ _ Z _ (𝓡 4) P
        (ASDGeometry.complementTopology G) (ASDGeometry.complementCharts G) (id : P' → P) q
    B.atlas = A.atlas →
    HEq (@NativeSU2Bundle.normedFiber W _ B newBundle)
      (@NativeSU2Bundle.normedFiber W _ A oldBundle) →
    HEq (@NativeSU2Bundle.hermitianFiber W _ B newBundle)
      (@NativeSU2Bundle.hermitianFiber W _ A oldBundle) →
    HEq (@NativeSU2Bundle.realNormedFiber W _ B newBundle)
      (@NativeSU2Bundle.realNormedFiber W _ A oldBundle) →
    HEq (@NativeSU2Bundle.scalarTower W _ B newBundle)
      (@NativeSU2Bundle.scalarTower W _ A oldBundle) →
    HEq (@NativeSU2Bundle.totalTopology W _ B newBundle)
      (@NativeSU2Bundle.totalTopology W _ A oldBundle) →
    HEq (@NativeSU2Bundle.fiberBundle W _ B newBundle)
      (@NativeSU2Bundle.fiberBundle W _ A oldBundle) →
    HEq (@NativeSU2Bundle.complexVectorBundle W _ B newBundle)
      (@NativeSU2Bundle.complexVectorBundle W _ A oldBundle) →
    HEq (@NativeSU2Bundle.realVectorBundle W _ B newBundle)
      (@NativeSU2Bundle.realVectorBundle W _ A oldBundle) →
    (∀ (s : ASDConfiguration.Section S.bundle) (q : P') (v : Z),
      let s' : ASDConfiguration.Section R.bundle := fun p => cast (congrFun hF.symm p.val) (s p)
      HEq (evalRef R.bundle R.reference s' q v)
        (evalRef S.bundle S.reference s q (dComp q v))) →
    (∀ (q : P') (v w : Z),
      @SmoothMetric.tensor 4 P' _ (ASDGeometry.complementCharts G') R.metricData.metric q v w =
      @SmoothMetric.tensor 4 P _ (ASDGeometry.complementCharts G) S.metricData.metric q
        (dComp q v) (dComp q w)) →
    (∀ (q : P') (v : Fin 4 → Z),
      ASDGeometry.orientationForm G' q v =
        ASDGeometry.orientationForm G q (fun i => dComp q (v i))) →
    letI : MeasurableSpace P' := borel P'
    let f' : P' → ℝ := ASDConfiguration.kappaDensity R.bundle R.metricData.metric R.reference
    let f : P' → ℝ := ASDConfiguration.kappaDensity (G := G) S.bundle S.metricData.metric S.reference
    (∀ q : P', f' q = f q) ∧
    (ASDConfiguration.KappaIntegrable R.bundle R.metricData.metric R.measure R.reference ↔
      ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric S.measure S.reference) ∧
    ASDConfiguration.kappa R.bundle R.metricData.metric R.measure R.reference =
      ASDConfiguration.kappa S.bundle S.metricData.metric S.measure S.reference ∧
    (∀ s : Set P',
      (ASDConfiguration.KappaIntegrable R.bundle R.metricData.metric
          (R.measure.restrict s) R.reference ↔
        ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric
          (S.measure.restrict s) S.reference) ∧
      ASDConfiguration.kappa R.bundle R.metricData.metric (R.measure.restrict s) R.reference =
        ASDConfiguration.kappa S.bundle S.metricData.metric (S.measure.restrict s) S.reference ∧
      (∫ q in s, f' q ∂R.measure) = ∫ q in s, f q ∂S.measure) ∧
    (∀ ρ : P' → ℝ≥0∞,
      (ASDConfiguration.KappaIntegrable R.bundle R.metricData.metric
          (R.measure.withDensity ρ) R.reference ↔
        ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric
          (S.measure.withDensity ρ) S.reference) ∧
      ASDConfiguration.kappa R.bundle R.metricData.metric (R.measure.withDensity ρ) R.reference =
        ASDConfiguration.kappa S.bundle S.metricData.metric (S.measure.withDensity ρ) S.reference) ∧
    (∀ (s : Set P') (w : P' → ℝ),
      (IntegrableOn (fun q => w q * f' q) s R.measure ↔
        IntegrableOn (fun q => w q * f q) s S.measure) ∧
      (∫ q in s, w q * f' q ∂R.measure) = (∫ q in s, w q * f q ∂S.measure) ∧
      (∫ q in s, |w q * f' q| ∂R.measure) = ∫ q in s, |w q * f q| ∂S.measure) ∧
    (∀ (order : ℕ) (δ : Bool → ℝ) (φ : P' → ℝ),
      let T : ASDSetup.Raw.{u} d ν omega :=
        { R with order := order, delta := δ, weight := φ }
      ∀ μ : ASDGeometry.VolumeMeasure T.completion,
        ASDGeometry.MetricVolumeCondition T.completion T.metricData.metric μ →
        μ = S.measure ∧
        (ASDConfiguration.KappaIntegrable T.bundle T.metricData.metric μ T.reference ↔
          ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric S.measure S.reference) ∧
        ASDConfiguration.kappa T.bundle T.metricData.metric μ T.reference =
          ASDConfiguration.kappa S.bundle S.metricData.metric S.measure S.reference ∧
        (ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric S.measure S.reference →
          ASDConfiguration.kappa S.bundle S.metricData.metric S.measure S.reference =
            4 * (positiveDoublePointCount d : ℝ) * omega ^ 2 →
          ASDConfiguration.KappaIntegrable T.bundle T.metricData.metric μ T.reference ∧
          ASDConfiguration.kappa T.bundle T.metricData.metric μ T.reference =
            4 * (positiveDoublePointCount d : ℝ) * omega ^ 2 ∧
          ∀ ell : ℕ, (ν : ℝ) * omega = (ell : ℝ) →
            (ν : ℝ) ^ 2 * ASDConfiguration.kappa T.bundle T.metricData.metric μ T.reference =
              4 * (positiveDoublePointCount d : ℝ) * (ell : ℝ) ^ 2)) ∧
    ∃ (F : ASDClosedGraph.TwoForm S.bundle) (F' : ASDClosedGraph.TwoForm R.bundle),
      ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val F ∧
      ASDClosedGraph.CurvatureRepresents R.bundle R.reference.val.val F' ∧
      let c : P' → ℝ := ASDClosedGraph.curvatureKappaDensity (G := G) S.bundle S.metricData.metric F
      let c' : P' → ℝ := ASDClosedGraph.curvatureKappaDensity R.bundle R.metricData.metric F'
      (∀ q : P', c' q = c q) ∧
      (∫ q, c' q ∂R.measure) =
        ASDConfiguration.kappa S.bundle S.metricData.metric S.measure S.reference ∧
      (∫ q, c q ∂S.measure) =
        ASDConfiguration.kappa R.bundle R.metricData.metric R.measure R.reference ∧
      ∀ q : P',
        let T' := fun v w : Z => ASDAdjoint.AdjointFiber.toEnd _ (F' q ![v,w])
        let T := fun v w : Z =>
          ASDAdjoint.AdjointFiber.toEnd _ (F q ![dComp q v,dComp q w])
        (∀ (v w : Z) (z : R.bundle.Fiber q),
          cast (congrFun hF q.val) (T' v w z) = T v w (cast (congrFun hF q.val) z)) ∧
        (∀ (v w : Z) (z : S.bundle.Fiber q),
          cast (congrFun hF.symm q.val) (T v w z) =
            T' v w (cast (congrFun hF.symm q.val) z)) ∧
        (∀ v w : Z, ‖T' v w‖ = ‖T v w‖) ∧
        ∀ v w x y : Z,
          LinearMap.trace ℂ (R.bundle.Fiber q)
            ((T' v w).toLinearMap.comp (T' x y).toLinearMap) =
          LinearMap.trace ℂ (S.bundle.Fiber q)
            ((T v w).toLinearMap.comp (T x y).toLinearMap) := the_measured_raw_reference_retains_its_actual_charge.{u}

end KnotHolonomy.ProofExecution20261113.OriginalASDTheMeasuredRawReferenceRetainsItsActualCharge
