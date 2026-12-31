import KnotHolonomy.ProofExecution20261113.OriginalOneChargedDiagonalSplitAdmitsEveryPositiveOrderAndWeight
import KnotHolonomy.ProofExecution20261113.OriginalTheActualDiagonalInputHasOneMeasuredChargedAndSplitReference

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 82000000
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle _root_.Topology ENNReal BigOperators
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113

open OriginalASDMeasuredAdmissionFromCompactWeakJets (EndFrameMeasurable)
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest (Measured)
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
  (ActualFlatNormalConvention ActualFlatReferenceInputs)

open OriginalASDSelectedSourceUsesItsActualFrames (ActualSourceFrameReads)
open scoped Matrix InnerProductSpace ComplexConjugate
open ASDCharacteristicNumbers
open ASDGeometry
open OriginalTheDiagonalReferenceKeepsItsEndEquationsAndCurvatureIntegral

namespace KnotHolonomy.ProofExecution20261113.OriginalTheOriginalDiagonalReferenceGivesTheExactChargedEscapeInput

/-- The reference initially constructed at order four supplies a single
charged, split and measured input at each requested higher order. -/
theorem the_original_diagonal_reference_gives_the_exact_charged_escape_input :
  ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (T₀ : Set (Completion.Ambient d)) (hT : IsOpen T₀)
      (hsurf : Set.range (Completion.surfaceMap d) ⊆ T₀),
    let E := TrivialFramedSU2Bundle.trivialFramedBundle.{0} G
    let U : TopologicalSpace.Opens (Completion.Ambient d) := ⟨T₀, hT⟩
    let red := TrivialNormalReduction.trivialNormalReduction.{0} G U hsurf
    ∀ (η : ∀ q : ASDGeometry.Complement G, TangentSpace (𝓡 4) q →L[ℝ] ℝ)
      (b : ∀ q : Completion.Ambient d, TangentSpace (𝓡 4) q →L[ℝ] ℝ)
      (omega : ℝ) (bd : ASDReference.BoundaryConnections (K := K))
      (ηe bEnd : ∀ e : Bool, ∀ y : KnotHolonomy.Family.KnotComplement.Complement
        (endKnot (K := K) e), TangentSpace (𝓡 3) y →L[ℝ] ℝ)
      (Abar : ASDReference.AmbientConnection E)
      (A : ASDConfiguration.SmoothSU2Connection E),
    DiagonalReferenceWithIntegral.{0} d T₀ hT hsurf η b omega bd ηe bEnd Abar A →
    ∀ (ν : ℕ) (D : ASDGeometry.MetricData G)
      (atlas : ASDAdjoint.OrbifoldAtlas E ν omega) (χ : ℝ → ℝ) (p : ℕ),
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
    let μ := ASDMetricVolumeConstruction.metricVolume G D.metric
    let J := AdjointGeometryConstruction.geometry E
    let H := EndGeometryConstruction.endGeometry E
    let Dref := NativeAdjointConnectionConstruction.nativeAdjointConnection E J A
    let DE := NativeEndConnectionConstruction.nativeEndConnection E H A
    let S : ASDSetup.Raw.{0} d ν omega :=
      ⟨G, E, J, H, atlas, D, μ, A, Dref, DE, 4, (fun _ => 1), (fun _ => 0),
        red, χ, η, Abar, bd⟩
    0 < ν → S.GeometryConditions → ASDNormalConventions.PositiveNormalConvention S →
    ReductionEndCondition S.bundle S.normalReduction →
    (∀ e : Bool,
      KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.IsFlat (bd e) ∧
      ∀ p v, ∃ t : ℝ, (bd e).val p v = t • BoundaryModel.generator) →
    ASDConfiguration.kappa S.bundle S.metricData.metric S.measure S.reference =
      4 * (p : ℝ) * omega ^ 2 →
    ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric S.measure S.reference →
    let data := fun T : ASDSetup.Raw.{0} d ν omega =>
      let E := T.bundle
      let G := T.completion
      letI := G.ambientCharts
      letI := G.ambientManifold
      letI := E.bundle.normedFiber
      letI := E.bundle.hermitianFiber
      letI := E.bundle.realNormedFiber
      letI := E.bundle.scalarTower
      letI := E.bundle.totalTopology
      letI := E.bundle.fiberBundle
      letI := E.bundle.complexVectorBundle
      letI := E.bundle.realVectorBundle
      letI := E.bundle.smoothVectorBundle
      E.outer.baseSet = Set.univ ∧
      E.inner = E.outer ∧
      (∀ q (v w : SU2Model),
        Inner.inner ℂ (E.outer.symmL ℂ q v) (E.outer.symmL ℂ q w) = Inner.inner ℂ v w) ∧
      (∀ q (v w : SU2Model), E.bundle.determinant q
        ![E.outer.symmL ℂ q v, E.outer.symmL ℂ q w] = v 0 * w 1 - v 1 * w 0) ∧
      ∀ (q : T.normalReduction.neighborhood) (w : E.AmbientFiber q.val),
        E.outer.symmL ℂ q.val
          (((E.outer (⟨q.val, w⟩ : TotalSpace SU2Model E.AmbientFiber)).2 0) •
            EuclideanSpace.basisFun (Fin 2) ℂ 0) = T.normalReduction.projection q w
    let keeps := fun T : ASDSetup.Raw.{0} d ν omega =>
      let E := T.bundle
      let G := T.completion
      letI := G.ambientCharts
      letI := G.ambientManifold
      letI := E.bundle.normedFiber
      letI := E.bundle.hermitianFiber
      letI := E.bundle.realNormedFiber
      letI := E.bundle.scalarTower
      letI := E.bundle.totalTopology
      letI := E.bundle.fiberBundle
      letI := E.bundle.complexVectorBundle
      letI := E.bundle.realVectorBundle
      letI := E.bundle.smoothVectorBundle
      let Q := ASDGeometry.Complement G
      let p₀ := fun (q : Completion.Ambient d) (w : E.AmbientFiber q) =>
        E.outer.symmL ℂ q
          (((E.outer (⟨q, w⟩ : TotalSpace SU2Model E.AmbientFiber)).2 0) •
            EuclideanSpace.basisFun (Fin 2) ℂ 0)
      ∀ s : ASDConfiguration.Section E, ASDConfiguration.SmoothSection E s →
        ASDConfiguration.SmoothSection E (fun p => p₀ p.val (s p)) ∧
        ∀ (q : Q) (v : TangentSpace (𝓡 4) q),
          T.reference.val.val (fun p => p₀ p.val (s p)) q v =
            p₀ q.val (T.reference.val.val s q v)
    let split := fun R : ASDSetup.Raw.{0} d ν omega =>
     let E := R.bundle
     let G := R.completion
     letI := G.ambientCharts
     letI := G.ambientManifold
     letI := E.bundle.normedFiber
     letI := E.bundle.hermitianFiber
     letI := E.bundle.realNormedFiber
     letI := E.bundle.scalarTower
     letI := E.bundle.totalTopology
     letI := E.bundle.fiberBundle
     letI := E.bundle.complexVectorBundle
     letI := E.bundle.realVectorBundle
     letI := E.bundle.smoothVectorBundle
     ∃ (L : ASDSectors.LineSector.{0} d G (fun _ => -(0 : ℤ)))
       (e : ASDSectors.SplitBundleIso G L.toFramedLine E),
       (∀ q (w : E.AmbientFiber q), e.val q (((e.val q).symm w).1, 0) =
         E.outer.symmL ℂ q (((E.outer (⟨q, w⟩ : TotalSpace SU2Model E.AmbientFiber)).2 0) •
           EuclideanSpace.basisFun (Fin 2) ℂ 0)) ∧
       ∀ (q : R.normalReduction.neighborhood) (w : E.AmbientFiber q.val),
         e.val q.val (((e.val q.val).symm w).1, 0) = R.normalReduction.projection q w
    ∀ order : ℕ, 5 ≤ order →
    ∀ delta : Bool → ℝ, (∀ e, 0 < delta e) →
    ∃ T : ASDSetup.Raw.{0} d ν omega,
    T.GeometryConditions ∧
    ASDNormalConventions.PositiveNormalConvention T ∧
    ActualFlatNormalConvention T ∧
    ASDCharacteristicNumbers.ReductionEndCondition T.bundle T.normalReduction ∧
    EndpointIndexContracts.AbelianBoundary T ∧ T.BoundaryIsFlat ∧
    ActualSourceFrameReads T ∧ EndFrameMeasurable T ∧ Measured T ∧
    ActualFlatReferenceInputs T ∧
    T.OriginalAdmissionOutput ∧ T.GaugeComparisonOutput ∧
    IsOpenMap (fun a : T.Solution => (Quot.mk _ a : T.ModuliCoequalizer)) ∧
    ASDClosedGraph.WellPosedExtensionGoal T.bundle T.adjoint T.atlas T.metricData.metric
      T.measure T.reference T.nativeAdjoint T.order (fun _ => 1) ∧
    ASDClosedGraph.OriginalPDEAgreementGoal T.bundle T.adjoint T.atlas T.metricData.metric
      T.measure T.reference T.nativeAdjoint T.order (fun _ => 1) ∧
    T.SobolevAdmissionOutput 1 (order - 1) (fun _ => 1) ∧
    T.SobolevAdmissionOutput 2 (order - 2) (fun _ => 1) ∧
    T.SobolevAdmissionOutput 1 order T.weight ∧
    T.SobolevAdmissionOutput 0 (order - 1) T.weight ∧
    T.SobolevAdmissionOutput 2 (order - 1) T.weight ∧
    ASDWeightedGauge.OriginalWeakDomainAgreementGoal T.bundle T.endGeometry
      T.atlas T.metricData.metric T.measure T.reference.val.val T.nativeEnd order ∧
    ASDWeightedGauge.GaugeJetFaithfulGoal T.bundle T.endGeometry
      T.atlas T.metricData.metric T.measure T.reference.val.val T.nativeEnd order ∧
    ASDWeightedGauge.GroupAdmissionGoal T.bundle T.endGeometry
      T.atlas T.metricData.metric T.measure T.reference.val.val T.nativeEnd order ∧
    ASDWeightedGauge.OriginalActionGoal T.bundle T.endGeometry T.atlas
      T.metricData.metric T.measure order T.adjoint T.reference T.nativeAdjoint T.nativeEnd ∧
    ASDWeightedGauge.OrbitEquivalenceGoal T.bundle T.endGeometry T.atlas
      T.metricData.metric T.measure order T.adjoint T.reference T.nativeAdjoint T.nativeEnd
        (fun _ => 1) ∧
    ASDWeightedGauge.ASDInvariantGoal T.bundle T.endGeometry T.atlas
      T.metricData.metric T.measure order T.adjoint T.reference T.nativeAdjoint T.nativeEnd
        (fun _ => 1) ∧
    T.order = order ∧ T.delta = delta ∧
    4 ≤ T.order - 1 ∧ T.boundary = bd ∧ T.measure = μ ∧
    ASDConfiguration.KappaIntegrable T.bundle T.metricData.metric T.measure T.reference ∧
    ASDConfiguration.kappa T.bundle T.metricData.metric T.measure T.reference =
      4 * (p : ℝ) * omega ^ 2 ∧
    data T ∧ keeps T ∧ split T ∧
    KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions
      T (fun _ => True) ∧
    T.EndWeightConditions (fun _ => True) ∧
    letI := T.completion.ambientCharts
    letI := T.completion.ambientManifold
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞
      (fun q : ASDGeometry.Complement T.completion => (T.weight q)⁻¹) := by
  intro K d G T₀ hT hsurf E U red η b omega bd ηe bEnd Abar A href
    ν D atlas χ p μ J H Dref DE S hν hg hp hr hab hk hi data keeps split
    order horder delta hpos
  have hflat : S.BoundaryIsFlat := fun e => (hab e).1
  obtain ⟨R, hgR, hpR, hrR, hfR, _, hbR, _, _, _, hmR, hiR, hkR,
    hdataR, hkeepsR, hsplitR, _⟩ :=
    OriginalTheActualDiagonalInputHasOneMeasuredChargedAndSplitReference.the_actual_diagonal_input_has_one_measured_charged_and_split_reference
      d T₀ hT hsurf η b omega bd ηe bEnd Abar A href ν D atlas χ p
      hg hp hr hflat hk hi
  have haR : EndpointIndexContracts.AbelianBoundary R := by
    unfold EndpointIndexContracts.AbelianBoundary
    rw [hbR]
    exact hab
  obtain ⟨H', D', hchoices⟩ :=
    OriginalOneChargedDiagonalSplitAdmitsEveryPositiveOrderAndWeight.one_charged_diagonal_split_admits_every_positive_order_and_weight
      R p bd hν hbR hgR hpR haR hfR hrR hiR hkR hdataR hkeepsR
  let V : ASDSetup.Raw.{0} d ν omega := { R with endGeometry := H', nativeEnd := D' }
  let W : ASDSetup.Raw.{0} d ν omega := { V with order := order }
  obtain ⟨weight, hchosen⟩ := hchoices order horder delta hpos
  let T := EndpointIndexContracts.withWeight W delta weight
  obtain ⟨hgT, hpT, hnT, hrT, haT, hfT,
    hsT, heT, hmT, hbT, hadm, hcmp, hopen, hext, hpde,
    hu1, hu2, hw1, hw0, hw2, hweak, hjet, hgroup, hact, horbit, hinv,
    hord, _, hdelta, _, _, _, hk4, hb, hm, hiT, hkT,
    hdataT, hkeepsT, hrest⟩ := hchosen
  exact ⟨T, hgT, hpT, hnT, hrT, haT, hfT,
    hsT, heT, hmT, hbT, hadm, hcmp, hopen, hext, hpde,
    hu1, hu2, hw1, hw0, hw2, hweak, hjet, hgroup, hact, horbit, hinv,
    hord, hdelta, hk4, hb, hm.trans hmR, hiT, hkT,
    hdataT, hkeepsT, hsplitR, hrest⟩

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (T₀ : Set (Completion.Ambient d)) (hT : IsOpen T₀)
      (hsurf : Set.range (Completion.surfaceMap d) ⊆ T₀),
    let E := TrivialFramedSU2Bundle.trivialFramedBundle.{0} G
    let U : TopologicalSpace.Opens (Completion.Ambient d) := ⟨T₀, hT⟩
    let red := TrivialNormalReduction.trivialNormalReduction.{0} G U hsurf
    ∀ (η : ∀ q : ASDGeometry.Complement G, TangentSpace (𝓡 4) q →L[ℝ] ℝ)
      (b : ∀ q : Completion.Ambient d, TangentSpace (𝓡 4) q →L[ℝ] ℝ)
      (omega : ℝ) (bd : ASDReference.BoundaryConnections (K := K))
      (ηe bEnd : ∀ e : Bool, ∀ y : KnotHolonomy.Family.KnotComplement.Complement
        (endKnot (K := K) e), TangentSpace (𝓡 3) y →L[ℝ] ℝ)
      (Abar : ASDReference.AmbientConnection E)
      (A : ASDConfiguration.SmoothSU2Connection E),
    DiagonalReferenceWithIntegral.{0} d T₀ hT hsurf η b omega bd ηe bEnd Abar A →
    ∀ (ν : ℕ) (D : ASDGeometry.MetricData G)
      (atlas : ASDAdjoint.OrbifoldAtlas E ν omega) (χ : ℝ → ℝ) (p : ℕ),
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
    let μ := ASDMetricVolumeConstruction.metricVolume G D.metric
    let J := AdjointGeometryConstruction.geometry E
    let H := EndGeometryConstruction.endGeometry E
    let Dref := NativeAdjointConnectionConstruction.nativeAdjointConnection E J A
    let DE := NativeEndConnectionConstruction.nativeEndConnection E H A
    let S : ASDSetup.Raw.{0} d ν omega :=
      ⟨G, E, J, H, atlas, D, μ, A, Dref, DE, 4, (fun _ => 1), (fun _ => 0),
        red, χ, η, Abar, bd⟩
    0 < ν → S.GeometryConditions → ASDNormalConventions.PositiveNormalConvention S →
    ReductionEndCondition S.bundle S.normalReduction →
    (∀ e : Bool,
      KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.IsFlat (bd e) ∧
      ∀ p v, ∃ t : ℝ, (bd e).val p v = t • BoundaryModel.generator) →
    ASDConfiguration.kappa S.bundle S.metricData.metric S.measure S.reference =
      4 * (p : ℝ) * omega ^ 2 →
    ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric S.measure S.reference →
    let data := fun T : ASDSetup.Raw.{0} d ν omega =>
      let E := T.bundle
      let G := T.completion
      letI := G.ambientCharts
      letI := G.ambientManifold
      letI := E.bundle.normedFiber
      letI := E.bundle.hermitianFiber
      letI := E.bundle.realNormedFiber
      letI := E.bundle.scalarTower
      letI := E.bundle.totalTopology
      letI := E.bundle.fiberBundle
      letI := E.bundle.complexVectorBundle
      letI := E.bundle.realVectorBundle
      letI := E.bundle.smoothVectorBundle
      E.outer.baseSet = Set.univ ∧
      E.inner = E.outer ∧
      (∀ q (v w : SU2Model),
        Inner.inner ℂ (E.outer.symmL ℂ q v) (E.outer.symmL ℂ q w) = Inner.inner ℂ v w) ∧
      (∀ q (v w : SU2Model), E.bundle.determinant q
        ![E.outer.symmL ℂ q v, E.outer.symmL ℂ q w] = v 0 * w 1 - v 1 * w 0) ∧
      ∀ (q : T.normalReduction.neighborhood) (w : E.AmbientFiber q.val),
        E.outer.symmL ℂ q.val
          (((E.outer (⟨q.val, w⟩ : TotalSpace SU2Model E.AmbientFiber)).2 0) •
            EuclideanSpace.basisFun (Fin 2) ℂ 0) = T.normalReduction.projection q w
    let keeps := fun T : ASDSetup.Raw.{0} d ν omega =>
      let E := T.bundle
      let G := T.completion
      letI := G.ambientCharts
      letI := G.ambientManifold
      letI := E.bundle.normedFiber
      letI := E.bundle.hermitianFiber
      letI := E.bundle.realNormedFiber
      letI := E.bundle.scalarTower
      letI := E.bundle.totalTopology
      letI := E.bundle.fiberBundle
      letI := E.bundle.complexVectorBundle
      letI := E.bundle.realVectorBundle
      letI := E.bundle.smoothVectorBundle
      let Q := ASDGeometry.Complement G
      let p₀ := fun (q : Completion.Ambient d) (w : E.AmbientFiber q) =>
        E.outer.symmL ℂ q
          (((E.outer (⟨q, w⟩ : TotalSpace SU2Model E.AmbientFiber)).2 0) •
            EuclideanSpace.basisFun (Fin 2) ℂ 0)
      ∀ s : ASDConfiguration.Section E, ASDConfiguration.SmoothSection E s →
        ASDConfiguration.SmoothSection E (fun p => p₀ p.val (s p)) ∧
        ∀ (q : Q) (v : TangentSpace (𝓡 4) q),
          T.reference.val.val (fun p => p₀ p.val (s p)) q v =
            p₀ q.val (T.reference.val.val s q v)
    let split := fun R : ASDSetup.Raw.{0} d ν omega =>
     let E := R.bundle
     let G := R.completion
     letI := G.ambientCharts
     letI := G.ambientManifold
     letI := E.bundle.normedFiber
     letI := E.bundle.hermitianFiber
     letI := E.bundle.realNormedFiber
     letI := E.bundle.scalarTower
     letI := E.bundle.totalTopology
     letI := E.bundle.fiberBundle
     letI := E.bundle.complexVectorBundle
     letI := E.bundle.realVectorBundle
     letI := E.bundle.smoothVectorBundle
     ∃ (L : ASDSectors.LineSector.{0} d G (fun _ => -(0 : ℤ)))
       (e : ASDSectors.SplitBundleIso G L.toFramedLine E),
       (∀ q (w : E.AmbientFiber q), e.val q (((e.val q).symm w).1, 0) =
         E.outer.symmL ℂ q (((E.outer (⟨q, w⟩ : TotalSpace SU2Model E.AmbientFiber)).2 0) •
           EuclideanSpace.basisFun (Fin 2) ℂ 0)) ∧
       ∀ (q : R.normalReduction.neighborhood) (w : E.AmbientFiber q.val),
         e.val q.val (((e.val q.val).symm w).1, 0) = R.normalReduction.projection q w
    ∀ order : ℕ, 5 ≤ order →
    ∀ delta : Bool → ℝ, (∀ e, 0 < delta e) →
    ∃ T : ASDSetup.Raw.{0} d ν omega,
    T.GeometryConditions ∧
    ASDNormalConventions.PositiveNormalConvention T ∧
    ActualFlatNormalConvention T ∧
    ASDCharacteristicNumbers.ReductionEndCondition T.bundle T.normalReduction ∧
    EndpointIndexContracts.AbelianBoundary T ∧ T.BoundaryIsFlat ∧
    ActualSourceFrameReads T ∧ EndFrameMeasurable T ∧ Measured T ∧
    ActualFlatReferenceInputs T ∧
    T.OriginalAdmissionOutput ∧ T.GaugeComparisonOutput ∧
    IsOpenMap (fun a : T.Solution => (Quot.mk _ a : T.ModuliCoequalizer)) ∧
    ASDClosedGraph.WellPosedExtensionGoal T.bundle T.adjoint T.atlas T.metricData.metric
      T.measure T.reference T.nativeAdjoint T.order (fun _ => 1) ∧
    ASDClosedGraph.OriginalPDEAgreementGoal T.bundle T.adjoint T.atlas T.metricData.metric
      T.measure T.reference T.nativeAdjoint T.order (fun _ => 1) ∧
    T.SobolevAdmissionOutput 1 (order - 1) (fun _ => 1) ∧
    T.SobolevAdmissionOutput 2 (order - 2) (fun _ => 1) ∧
    T.SobolevAdmissionOutput 1 order T.weight ∧
    T.SobolevAdmissionOutput 0 (order - 1) T.weight ∧
    T.SobolevAdmissionOutput 2 (order - 1) T.weight ∧
    ASDWeightedGauge.OriginalWeakDomainAgreementGoal T.bundle T.endGeometry
      T.atlas T.metricData.metric T.measure T.reference.val.val T.nativeEnd order ∧
    ASDWeightedGauge.GaugeJetFaithfulGoal T.bundle T.endGeometry
      T.atlas T.metricData.metric T.measure T.reference.val.val T.nativeEnd order ∧
    ASDWeightedGauge.GroupAdmissionGoal T.bundle T.endGeometry
      T.atlas T.metricData.metric T.measure T.reference.val.val T.nativeEnd order ∧
    ASDWeightedGauge.OriginalActionGoal T.bundle T.endGeometry T.atlas
      T.metricData.metric T.measure order T.adjoint T.reference T.nativeAdjoint T.nativeEnd ∧
    ASDWeightedGauge.OrbitEquivalenceGoal T.bundle T.endGeometry T.atlas
      T.metricData.metric T.measure order T.adjoint T.reference T.nativeAdjoint T.nativeEnd
        (fun _ => 1) ∧
    ASDWeightedGauge.ASDInvariantGoal T.bundle T.endGeometry T.atlas
      T.metricData.metric T.measure order T.adjoint T.reference T.nativeAdjoint T.nativeEnd
        (fun _ => 1) ∧
    T.order = order ∧ T.delta = delta ∧
    4 ≤ T.order - 1 ∧ T.boundary = bd ∧ T.measure = μ ∧
    ASDConfiguration.KappaIntegrable T.bundle T.metricData.metric T.measure T.reference ∧
    ASDConfiguration.kappa T.bundle T.metricData.metric T.measure T.reference =
      4 * (p : ℝ) * omega ^ 2 ∧
    data T ∧ keeps T ∧ split T ∧
    KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions
      T (fun _ => True) ∧
    T.EndWeightConditions (fun _ => True) ∧
    letI := T.completion.ambientCharts
    letI := T.completion.ambientManifold
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞
      (fun q : ASDGeometry.Complement T.completion => (T.weight q)⁻¹) := the_original_diagonal_reference_gives_the_exact_charged_escape_input

end KnotHolonomy.ProofExecution20261113.OriginalTheOriginalDiagonalReferenceGivesTheExactChargedEscapeInput
