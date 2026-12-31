import KnotHolonomy.ProofExecution20261113.OriginalOneBorelEndSelectionAdmitsEveryOrderAndWeight
import KnotHolonomy.ProofExecution20261113.OriginalASDActualRegularEndWeightExists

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

namespace KnotHolonomy.ProofExecution20261113.OriginalOneChargedDiagonalSplitAdmitsEveryPositiveOrderAndWeight

/-- Select the measurable end geometry once. The decay rates determine a
regular weight only after the Sobolev order has been chosen. -/
theorem one_charged_diagonal_split_admits_every_positive_order_and_weight :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{0} d ν omega) (p : ℕ)
    (bd : ASDReference.BoundaryConnections (K := K)),
    0 < ν → S.boundary = bd →
    S.GeometryConditions → ASDNormalConventions.PositiveNormalConvention S →
    EndpointIndexContracts.AbelianBoundary S → ActualSourceFrameReads S →
    ASDCharacteristicNumbers.ReductionEndCondition S.bundle S.normalReduction →
    ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric S.measure S.reference →
    ASDConfiguration.kappa S.bundle S.metricData.metric S.measure S.reference =
      4 * (p : ℝ) * omega ^ 2 →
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
    data S → keeps S →
    ∃ (H : ASDWeightedGauge.EndGeometry S.bundle)
      (D : ASDWeightedGauge.NativeEndConnection S.bundle H S.reference.val.val),
    let R : ASDSetup.Raw.{0} d ν omega := { S with endGeometry := H, nativeEnd := D }
    ∀ order : ℕ, 5 ≤ order →
    ∀ delta : Bool → ℝ, (∀ e, 0 < delta e) →
    ∃ weight : ASDGeometry.Complement R.completion → ℝ,
    let U : ASDSetup.Raw.{0} d ν omega := { R with order := order }
    let T := EndpointIndexContracts.withWeight U delta weight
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
    T.SobolevAdmissionOutput 1 order weight ∧
    T.SobolevAdmissionOutput 0 (order - 1) weight ∧
    T.SobolevAdmissionOutput 2 (order - 1) weight ∧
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
    T.order = order ∧ T.weight = weight ∧ T.delta = delta ∧
    T.Configuration = U.Configuration ∧ T.Solution = U.Solution ∧
    (∀ a b : U.Configuration, T.Equivalent a b ↔ U.Equivalent a b) ∧
    4 ≤ T.order - 1 ∧ T.boundary = bd ∧ T.measure = S.measure ∧
    ASDConfiguration.KappaIntegrable T.bundle T.metricData.metric T.measure T.reference ∧
    ASDConfiguration.kappa T.bundle T.metricData.metric T.measure T.reference =
      4 * (p : ℝ) * omega ^ 2 ∧
    data T ∧ keeps T ∧
    KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions
      T (fun _ => True) ∧
    T.EndWeightConditions (fun _ => True) ∧
    letI := T.completion.ambientCharts
    letI := T.completion.ambientManifold
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞
      (fun q : ASDGeometry.Complement T.completion => (T.weight q)⁻¹) := by
  intro K d ν omega S p bd hν hb hg hp ha hf hr hi hk data keeps
    hdata hkeeps
  obtain ⟨H, D, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hAll⟩ :=
    OriginalOneBorelEndSelectionAdmitsEveryOrderAndWeight.oneBorelEndSelectionAdmitsEveryOrderAndWeight.{0}
      S hν hg hp ha hf hr
  refine ⟨H, D, ?_⟩
  intro R order horder delta hdeltaPos
  let U : ASDSetup.Raw.{0} d ν omega := { R with order := order }
  have hk4 : 4 ≤ order - 1 := Nat.sub_le_sub_right horder 1
  have ho4 : 4 ≤ order := Nat.le_trans (by decide : 4 ≤ 5) horder
  -- Only geometry is read from the unit-weight specialization.
  have hgu : U.GeometryConditions := (hAll order ho4 (fun _ => 1) delta).1
  obtain ⟨weight, hregular, hend, hsmooth⟩ :=
    OriginalASDActualRegularEndWeightExists.the_same_original_raw_admits_positive_regular_weights_at_both_ends.{0}
      U hν hgu (fun _ => True) delta (fun e _ => hdeltaPos e)
  -- All of the following admissions refer to the selected regular weight.
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hweighted⟩ :=
    hAll order ho4 weight delta
  obtain ⟨hgT, hpT, hnT, hrT, haT, hfT,
    hsT, heT, hmT, hbT, hadm, hcmp, hopen, hext, hpde,
    hu1, hu2, hw1, hw0, hw2, hweak, hjet, hgroup, hact, horbit, hinv,
    hord, hweight, hdelta, hcfg, hsol, hequiv, _⟩ := hweighted
  exact ⟨weight, hgT, hpT, hnT, hrT, haT, hfT,
    hsT, heT, hmT, hbT, hadm, hcmp, hopen, hext, hpde,
    hu1, hu2, hw1, hw0, hw2, hweak, hjet, hgroup, hact, horbit, hinv,
    hord, hweight, hdelta, hcfg, hsol, hequiv, hk4, hb, rfl, hi, hk,
    hdata, hkeeps, hregular, hend, hsmooth⟩

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{0} d ν omega) (p : ℕ)
    (bd : ASDReference.BoundaryConnections (K := K)),
    0 < ν → S.boundary = bd →
    S.GeometryConditions → ASDNormalConventions.PositiveNormalConvention S →
    EndpointIndexContracts.AbelianBoundary S → ActualSourceFrameReads S →
    ASDCharacteristicNumbers.ReductionEndCondition S.bundle S.normalReduction →
    ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric S.measure S.reference →
    ASDConfiguration.kappa S.bundle S.metricData.metric S.measure S.reference =
      4 * (p : ℝ) * omega ^ 2 →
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
    data S → keeps S →
    ∃ (H : ASDWeightedGauge.EndGeometry S.bundle)
      (D : ASDWeightedGauge.NativeEndConnection S.bundle H S.reference.val.val),
    let R : ASDSetup.Raw.{0} d ν omega := { S with endGeometry := H, nativeEnd := D }
    ∀ order : ℕ, 5 ≤ order →
    ∀ delta : Bool → ℝ, (∀ e, 0 < delta e) →
    ∃ weight : ASDGeometry.Complement R.completion → ℝ,
    let U : ASDSetup.Raw.{0} d ν omega := { R with order := order }
    let T := EndpointIndexContracts.withWeight U delta weight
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
    T.SobolevAdmissionOutput 1 order weight ∧
    T.SobolevAdmissionOutput 0 (order - 1) weight ∧
    T.SobolevAdmissionOutput 2 (order - 1) weight ∧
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
    T.order = order ∧ T.weight = weight ∧ T.delta = delta ∧
    T.Configuration = U.Configuration ∧ T.Solution = U.Solution ∧
    (∀ a b : U.Configuration, T.Equivalent a b ↔ U.Equivalent a b) ∧
    4 ≤ T.order - 1 ∧ T.boundary = bd ∧ T.measure = S.measure ∧
    ASDConfiguration.KappaIntegrable T.bundle T.metricData.metric T.measure T.reference ∧
    ASDConfiguration.kappa T.bundle T.metricData.metric T.measure T.reference =
      4 * (p : ℝ) * omega ^ 2 ∧
    data T ∧ keeps T ∧
    KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions
      T (fun _ => True) ∧
    T.EndWeightConditions (fun _ => True) ∧
    letI := T.completion.ambientCharts
    letI := T.completion.ambientManifold
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞
      (fun q : ASDGeometry.Complement T.completion => (T.weight q)⁻¹) := one_charged_diagonal_split_admits_every_positive_order_and_weight

end KnotHolonomy.ProofExecution20261113.OriginalOneChargedDiagonalSplitAdmitsEveryPositiveOrderAndWeight
