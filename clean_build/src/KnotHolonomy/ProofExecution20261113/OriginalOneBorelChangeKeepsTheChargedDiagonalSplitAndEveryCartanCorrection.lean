import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredSourceRetainsItsActualOrientedReference
import KnotHolonomy.ProofExecution20261113.OriginalASDTheMeasuredRawReferenceRetainsItsActualCharge
import KnotHolonomy.ProofExecution20261113.OriginalTheActualMeasuredProjectionAlsoCommutesWithItsCartanCorrection
import KnotHolonomy.ProofExecution20261113.OriginalTheVerySameMeasuredChangeAdmitsTheActualZeroSectorAndItsNormalProjection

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

open scoped Matrix InnerProductSpace ComplexConjugate
open OriginalASDSelectedSourceUsesItsActualFrames (ActualSourceFrameReads)
open ASDCharacteristicNumbers

namespace KnotHolonomy.ProofExecution20261113.OriginalOneBorelChangeKeepsTheChargedDiagonalSplitAndEveryCartanCorrection

private theorem transport_on_fixed_frames :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S R : ASDSetup.Raw.{0} d ν omega)
    (hF : R.bundle.AmbientFiber = S.bundle.AmbientFiber)
    (hN : R.normalReduction.neighborhood = S.normalReduction.neighborhood),
    let A := S.completion.ambientCharts
    let B := R.completion.ambientCharts
    let W := Completion.Ambient d
    let outer := Completion.outerEnd d
    let inner := Completion.innerEndMap d
    let oldBundle := @FramedSU2BundleData.bundle W _ A outer inner S.bundle
    let newBundle := @FramedSU2BundleData.bundle W _ B outer inner R.bundle
    let G := S.completion
    let G' := R.completion
    let P := ASDGeometry.Complement G
    let P' := ASDGeometry.Complement G'
    let Z := Model 4
    let evalRef {I : Completion.Geometry d} (V : FramedSU2Bundle.{0} d I)
        (C : ASDConfiguration.SmoothSU2Connection V) (s : ASDConfiguration.Section V)
        (q : ASDGeometry.Complement I) (v : Z) : V.Fiber q :=
      letI := I.ambientCharts
      C.val.val s q v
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
    HEq (@NativeSU2Bundle.determinant W _ B newBundle)
      (@NativeSU2Bundle.determinant W _ A oldBundle) →
    HEq (@FramedSU2BundleData.outer W _ B outer inner R.bundle)
      (@FramedSU2BundleData.outer W _ A outer inner S.bundle) →
    HEq (@FramedSU2BundleData.inner W _ B outer inner R.bundle)
      (@FramedSU2BundleData.inner W _ A outer inner S.bundle) →
    (∀ q : R.normalReduction.neighborhood, HEq (R.normalReduction.projection q)
      (S.normalReduction.projection ⟨q.val, Eq.mp
        (congrArg (fun V : TopologicalSpace.Opens W => q.val ∈ V) hN) q.property⟩)) →
    (∀ (s : ASDConfiguration.Section S.bundle) (q : P') (v : Z),
      let s' : ASDConfiguration.Section R.bundle := fun p => cast (congrFun hF.symm p.val) (s p)
      HEq (evalRef R.bundle R.reference s' q v)
        (evalRef S.bundle S.reference s q (dComp q v))) →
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
    data S → keeps S → data R ∧ keeps R ∧
    (let E := R.bundle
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
         e.val q.val (((e.val q.val).symm w).1, 0) = R.normalReduction.projection q w) ∧
    let E := R.bundle
    letI := G'.ambientCharts
    letI := G'.ambientManifold
    letI := E.bundle.normedFiber
    letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber
    letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology
    letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle
    letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    let Tan := TangentSpace (𝓡 4) (M := P')
    let p₀ := fun (q : Completion.Ambient d) (w : E.AmbientFiber q) =>
      E.outer.symmL ℂ q
        (((E.outer (⟨q, w⟩ : TotalSpace SU2Model E.AmbientFiber)).2 0) •
          EuclideanSpace.basisFun (Fin 2) ℂ 0)
    ∀ (b : ASDAdjoint.CovariantTensor E 1)
      (U : ASDConfiguration.SmoothSU2Connection E),
      U.val.val = ASDAdjoint.addToConnection E R.reference.val.val b →
      (∀ (q : P') (v : Tan q), ∃ t : ℝ, ∀ w : E.Fiber q,
        ASDAdjoint.AdjointFiber.toEnd _ (b q ![v]) w =
          t • (Complex.I • ((2 : ℂ) • (show E.Fiber q from p₀ q.val w) - w))) →
      ∀ s : ASDConfiguration.Section E, ASDConfiguration.SmoothSection E s →
        ∀ (q : P') (v : Tan q),
          U.val.val (fun p => p₀ p.val (s p)) q v = p₀ q.val (U.val.val s q v) := by
  intro K d ν omega S R hF hN
    A B W outer inner oldBundle newBundle G G' P P' Z evalRef dComp
    hAtlas hNorm hHerm hReal hTower hTop hFB hCV hRV hDet hOuter hInner hProj hRef
    data keeps hData hKeep
  obtain ⟨hDataR, hKeepR, hCartan⟩ :=
    OriginalTheActualMeasuredProjectionAlsoCommutesWithItsCartanCorrection.the_actual_measured_projection_also_commutes_with_its_cartan_correction.{0}
      S R hF hN hAtlas hNorm hHerm hReal hTower hTop hFB hCV hRV hDet
      hOuter hInner hProj hRef hData hKeep
  obtain ⟨_hFrame, hSplit⟩ :=
    OriginalTheVerySameMeasuredChangeAdmitsTheActualZeroSectorAndItsNormalProjection.the_very_same_measured_change_admits_the_actual_zero_sector_and_its_normal_projection
      S R hF hN hNorm hHerm hTop hDet hOuter hInner hProj hData
  exact ⟨hDataR, hKeepR, hSplit, hCartan⟩

theorem one_borel_change_keeps_the_charged_diagonal_split_and_every_cartan_correction :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{0} d ν omega),
    S.GeometryConditions → ASDNormalConventions.PositiveNormalConvention S →
    ReductionEndCondition S.bundle S.normalReduction →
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
    ∃ R : ASDSetup.Raw.{0} d ν omega,
    R.GeometryConditions ∧
    ASDNormalConventions.PositiveNormalConvention R ∧
    ReductionEndCondition R.bundle R.normalReduction ∧
    ActualSourceFrameReads R ∧
    (S.BoundaryIsFlat → R.BoundaryIsFlat) ∧
    R.boundary = S.boundary ∧ R.order = S.order ∧ R.weight = S.weight ∧
    R.delta = S.delta ∧ R.measure = S.measure ∧
    (ASDConfiguration.KappaIntegrable R.bundle R.metricData.metric R.measure R.reference ↔
      ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric S.measure S.reference) ∧
    ASDConfiguration.kappa R.bundle R.metricData.metric R.measure R.reference =
      ASDConfiguration.kappa S.bundle S.metricData.metric S.measure S.reference ∧
    data R ∧ keeps R ∧
    (let E := R.bundle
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
         e.val q.val (((e.val q.val).symm w).1, 0) = R.normalReduction.projection q w) ∧
    let G' := R.completion
    let P' := ASDGeometry.Complement G'
    let E := R.bundle
    letI := G'.ambientCharts
    letI := G'.ambientManifold
    letI := E.bundle.normedFiber
    letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber
    letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology
    letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle
    letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    let Tan := TangentSpace (𝓡 4) (M := P')
    let p₀ := fun (q : Completion.Ambient d) (w : E.AmbientFiber q) =>
      E.outer.symmL ℂ q
        (((E.outer (⟨q, w⟩ : TotalSpace SU2Model E.AmbientFiber)).2 0) •
          EuclideanSpace.basisFun (Fin 2) ℂ 0)
    ∀ (b : ASDAdjoint.CovariantTensor E 1)
      (U : ASDConfiguration.SmoothSU2Connection E),
      U.val.val = ASDAdjoint.addToConnection E R.reference.val.val b →
      (∀ (q : P') (v : Tan q), ∃ t : ℝ, ∀ w : E.Fiber q,
        ASDAdjoint.AdjointFiber.toEnd _ (b q ![v]) w =
          t • (Complex.I • ((2 : ℂ) • (show E.Fiber q from p₀ q.val w) - w))) →
      ∀ s : ASDConfiguration.Section E, ASDConfiguration.SmoothSection E s →
        ∀ (q : P') (v : Tan q),
          U.val.val (fun p => p₀ p.val (s p)) q v = p₀ q.val (U.val.val s q v) := by
  intro K d ν omega S hg hp he data keeps hData hKeep
  obtain ⟨R, hF, hN, _hAdj, hGeometry, hPositive, hReduction, hReads, hFlat,
    hb, ho, hw, hd, hm, _hcut, hAtlas, _hSurfaceCharts, _hSurfaceOrientation, _hComplement,
    hNorm, hHerm, hReal, hTower, hTopology, hFiber, hComplex, hVector,
    hDeterminant, hOuter, hInner, _hAmbientOrientation, _hNormalCharts,
    _hSurfaceMetrics, _hNormalConnections, hProjection, _hAction, _hRange,
    _hReduced, _hAmbientValue, hReferenceValue, _hEtaValue, hMetricValue,
    hComplementOrientation, _hHodge, _hLocalLift, _hWeight⟩ :=
    OriginalASDMeasuredSourceRetainsItsActualOrientedReference.the_measured_source_retains_its_actual_oriented_reference.{0}
      S hg hp he
  obtain ⟨_hPoint, hi, hk, _hRest⟩ :=
    OriginalASDTheMeasuredRawReferenceRetainsItsActualCharge.the_measured_raw_reference_retains_its_actual_charge.{0}
      S R hF hGeometry hm hAtlas hNorm hHerm hReal hTower hTopology hFiber hComplex
      hVector hReferenceValue hMetricValue hComplementOrientation
  exact ⟨R, hGeometry, hPositive, hReduction, hReads, hFlat, hb, ho, hw, hd, hm, hi, hk,
    transport_on_fixed_frames S R hF hN hAtlas hNorm hHerm hReal hTower hTopology
      hFiber hComplex hVector hDeterminant hOuter hInner hProjection hReferenceValue
      hData hKeep⟩

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{0} d ν omega),
    S.GeometryConditions → ASDNormalConventions.PositiveNormalConvention S →
    ReductionEndCondition S.bundle S.normalReduction →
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
    ∃ R : ASDSetup.Raw.{0} d ν omega,
    R.GeometryConditions ∧
    ASDNormalConventions.PositiveNormalConvention R ∧
    ReductionEndCondition R.bundle R.normalReduction ∧
    ActualSourceFrameReads R ∧
    (S.BoundaryIsFlat → R.BoundaryIsFlat) ∧
    R.boundary = S.boundary ∧ R.order = S.order ∧ R.weight = S.weight ∧
    R.delta = S.delta ∧ R.measure = S.measure ∧
    (ASDConfiguration.KappaIntegrable R.bundle R.metricData.metric R.measure R.reference ↔
      ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric S.measure S.reference) ∧
    ASDConfiguration.kappa R.bundle R.metricData.metric R.measure R.reference =
      ASDConfiguration.kappa S.bundle S.metricData.metric S.measure S.reference ∧
    data R ∧ keeps R ∧
    (let E := R.bundle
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
         e.val q.val (((e.val q.val).symm w).1, 0) = R.normalReduction.projection q w) ∧
    let G' := R.completion
    let P' := ASDGeometry.Complement G'
    let E := R.bundle
    letI := G'.ambientCharts
    letI := G'.ambientManifold
    letI := E.bundle.normedFiber
    letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber
    letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology
    letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle
    letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    let Tan := TangentSpace (𝓡 4) (M := P')
    let p₀ := fun (q : Completion.Ambient d) (w : E.AmbientFiber q) =>
      E.outer.symmL ℂ q
        (((E.outer (⟨q, w⟩ : TotalSpace SU2Model E.AmbientFiber)).2 0) •
          EuclideanSpace.basisFun (Fin 2) ℂ 0)
    ∀ (b : ASDAdjoint.CovariantTensor E 1)
      (U : ASDConfiguration.SmoothSU2Connection E),
      U.val.val = ASDAdjoint.addToConnection E R.reference.val.val b →
      (∀ (q : P') (v : Tan q), ∃ t : ℝ, ∀ w : E.Fiber q,
        ASDAdjoint.AdjointFiber.toEnd _ (b q ![v]) w =
          t • (Complex.I • ((2 : ℂ) • (show E.Fiber q from p₀ q.val w) - w))) →
      ∀ s : ASDConfiguration.Section E, ASDConfiguration.SmoothSection E s →
        ∀ (q : P') (v : Tan q),
          U.val.val (fun p => p₀ p.val (s p)) q v = p₀ q.val (U.val.val s q v) := one_borel_change_keeps_the_charged_diagonal_split_and_every_cartan_correction

end KnotHolonomy.ProofExecution20261113.OriginalOneBorelChangeKeepsTheChargedDiagonalSplitAndEveryCartanCorrection
