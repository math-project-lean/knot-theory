import KnotHolonomy.ProofExecution20261113.OriginalOneBorelChangeKeepsTheChargedDiagonalSplitAndEveryCartanCorrection
import KnotHolonomy.ProofExecution20261113.OriginalTheNativeDiagonalSourceHasBothItsFirstColumnAndItsActualReduction
import KnotHolonomy.ProofExecution20261113.AdjointGeometryConstruction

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

open OriginalTheDiagonalReferenceKeepsItsEndEquationsAndCurvatureIntegral
open ASDGeometry

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualDiagonalInputHasOneMeasuredChargedAndSplitReference

theorem the_actual_diagonal_input_has_one_measured_charged_and_split_reference :
  ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (T : Set (Completion.Ambient d)) (hT : IsOpen T)
      (hsurf : Set.range (Completion.surfaceMap d) ⊆ T),
    let E := TrivialFramedSU2Bundle.trivialFramedBundle.{0} G
    let U : TopologicalSpace.Opens (Completion.Ambient d) := ⟨T, hT⟩
    let red := TrivialNormalReduction.trivialNormalReduction.{0} G U hsurf
    ∀ (η : ∀ q : ASDGeometry.Complement G, TangentSpace (𝓡 4) q →L[ℝ] ℝ)
      (b : ∀ q : Completion.Ambient d, TangentSpace (𝓡 4) q →L[ℝ] ℝ)
      (omega : ℝ) (bd : ASDReference.BoundaryConnections (K := K))
      (ηe bEnd : ∀ e : Bool, ∀ y : KnotHolonomy.Family.KnotComplement.Complement
        (endKnot (K := K) e), TangentSpace (𝓡 3) y →L[ℝ] ℝ)
      (Abar : ASDReference.AmbientConnection E)
      (A : ASDConfiguration.SmoothSU2Connection E),
    DiagonalReferenceWithIntegral.{0} d T hT hsurf η b omega bd ηe bEnd Abar A →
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
    S.GeometryConditions → ASDNormalConventions.PositiveNormalConvention S →
    ReductionEndCondition S.bundle S.normalReduction → S.BoundaryIsFlat →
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
    ∃ R : ASDSetup.Raw.{0} d ν omega,
    R.GeometryConditions ∧
    ASDNormalConventions.PositiveNormalConvention R ∧
    ReductionEndCondition R.bundle R.normalReduction ∧
    ActualSourceFrameReads R ∧
    R.BoundaryIsFlat ∧ R.boundary = bd ∧ R.order = 4 ∧
    R.weight = (fun _ => 1) ∧ R.delta = (fun _ => 0) ∧ R.measure = μ ∧
    ASDConfiguration.KappaIntegrable R.bundle R.metricData.metric R.measure R.reference ∧
    ASDConfiguration.kappa R.bundle R.metricData.metric R.measure R.reference =
      4 * (p : ℝ) * omega ^ 2 ∧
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
  intro K d G T hT hsurf E U red η b omega bd ηe bEnd Abar A href
    ν D atlas χ p μ J H Dref DE S hg hp he hf hk hi data keeps
  obtain ⟨hData, hKeep⟩ :=
    OriginalTheNativeDiagonalSourceHasBothItsFirstColumnAndItsActualReduction.the_native_diagonal_source_has_both_its_first_column_and_its_actual_reduction.{0}
      d T hT hsurf η b omega bd ηe bEnd Abar A href
  obtain ⟨R, hgR, hpR, heR, hReads, hFlat, hb, ho, hw, hd, hm, hInt, hCharge,
    hDataR, hKeepR, hSplit, hCartan⟩ :=
    OriginalOneBorelChangeKeepsTheChargedDiagonalSplitAndEveryCartanCorrection.one_borel_change_keeps_the_charged_diagonal_split_and_every_cartan_correction
      S hg hp he hData hKeep
  exact ⟨R, hgR, hpR, heR, hReads, hFlat hf, hb, ho, hw, hd, hm,
    hInt.mpr hi, hCharge.trans hk, hDataR, hKeepR, hSplit, hCartan⟩

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (T : Set (Completion.Ambient d)) (hT : IsOpen T)
      (hsurf : Set.range (Completion.surfaceMap d) ⊆ T),
    let E := TrivialFramedSU2Bundle.trivialFramedBundle.{0} G
    let U : TopologicalSpace.Opens (Completion.Ambient d) := ⟨T, hT⟩
    let red := TrivialNormalReduction.trivialNormalReduction.{0} G U hsurf
    ∀ (η : ∀ q : ASDGeometry.Complement G, TangentSpace (𝓡 4) q →L[ℝ] ℝ)
      (b : ∀ q : Completion.Ambient d, TangentSpace (𝓡 4) q →L[ℝ] ℝ)
      (omega : ℝ) (bd : ASDReference.BoundaryConnections (K := K))
      (ηe bEnd : ∀ e : Bool, ∀ y : KnotHolonomy.Family.KnotComplement.Complement
        (endKnot (K := K) e), TangentSpace (𝓡 3) y →L[ℝ] ℝ)
      (Abar : ASDReference.AmbientConnection E)
      (A : ASDConfiguration.SmoothSU2Connection E),
    DiagonalReferenceWithIntegral.{0} d T hT hsurf η b omega bd ηe bEnd Abar A →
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
    S.GeometryConditions → ASDNormalConventions.PositiveNormalConvention S →
    ReductionEndCondition S.bundle S.normalReduction → S.BoundaryIsFlat →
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
    ∃ R : ASDSetup.Raw.{0} d ν omega,
    R.GeometryConditions ∧
    ASDNormalConventions.PositiveNormalConvention R ∧
    ReductionEndCondition R.bundle R.normalReduction ∧
    ActualSourceFrameReads R ∧
    R.BoundaryIsFlat ∧ R.boundary = bd ∧ R.order = 4 ∧
    R.weight = (fun _ => 1) ∧ R.delta = (fun _ => 0) ∧ R.measure = μ ∧
    ASDConfiguration.KappaIntegrable R.bundle R.metricData.metric R.measure R.reference ∧
    ASDConfiguration.kappa R.bundle R.metricData.metric R.measure R.reference =
      4 * (p : ℝ) * omega ^ 2 ∧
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
          U.val.val (fun p => p₀ p.val (s p)) q v = p₀ q.val (U.val.val s q v) := the_actual_diagonal_input_has_one_measured_charged_and_split_reference

end KnotHolonomy.ProofExecution20261113.OriginalTheActualDiagonalInputHasOneMeasuredChargedAndSplitReference
