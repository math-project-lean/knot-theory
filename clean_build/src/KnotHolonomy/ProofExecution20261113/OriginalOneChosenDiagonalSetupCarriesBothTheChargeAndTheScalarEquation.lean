import KnotHolonomy.ProofExecution20261113.OriginalOnePrescribedBoundaryGivesTheChargedMeasuredSplitAtEveryOrder
import KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalCartanPrimitiveEntersTheActualSolutionAndTheSameWeightedRay

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 470000000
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
  (ActualFlatNormalConvention ActualFlatReferenceInputs sameNativeWeakCurvature)

open OriginalASDSelectedSourceUsesItsActualFrames (ActualSourceFrameReads)
open scoped Matrix Matrix.Norms.Elementwise InnerProductSpace ComplexConjugate
open ASDCharacteristicNumbers
open ASDGeometry
open OriginalTheDiagonalReferenceKeepsItsEndEquationsAndCurvatureIntegral

open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Unknotting.DiagramEquivalence
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Interface
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerConstruction.SmoothFlat
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.GaugeGeometry
open OriginalIncomingReferenceHasItsActualZeroRealPreferredPeriod
open OriginalOneTwoEndBoundaryKeepsItsLiteralNativeCollarsAndCubicLattice
open KnotHolonomy.Family KnotHolonomy.Handoff20261011
open KnotHolonomy.Handoff20261011.CanonicalCollarMeridian
open KnotHolonomy.ProofExecution20261021.SourceOriginalRepresentationComparison
open KnotHolonomy.ProofExecution20261021.SourceActualGeometryBindings
open KnotHolonomy.ProofExecution20261021.SourceOriginalCollarGaugeNormalization
open KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open scoped Classical

namespace KnotHolonomy.ProofExecution20261113.OriginalOneChosenDiagonalSetupCarriesBothTheChargeAndTheScalarEquation

theorem one_chosen_diagonal_setup_carries_both_the_charge_and_the_scalar_equation :
  ∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m), x ∈ spectralParameters m →
    ∀ (ν ell : ℕ), 0 < (ν : ℝ) → (ν : ℝ) * x.val = (ell : ℝ) →
    let K := OrientedDoubleTwistEmbedding.actualRepresentative m
    ∀ B : ∀ e : Bool, FlatConnection (ASDGeometry.endKnot (K := K) e),
      let bd : ASDReference.BoundaryConnections (K := K) := fun e => (B e).val
      (B true).val.val = (referenceB m hm x.val).form →
      (∀ (e : Bool) (y : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) e))
          (v : TangentSpace (𝓡 3) y), ∃ c : ℝ, (bd e).val y v = c • BoundaryModel.generator) →
      (∀ a : ℝ, incomingPreferredRadius a < collarExtensionInnerRadius unknotRepresentative →
        incomingPreferredRealPeriod (bd false).val a = 0) →
      (∀ e : Bool, ∃ (β : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (r : ℝ),
        ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
          (fun z : TangentBundle (𝓡 1) Circle => β z.proj z.2) ∧
        0 < r ∧ r ≤ innerRadius (ASDGeometry.endKnot (K := K) e) ∧
        NativeCollarNormalForm (ASDGeometry.endKnot (K := K) e) (bd e).val x.val β r) →
    ∀ d : ImmersedDisk K,
    let data := fun T : ASDSetup.Raw.{0} d ν x.val =>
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
    let keeps := fun T : ASDSetup.Raw.{0} d ν x.val =>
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
    let split := fun R : ASDSetup.Raw.{0} d ν x.val =>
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
    ∃ T : ASDSetup.Raw.{0} d ν x.val,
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
    4 ≤ T.order - 1 ∧ T.boundary = bd ∧
    ASDConfiguration.KappaIntegrable T.bundle T.metricData.metric T.measure T.reference ∧
    ASDConfiguration.kappa T.bundle T.metricData.metric T.measure T.reference =
      4 * (positiveDoublePointCount d : ℝ) * x.val ^ 2 ∧
    data T ∧ keeps T ∧ split T ∧
    (let G := T.completion
     let E := T.bundle
     let g := T.metricData.metric
     let Aref := T.reference.val.val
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
     letI := G.ambientT2
     letI := G.ambientSecondCountable
     letI : MeasurableSpace Q := borel _
     let J := T.adjoint
     letI := J.fiberBundle
     letI := J.vectorBundle
     letI := J.smoothBundle
     let μ := T.measure
     let k := T.order - 1
     let H := ASDAdjoint.CovariantTensor E 1
     let ad := ASDAdjoint.AdjointModel
     let W := fun (V : H) (j : Fin (k+1)) =>
       CovariantSobolev.weightedJet ad g T.nativeAdjoint.val ASDDomains.coefficientBasis
         (fun _ => 1) V j.val
       let N := T.normalReduction.neighborhood
       ∃ (B : ASDClosedGraph.TwoForm E)
         (b : ∀ q : Q, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ)
         (j : ∀ q : Q, ASDAdjoint.Fiber E q),
           (∀ q, ‖j q‖ = 1 ∧ ∀ x : E.Fiber q,
             ASDAdjoint.AdjointFiber.toEnd _ (j q) x =
               Complex.I • ((2 : ℂ) • (show E.Fiber q from p₀ q.val x) - x)) ∧
           (B = fun q => (b q).smulRight (j q)) ∧
           ASDClosedGraph.CurvatureRepresents E Aref B ∧
           (∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
             ∀ hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d),
               let q := ASDGeometry.endPoint G side p hp
               B q = 0 ∧ b q = 0) ∧
           (∀ a : ASDGeometry.Complement G,
             let c := extChartAt (𝓡 4) a
             let φ := c.symm
             let dφ := fun z : Model 4 => mfderiv 𝓘(ℝ, Model 4) (𝓡 4) φ z
             let α : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ) := fun z : Model 4 =>
               (b (φ z)).compContinuousLinearMap (dφ z)
             ∃ W : Set (Model 4), IsOpen W ∧ c a ∈ W ∧ W ⊆ c.target ∧
               ContDiffOn ℝ ∞ α W ∧ ∀ z ∈ W, extDeriv α z = 0) ∧
           (∀ s : Completion.Surface d,
             let C := T.atlas.charts s
             let U := ASDGeometry.uniformizingSource G ν C.chart
             let UN := U ∩ ASDGeometry.uniformizingMap G ν C.chart ⁻¹' (N : Set (Completion.Ambient d))
             IsOpen UN ∧
             ∃ f : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ),
               ContDiffOn ℝ ∞ f U ∧
               (∀ (z : ASDAdjoint.OffAxisSource ν C.chart),
                 (ASDAdjoint.coverPoint ν C.chart z).val ∈ N →
                 ∀ v : Fin 2 → Model 4,
                   f z.val v = b (ASDAdjoint.coverPoint ν C.chart z)
                     (fun i => ASDAdjoint.coverTangent ν C.chart z (v i))) ∧
               (∀ (k : ℤ) (z : Model 4), z ∈ U → ∀ v : Fin 2 → Model 4,
                 f (ASDAdjoint.deckCoordinates ν k z)
                   (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν k) z (v i)) = f z v) ∧
               ∀ z ∈ UN, extDeriv f z = 0) ∧
           let bplus := fun q => (1 / 2 : ℝ) • (b q + ASDGeometry.hodgeAt G g q (b q))
           (∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
             ∀ hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d),
               bplus (ASDGeometry.endPoint G side p hp) = 0) ∧
           ∀ (w : ∀ p : Q, TangentSpace (𝓡 4) p →L[ℝ] ℝ)
             (c : ∀ q : Q, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ)
             (v : ASDAdjoint.CovariantTensor E 1),
             (∀ q X, v q ![X] = w q X • j q) →
             CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel v →
             (∀ X : ASDConfiguration.VectorField (G := G), ASDConfiguration.SmoothVectorField X →
               ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun p => w p (X p))) →
             (∀ X Y : ASDConfiguration.VectorField (G := G),
               ASDConfiguration.SmoothVectorField X → ASDConfiguration.SmoothVectorField Y →
               ∀ q : Q, c q ![X q,Y q] =
                 mvfderiv (𝓡 4) (fun p => w p (Y p)) q (X q) -
                 mvfderiv (𝓡 4) (fun p => w p (X p)) q (Y q) -
                 w q (_root_.VectorField.mlieBracket (𝓡 4) X Y q)) →
             (∀ q, (1 / 2 : ℝ) • (c q + ASDGeometry.hodgeAt G g q (c q)) = -bplus q) →
             (∀ i, MemLp (W v i) 2 μ) →
             let R : H := fun q => (T.weight q)⁻¹ • v q
             CovariantSobolev.SmoothTensor ad R →
             (∀ i, MemLp (W R i) 2 μ) →
             let Z : ASDClosedGraph.TwoForm E := fun q => B q + (c q).smulRight (j q)
             ∃ U : ASDConfiguration.SmoothSU2Connection E,
               U.val.val = ASDAdjoint.addToConnection E Aref v ∧
               (∀ s : ASDConfiguration.Section E, ASDConfiguration.SmoothSection E s →
                 ∀ (q : Q) (X : TangentSpace (𝓡 4) q),
                   U.val.val (fun p => p₀ p.val (s p)) q X = p₀ q.val (U.val.val s q X)) ∧
               ASDClosedGraph.CurvatureRepresents E U.val.val Z ∧
               ASDClosedGraph.selfDualPart E g Z = 0 ∧
               ∃ a : T.Solution,
                 ASDLinearization.RepresentsBackground E J T.atlas g μ T.reference T.nativeAdjoint
                   T.order a.val v ∧
                 (∀ i : Fin (k+1), ⇑(a.val.val i) =ᵐ[μ] W v i) ∧
                 sameNativeWeakCurvature T a.val Z ∧
                 (let row := fun (i : ℕ) (q : Q) => CovariantSobolev.weightedJet ad g
                    T.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) R i q
                  CovariantSobolev.SmoothTensor ad R ∧
                    ∃ l : ℕ, 4 ≤ l ∧
                      ∃ z : ASDDomains.Sobolev E J T.atlas g μ T.reference.val.val T.nativeAdjoint 1 l,
                        ⇑(z.val 0) =ᵐ[μ] row 0)) ∧
    KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions
      T (fun _ => True) ∧
    T.EndWeightConditions (fun _ => True) ∧
    letI := T.completion.ambientCharts
    letI := T.completion.ambientManifold
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞
      (fun q : ASDGeometry.Complement T.completion => (T.weight q)⁻¹) := by
  intro m hm x hx ν ell hν hc K B bd hR hdiag hI hcollar d
    data keeps split order horder delta hpos
  obtain ⟨T, hgT, hpT, hnT, hrT, haT, hfT,
    hsT, heT, hmT, hbT, hadm, hcmp, hopen, hext, hpde,
    hu1, hu2, hw1, hw0, hw2, hweak, hjet, hgroup, hact, horbit, hinv,
    hord, hdelta, hk4, hb, hiT, hkT, hdataT, hkeepsT, hsplitT, hrest⟩ :=
    OriginalOnePrescribedBoundaryGivesTheChargedMeasuredSplitAtEveryOrder.one_prescribed_boundary_gives_the_charged_measured_split_at_every_order
      m hm x hx ν ell hν hc B hR hdiag hI hcollar d order horder delta hpos
  refine ⟨T, hgT, hpT, hnT, hrT, haT, hfT,
    hsT, heT, hmT, hbT, hadm, hcmp, hopen, hext, hpde,
    hu1, hu2, hw1, hw0, hw2, hweak, hjet, hgroup, hact, horbit, hinv,
    hord, hdelta, hk4, hb, hiT, hkT, hdataT, hkeepsT, hsplitT, ?_, hrest⟩
  have hpositive : 0 < ν := by exact_mod_cast hν
  have hab (side : Bool) :
      KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.IsFlat (T.boundary side) ∧
      ∀ p v, ∃ t : ℝ, (T.boundary side).val p v = t • BoundaryModel.generator := by
    rw [hb]
    refine ⟨?_, hdiag side⟩
    intro p v w
    change KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.curvature
      (B side).val p v w = 0
    exact DFunLike.congr_fun (DFunLike.congr_fun ((B side).property p) v) w
  obtain ⟨L, e, he, hn⟩ := hsplitT
  exact OriginalOnePhysicalCartanPrimitiveEntersTheActualSolutionAndTheSameWeightedRay.one_physical_cartan_primitive_enters_the_actual_solution_and_the_same_weighted_ray.{0}
    T hpositive hgT hmT hpde hk4 hab hkeepsT L e he hn

private theorem checkedExpected :
  ∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m), x ∈ spectralParameters m →
    ∀ (ν ell : ℕ), 0 < (ν : ℝ) → (ν : ℝ) * x.val = (ell : ℝ) →
    let K := OrientedDoubleTwistEmbedding.actualRepresentative m
    ∀ B : ∀ e : Bool, FlatConnection (ASDGeometry.endKnot (K := K) e),
      let bd : ASDReference.BoundaryConnections (K := K) := fun e => (B e).val
      (B true).val.val = (referenceB m hm x.val).form →
      (∀ (e : Bool) (y : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) e))
          (v : TangentSpace (𝓡 3) y), ∃ c : ℝ, (bd e).val y v = c • BoundaryModel.generator) →
      (∀ a : ℝ, incomingPreferredRadius a < collarExtensionInnerRadius unknotRepresentative →
        incomingPreferredRealPeriod (bd false).val a = 0) →
      (∀ e : Bool, ∃ (β : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (r : ℝ),
        ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
          (fun z : TangentBundle (𝓡 1) Circle => β z.proj z.2) ∧
        0 < r ∧ r ≤ innerRadius (ASDGeometry.endKnot (K := K) e) ∧
        NativeCollarNormalForm (ASDGeometry.endKnot (K := K) e) (bd e).val x.val β r) →
    ∀ d : ImmersedDisk K,
    let data := fun T : ASDSetup.Raw.{0} d ν x.val =>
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
    let keeps := fun T : ASDSetup.Raw.{0} d ν x.val =>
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
    let split := fun R : ASDSetup.Raw.{0} d ν x.val =>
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
    ∃ T : ASDSetup.Raw.{0} d ν x.val,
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
    4 ≤ T.order - 1 ∧ T.boundary = bd ∧
    ASDConfiguration.KappaIntegrable T.bundle T.metricData.metric T.measure T.reference ∧
    ASDConfiguration.kappa T.bundle T.metricData.metric T.measure T.reference =
      4 * (positiveDoublePointCount d : ℝ) * x.val ^ 2 ∧
    data T ∧ keeps T ∧ split T ∧
    (let G := T.completion
     let E := T.bundle
     let g := T.metricData.metric
     let Aref := T.reference.val.val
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
     letI := G.ambientT2
     letI := G.ambientSecondCountable
     letI : MeasurableSpace Q := borel _
     let J := T.adjoint
     letI := J.fiberBundle
     letI := J.vectorBundle
     letI := J.smoothBundle
     let μ := T.measure
     let k := T.order - 1
     let H := ASDAdjoint.CovariantTensor E 1
     let ad := ASDAdjoint.AdjointModel
     let W := fun (V : H) (j : Fin (k+1)) =>
       CovariantSobolev.weightedJet ad g T.nativeAdjoint.val ASDDomains.coefficientBasis
         (fun _ => 1) V j.val
       let N := T.normalReduction.neighborhood
       ∃ (B : ASDClosedGraph.TwoForm E)
         (b : ∀ q : Q, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ)
         (j : ∀ q : Q, ASDAdjoint.Fiber E q),
           (∀ q, ‖j q‖ = 1 ∧ ∀ x : E.Fiber q,
             ASDAdjoint.AdjointFiber.toEnd _ (j q) x =
               Complex.I • ((2 : ℂ) • (show E.Fiber q from p₀ q.val x) - x)) ∧
           (B = fun q => (b q).smulRight (j q)) ∧
           ASDClosedGraph.CurvatureRepresents E Aref B ∧
           (∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
             ∀ hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d),
               let q := ASDGeometry.endPoint G side p hp
               B q = 0 ∧ b q = 0) ∧
           (∀ a : ASDGeometry.Complement G,
             let c := extChartAt (𝓡 4) a
             let φ := c.symm
             let dφ := fun z : Model 4 => mfderiv 𝓘(ℝ, Model 4) (𝓡 4) φ z
             let α : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ) := fun z : Model 4 =>
               (b (φ z)).compContinuousLinearMap (dφ z)
             ∃ W : Set (Model 4), IsOpen W ∧ c a ∈ W ∧ W ⊆ c.target ∧
               ContDiffOn ℝ ∞ α W ∧ ∀ z ∈ W, extDeriv α z = 0) ∧
           (∀ s : Completion.Surface d,
             let C := T.atlas.charts s
             let U := ASDGeometry.uniformizingSource G ν C.chart
             let UN := U ∩ ASDGeometry.uniformizingMap G ν C.chart ⁻¹' (N : Set (Completion.Ambient d))
             IsOpen UN ∧
             ∃ f : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ),
               ContDiffOn ℝ ∞ f U ∧
               (∀ (z : ASDAdjoint.OffAxisSource ν C.chart),
                 (ASDAdjoint.coverPoint ν C.chart z).val ∈ N →
                 ∀ v : Fin 2 → Model 4,
                   f z.val v = b (ASDAdjoint.coverPoint ν C.chart z)
                     (fun i => ASDAdjoint.coverTangent ν C.chart z (v i))) ∧
               (∀ (k : ℤ) (z : Model 4), z ∈ U → ∀ v : Fin 2 → Model 4,
                 f (ASDAdjoint.deckCoordinates ν k z)
                   (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν k) z (v i)) = f z v) ∧
               ∀ z ∈ UN, extDeriv f z = 0) ∧
           let bplus := fun q => (1 / 2 : ℝ) • (b q + ASDGeometry.hodgeAt G g q (b q))
           (∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
             ∀ hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d),
               bplus (ASDGeometry.endPoint G side p hp) = 0) ∧
           ∀ (w : ∀ p : Q, TangentSpace (𝓡 4) p →L[ℝ] ℝ)
             (c : ∀ q : Q, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ)
             (v : ASDAdjoint.CovariantTensor E 1),
             (∀ q X, v q ![X] = w q X • j q) →
             CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel v →
             (∀ X : ASDConfiguration.VectorField (G := G), ASDConfiguration.SmoothVectorField X →
               ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun p => w p (X p))) →
             (∀ X Y : ASDConfiguration.VectorField (G := G),
               ASDConfiguration.SmoothVectorField X → ASDConfiguration.SmoothVectorField Y →
               ∀ q : Q, c q ![X q,Y q] =
                 mvfderiv (𝓡 4) (fun p => w p (Y p)) q (X q) -
                 mvfderiv (𝓡 4) (fun p => w p (X p)) q (Y q) -
                 w q (_root_.VectorField.mlieBracket (𝓡 4) X Y q)) →
             (∀ q, (1 / 2 : ℝ) • (c q + ASDGeometry.hodgeAt G g q (c q)) = -bplus q) →
             (∀ i, MemLp (W v i) 2 μ) →
             let R : H := fun q => (T.weight q)⁻¹ • v q
             CovariantSobolev.SmoothTensor ad R →
             (∀ i, MemLp (W R i) 2 μ) →
             let Z : ASDClosedGraph.TwoForm E := fun q => B q + (c q).smulRight (j q)
             ∃ U : ASDConfiguration.SmoothSU2Connection E,
               U.val.val = ASDAdjoint.addToConnection E Aref v ∧
               (∀ s : ASDConfiguration.Section E, ASDConfiguration.SmoothSection E s →
                 ∀ (q : Q) (X : TangentSpace (𝓡 4) q),
                   U.val.val (fun p => p₀ p.val (s p)) q X = p₀ q.val (U.val.val s q X)) ∧
               ASDClosedGraph.CurvatureRepresents E U.val.val Z ∧
               ASDClosedGraph.selfDualPart E g Z = 0 ∧
               ∃ a : T.Solution,
                 ASDLinearization.RepresentsBackground E J T.atlas g μ T.reference T.nativeAdjoint
                   T.order a.val v ∧
                 (∀ i : Fin (k+1), ⇑(a.val.val i) =ᵐ[μ] W v i) ∧
                 sameNativeWeakCurvature T a.val Z ∧
                 (let row := fun (i : ℕ) (q : Q) => CovariantSobolev.weightedJet ad g
                    T.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) R i q
                  CovariantSobolev.SmoothTensor ad R ∧
                    ∃ l : ℕ, 4 ≤ l ∧
                      ∃ z : ASDDomains.Sobolev E J T.atlas g μ T.reference.val.val T.nativeAdjoint 1 l,
                        ⇑(z.val 0) =ᵐ[μ] row 0)) ∧
    KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions
      T (fun _ => True) ∧
    T.EndWeightConditions (fun _ => True) ∧
    letI := T.completion.ambientCharts
    letI := T.completion.ambientManifold
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞
      (fun q : ASDGeometry.Complement T.completion => (T.weight q)⁻¹) := one_chosen_diagonal_setup_carries_both_the_charge_and_the_scalar_equation

end KnotHolonomy.ProofExecution20261113.OriginalOneChosenDiagonalSetupCarriesBothTheChargeAndTheScalarEquation
