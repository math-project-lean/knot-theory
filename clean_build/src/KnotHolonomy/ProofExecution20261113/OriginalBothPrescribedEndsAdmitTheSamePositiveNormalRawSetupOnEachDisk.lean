import KnotHolonomy.ProofExecution20261113.OriginalBothPrescribedEndsShareOneJointReferenceAndItsActualCurvatureIntegral
import KnotHolonomy.ProofExecution20261113.OriginalTheCanonicalNativeConnectionsGiveOnePositiveNormalRawSetup

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 42000000

open Set Function Filter Topology Manifold Bundle MeasureTheory
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise InnerProductSpace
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
open KnotHolonomy.ProofExecution20261113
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
local notation "G₀" => CompletionGeometryAssembly.geometryData
local notation "IA" => 𝓡 4
local notation "I₃" => 𝓡 3
open KnotHolonomy.ProofExecution20261113.OriginalTheTwoNativeCollarLongitudesHaveTheirExactRealRimPeriods
open KnotHolonomy.Family.DoubleTwistCanonicalPeripheral
open CompletionNormalQuotientTransport CompletionNormalQuotientTopology
open CompletionNormalQuotientLocalFactory CompletionNormalQuotientTrivialization
open CompletionNormalFiberBundle CompletionNormalVectorBundle
open CompletionNormalMetricSeam
open CompletionNativeEndNormalMetric
open CompletionRelativeNormalMetric
open CompletionOrientedNormalFrame
open OriginalRelativeNormalDisksShareOnePositiveTubularRadius
open OriginalOrderedFourCoordinatesCoverTheRelativeNormalDiskBundle
open OriginalASDLinearizationToNativeFredholm
open OriginalRelativeNormalMetricGivesASmoothSquaredRadius
open OriginalRelativeTubeCarriesAdaptedNormalChartsOfOneRadius
open KnotHolonomy.Dots.Development.SingularAnalysis
open ASDGeometry
open OriginalTubeAndEndBilinearFormsAgreeAboveHalf
open scoped _root_.Topology Bundle Manifold ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.FullContracts20261013.ASDSectors
open ASDAdjoint AdjointUnitaryConjugation
open TrivialFramedSU2Bundle TrivialNormalReduction
open OriginalPrescribedCutoffMatchesBothEntireEnds
open OriginalOneSmallMetricTubeSupportsTheSameSmoothCovectorOnBothEnds
open OriginalOneMetricTubeCarriesTheActualReducedAtlasAndEveryAngularCutoff
open OriginalOneReducedAtlasAndBothPrescribedEndsShareTheSameSmoothReplacement
open OriginalTheDiagonalReferenceKeepsItsEndEquationsAndCurvatureIntegral

open OriginalOneReducedAtlasCarriesTheActualDiagonalReferenceAndItsKappaIntegral
open OriginalTheDiagonalReferenceOnTheActualAtlasHasItsCanonicalVolumeAndNativeLifts

open OriginalBothPrescribedEndsShareOneJointReferenceAndItsActualCurvatureIntegral
open OriginalTheCanonicalNativeConnectionsGiveOnePositiveNormalRawSetup

namespace KnotHolonomy.ProofExecution20261113.OriginalBothPrescribedEndsAdmitTheSamePositiveNormalRawSetupOnEachDisk

universe u

/-- The boundary pair and its two periods precede the choice of disk.
The order and weights can be changed after choosing the disk and atlas. -/
theorem bothPrescribedEndsAdmitTheSamePositiveNormalRawSetupOnEachDisk :
∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m), x ∈ spectralParameters m →
    ∀ (ν ell : ℕ), 0 < (ν : ℝ) → (ν : ℝ) * x.val = (ell : ℝ) →
    let K := OrientedDoubleTwistEmbedding.actualRepresentative m
    ∃ B : ∀ e : Bool, FlatConnection (ASDGeometry.endKnot (K := K) e),
      let bd : ASDReference.BoundaryConnections (K := K) := fun e => (B e).val
      (B true).val.val = (referenceB m hm x.val).form ∧
      ASDReference.BoundaryNormalForm ν ell bd ∧
      (∀ (e : Bool) (y : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) e))
          (v : TangentSpace (𝓡 3) y), ∃ c : ℝ, (bd e).val y v = c • BoundaryModel.generator) ∧
      (∀ a : ℝ, incomingPreferredRadius a < collarExtensionInnerRadius unknotRepresentative →
        incomingPreferredRealPeriod (bd false).val a = 0) ∧
      (∀ (disk : ImmersedDisk K) (S : ASDSetup.Raw.{u} disk ν x.val),
        S.boundary = bd → S.BoundaryIsFlat) ∧
      ∃ (β : Bool → ((s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)) (r : Bool → ℝ),
        (∀ e, ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
          (fun z : TangentBundle (𝓡 1) Circle => β e z.proj z.2) ∧
          0 < r e ∧ r e ≤ innerRadius (ASDGeometry.endKnot (K := K) e) ∧
          NativeCollarNormalForm (ASDGeometry.endKnot (K := K) e) (bd e).val x.val (β e) (r e)) ∧
        (∫ θ in Icc (-Real.pi) Real.pi, β true (Circle.exp θ)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp θ ((NormedSpace.fromTangentSpace (𝕜 := ℝ) θ).symm 1))) =
          -(x.val * (2 * Real.pi)) * (correctionInteger m : ℝ) ∧
        (∫ θ in Icc (-Real.pi) Real.pi, β false (Circle.exp θ)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp θ ((NormedSpace.fromTangentSpace (𝕜 := ℝ) θ).symm 1))) = 0 ∧
  ∀ d : ImmersedDisk K,
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  let X := ASDGeometry.Complement G
  MetricGoal G ν ∧
  ∃ (W : Completion.Surface d → Set (Model 2))
    (b : Completion.Surface d → SmoothMetric (n := 2) (Model 2))
    (A : Completion.Surface d → Model 2 → Model 2 →L[ℝ] ℝ),
    (∀ a, ∀ y ∈ W a, A a y = CompletionScalarNormalReadout.chartConnection d a y) ∧
    (∀ a : Completion.Surface d,
      let χ := surfaceChart d a
      IsOpen (W a) ∧ χ.symm a ∈ W a ∧ W a ⊆ χ.source ∧ ContDiff ℝ ∞ (A a)) ∧
  ∃ s : ℝ, 0 < s ∧
      (∀ e : Bool, s ≤ innerRadius (endKnot (K := K) e)) ∧
    ∃ (g : SmoothMetric (n := 4) X) (D' : Completion.Surface d → AdaptedNormalChart G),
      (∀ a, ASDNormalConventions.PositiveNormalChartCondition G (D' a)) ∧
      ASDNormalConventions.NormalConnectionCompatibility G ⟨g, D', b, A⟩ ∧
      MetricConditions G ν ⟨g, D', b, A⟩ ∧
    ∃ (P : Completion.Ambient d → Completion.Ambient d)
      (O : ℝ → Set (Completion.Ambient d))
      (L₀ : Completion.Surface d → Model 2 → Completion.Ambient d),
    (∀ a : ℝ, 0 < a → a < s / 2 →
      IsOpen (O a) ∧ range (Completion.surfaceMap d) ⊆ O a ∧
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ P (O a)) ∧
    (∀ a : ℝ, 0 < a → a < s / 2 →
      ∀ (e : Bool) (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
      let k := ASDGeometry.endKnot (K := K) e
      let y := openEndMap (d := d) e p
      (y ∈ O a ↔ ∃ w : Source, ‖w.2‖ < a ∧ tubeMap k w = p.1) ∧
      (y ∈ O a → ∃ w : Source, w ∈ (tubeDomainOpen k : Set Source) ∧
        tubeMap k w = p.1 ∧ P y = openEndMap (d := d) e (k w.1, p.2))) ∧
    (∀ t, IsOpen (W t) ∧ ContMDiffOn 𝓘(ℝ, Model 2) (𝓡 4) ∞ (L₀ t) (W t) ∧
      ∀ (ν : ℕ) (z : Model 4), z ∈ uniformizingSource G ν (D' t) →
        ASDGeometry.normalProjection z = 0 → baseCoordinates z ∈ W t ∧
        (∀ᶠ w in 𝓝 z, P ((D' t).chart w) = L₀ t (baseCoordinates w))) ∧
    (∀ a : ℝ, 0 < a → a < s / 2 →
      MapsTo P (O a) (O a) ∧ EqOn (P ∘ P) P (O a) ∧
      O a ⊆ ⋃ t, (D' t).chart.target) ∧
    (∀ t, L₀ t = Completion.surfaceMap d ∘ surfaceChart d t) ∧
    (∀ t, (D' t).chart.source =
      {w | baseCoordinates w ∈ W t ∧ normalRadius w < s / 2}) ∧
    (∀ t, ∀ w ∈ (D' t).chart.source,
      P ((D' t).chart w) = L₀ t (baseCoordinates w) ∧
      (∀ a : ℝ, 0 < a → ((D' t).chart w ∈ O a ↔ normalRadius w < a))) ∧
    let V₀ := ⋃ a, (D' a).chart.target
    ∃ (hT : IsOpen V₀) (hsurf : range (Completion.surfaceMap d) ⊆ V₀),
    let E := TrivialFramedSU2Bundle.trivialFramedBundle.{u} G
    let U₀ : TopologicalSpace.Opens (Completion.Ambient d) := ⟨V₀, hT⟩
    let red := TrivialNormalReduction.trivialNormalReduction.{u} G U₀ hsurf
    red.neighborhood = U₀ ∧
    ASDCharacteristicNumbers.ReductionEndCondition E red ∧
    ∃ (U : Circle → SU2Model ≃ₗᵢ[ℂ] SU2Model)
      (F : ∀ q : ASDGeometry.Complement G, E.Fiber q ≃ₗᵢ[ℂ] SU2Model)
      (I : ℤ → AdjointModel ≃ₗᵢ[ℝ] AdjointModel),
      (∀ (c : Circle) (v : SU2Model),
        U c v = WithLp.toLp 2 (fun i => ∑ j : Fin 2,
          ((CompatibleCover.deckGauge ell c :
            KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) i j) * v j)) ∧
      (∀ (c : Circle) (v : SU2Model),
        U c v 0 = (((c ^ ell)⁻¹ : Circle) : ℂ) * v 0 ∧
        U c v 1 = ((c ^ ell : Circle) : ℂ) * v 1) ∧
      (∀ (c : Circle) (v : SU2Model),
        (U c).symm v 0 = ((c ^ ell : Circle) : ℂ) * v 0 ∧
        (U c).symm v 1 = (((c ^ ell)⁻¹ : Circle) : ℂ) * v 1) ∧
      (∀ (k : ℤ) (v : SU2Model),
        U (deckCircle ν k) v = deckUnitaryAction ν ell k v) ∧
      (∀ (q : ASDGeometry.Complement G) (v : E.Fiber q),
        F q v = (E.outer (⟨q.val, v⟩ : TotalSpace SU2Model E.AmbientFiber)).2) ∧
      (∀ (q : ASDGeometry.Complement G) (v : SU2Model),
        (F q).symm v = E.outer.symmL ℂ q.val v) ∧
      (∀ (side : Bool) (q : ASDGeometry.Complement G) (v : E.Fiber q),
        ASDReference.endCoefficient E side q v = F q v) ∧
      ContMDiff ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun p : ASDGeometry.Complement G × SU2Model =>
          (⟨p.1, (F p.1).symm p.2⟩ : TotalSpace SU2Model E.Fiber)) ∧
      (∀ s : OriginalSection E, SmoothOriginalSection E s ↔
        ContMDiff (𝓡 4) 𝓘(ℝ, SU2Model) ∞ (fun q => F q (s q))) ∧
      (∀ (k : ℤ) (v : SU2Model),
        (U (deckCircle ν k)).symm v = deckUnitaryAction ν ell (-k) v) ∧
      (∀ a b : Circle, (U a).symm.trans (U b) = U (b / a)) ∧
      ∃ atlas : OrbifoldAtlas E ν x.val,
        ASDReference.AtlasReductionCondition E ⟨g, D', b, A⟩ red atlas ∧
        let family := atlas.charts
        (∀ s, (family s).chart = D' s) ∧
        (∀ s, Completion.surfaceMap d s ∈ (family s).chart.chart.target) ∧
        (∀ s : Completion.Surface d,
        let L := family s
        L.ell = ell ∧
        L.isotropy = I ∧
        let B := L.chart
        let θ := fun z : OffAxisSource (G := G) ν B =>
          CompatibleCover.normalPhase (ASDGeometry.normalProjection z.val)
        (∀ z : OffAxisSource (G := G) ν B,
          L.unitaryFrame z = (F (coverPoint ν B z)).trans (U (θ z))) ∧
        (∀ z : OffAxisSource (G := G) ν B,
          L.fiberIsometry z = adjointConjugation E (coverPoint ν B z)
            ((F (coverPoint ν B z)).trans (U (θ z)))) ∧
        (∀ (z : OffAxisSource (G := G) ν B) (T : AdjointModel),
          AdjointFiber.toEnd _ ((L.fiberIsometry z).symm T) =
            (L.unitaryFrame z).symm.conjStarAlgEquiv (AdjointFiber.toEnd _ T)) ∧
        (∀ (k : ℤ) (z : Model 4), z ∈ OffAxisSource (G := G) ν B →
          deckCoordinates ν k z ∈ OffAxisSource (G := G) ν B) ∧
        (∀ (k : ℤ) (z w : OffAxisSource (G := G) ν B),
          w.val = deckCoordinates ν k z.val →
          coverPoint ν B w = coverPoint ν B z ∧
          θ w = deckCircle ν k * θ z ∧
          (∀ v : SU2Model, U (θ w) v = deckUnitaryAction ν ell k (U (θ z) v)) ∧
          (∀ v : SU2Model,
            (U (θ w)).symm v = (U (θ z)).symm (deckUnitaryAction ν ell (-k) v))) ∧
        (∀ (k : ℤ) (z w : OffAxisSource (G := G) ν B),
          w.val = deckCoordinates ν k z.val →
          ∀ (hbase : coverPoint ν B w = coverPoint ν B z)
            (v : E.Fiber (coverPoint ν B z)),
            L.unitaryFrame w (hbase.symm ▸ v) = deckUnitaryAction ν ell k (L.unitaryFrame z v)) ∧
        (∀ (k : ℤ) (z w : OffAxisSource (G := G) ν B),
          w.val = deckCoordinates ν k z.val →
          ∀ (hbase : coverPoint ν B w = coverPoint ν B z) (v : SU2Model),
            (L.unitaryFrame w).symm v =
              (hbase.symm ▸ (L.unitaryFrame z).symm (deckUnitaryAction ν ell (-k) v))) ∧
        (∀ (z : OffAxisSource (G := G) ν B) (v w : SU2Model),
          E.bundle.determinant (coverPoint ν B z).val ![(L.unitaryFrame z).symm v, (L.unitaryFrame z).symm w] =
            v 0 * w 1 - v 1 * w 0) ∧
        (∀ hOpen : IsOpen (OffAxisSource (G := G) ν B),
          let O : TopologicalSpace.Opens (Model 4) := ⟨OffAxisSource (G := G) ν B, hOpen⟩
          ContMDiff 𝓘(ℝ, Model 4) (𝓡 4) ∞ (fun z : O => coverPoint ν B z) ∧
          ContMDiff ((𝓘(ℝ, Model 4)).prod 𝓘(ℝ, SU2Model))
            ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
            (fun p : O × SU2Model =>
              (⟨coverPoint ν B p.1, (L.unitaryFrame p.1).symm p.2⟩ : TotalSpace SU2Model E.Fiber)) ∧
          (∀ s : OriginalSection E, SmoothOriginalSection E s →
            ContMDiff 𝓘(ℝ, Model 4) 𝓘(ℝ, SU2Model) ∞
              (fun z : O => L.unitaryFrame z (s (coverPoint ν B z)))) ∧
          (∀ f : O → SU2Model, ContMDiff 𝓘(ℝ, Model 4) 𝓘(ℝ, SU2Model) ∞ f →
            ContMDiff 𝓘(ℝ, Model 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
              (fun z : O =>
                (⟨coverPoint ν B z, (L.unitaryFrame z).symm (f z)⟩ : TotalSpace SU2Model E.Fiber)))) ∧
        ∀ (W : TopologicalSpace.Opens (Completion.Ambient d))
          (hW : Set.range (Completion.surfaceMap d) ⊆ (W : Set (Completion.Ambient d))),
          let R := trivialNormalReduction.{u} G W hW
          R.neighborhood = W ∧
          (∀ (z : OffAxisSource (G := G) ν B)
            (hq : (coverPoint ν B z).val ∈ R.neighborhood)
            (v : E.Fiber (coverPoint ν B z)),
            L.unitaryFrame z (R.projection ⟨(coverPoint ν B z).val, hq⟩ v) =
              WithLp.toLp 2 (fun i => if i = 0 then L.unitaryFrame z v 0 else 0)) ∧
          (∀ (z : OffAxisSource (G := G) ν B)
            (hq : (coverPoint ν B z).val ∈ R.neighborhood) (v : SU2Model),
            R.projection ⟨(coverPoint ν B z).val, hq⟩ ((L.unitaryFrame z).symm v) =
              (L.unitaryFrame z).symm (WithLp.toLp 2 (fun i => if i = 0 then v 0 else 0))) ∧
          (∀ (z : OffAxisSource (G := G) ν B)
            (hq : (coverPoint ν B z).val ∈ R.neighborhood)
            (v : E.Fiber (coverPoint ν B z)),
            L.unitaryFrame z (ASDReference.residueAction E R ⟨(coverPoint ν B z).val, hq⟩ v) =
              Complex.I • ((2 : ℂ) •
                (WithLp.toLp 2 (fun i => if i = 0 then L.unitaryFrame z v 0 else 0) : SU2Model) -
                  L.unitaryFrame z v))) ∧
        (∀ (s : Completion.Surface d)
          (z : OffAxisSource (G := G) ν (family s).chart)
          (hq : (coverPoint ν (family s).chart z).val ∈ red.neighborhood)
          (v : E.Fiber (coverPoint ν (family s).chart z)),
          (family s).unitaryFrame z
            (red.projection ⟨(coverPoint ν (family s).chart z).val, hq⟩ v) =
            WithLp.toLp 2 (fun i => if i = 0 then (family s).unitaryFrame z v 0 else 0)) ∧
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < min (r true) (r false) ∧
      ρ ≤ s / 2 ∧ (∀ e, ρ < r e) ∧
    ∃ (χ : ℝ → ℝ) (η : ∀ q : X, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
      ContDiff ℝ ∞ χ ∧
      (∀ x : ℝ, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x : ℝ, 0 ≤ x → x ≤ ρ / 2 → χ x = 1) ∧
      (∀ x : ℝ, x < ρ → 0 < χ x) ∧
      (∀ x : ℝ, ρ ≤ x → χ x = 0) ∧
      ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
        (fun t : TangentBundle (𝓡 4) X => η t.proj t.2) ∧
      (∀ (a : Completion.Surface d) (x : Model 4)
          (hx : x ∈ (D' a).chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)) (v : Model 4),
        η (normalChartPoint G (D' a) x hx hn)
          (normalChartVector G (D' a) x hx hn v) =
        χ (normalRadius x) *
          (ASDGeometry.angularCoefficient x v + A a (baseCoordinates x) (baseCoordinates v))) ∧
      (∀ q : X, q.val ∉ V₀ → η q = 0) ∧
      ASDReference.AngularModelCondition E ⟨g, D', b, A⟩ red χ η ∧
        ∃ (ηe bEnd : ∀ e : Bool, (p : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) e)) →
            TangentSpace I₃ p →L[ℝ] ℝ)
          (Fs : Bool → (p : UnitS3) → TangentSpace I₃ p →L[ℝ] ℝ),
          (∀ e : Bool, let k := ASDGeometry.endKnot (K := K) e
            ContMDiff (𝓡 3).tangent 𝓘(ℝ, ℝ) ∞
              (fun u : TangentBundle I₃ (KnotHolonomy.Family.KnotComplement.Complement k) => ηe e u.proj u.2) ∧
            ContMDiff (𝓡 3).tangent 𝓘(ℝ, ℝ) ∞
              (fun u : TangentBundle I₃ (KnotHolonomy.Family.KnotComplement.Complement k) => bEnd e u.proj u.2) ∧
            (∀ p, p ∉ puncturedTube k → ηe e p = 0) ∧
            (∀ p v, bEnd e p v - x.val * ηe e p v = ((bd e).val p v 0 0).im) ∧
            (∀ (p : nativeTubeSourceOpen k) (v : TangentSpace sourceModel p),
              let w := nativeTubeSourceDerivativeEquiv k p v
              nativeTubeOneFormPullback k (ηe e) p v = χ ‖p.1.2‖ * sourceAngularForm (p : Source) w ∧
              (‖p.1.2‖ ≤ ρ / 2 → nativeTubeOneFormPullback k (bEnd e) p v = β e p.1.1 w.1)) ∧
            ContMDiff (𝓡 3).tangent 𝓘(ℝ, ℝ) ∞
              (fun u : TangentBundle I₃ UnitS3 => Fs e u.proj u.2) ∧
            (∀ (p : KnotHolonomy.Family.KnotComplement.Complement k) (v : TangentSpace I₃ p),
              Fs e p.val (mfderiv I₃ I₃ (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement k → UnitS3) p v) = bEnd e p v) ∧
            ∀ (p : Source), ‖p.2‖ < ρ / 2 → ∀ v : TangentSpace sourceModel p,
              Fs e (tubeMap k p) (mfderiv sourceModel I₃ (tubeMap k) p v) = β e p.1 v.1) ∧
          (∀ e : Bool, let k := ASDGeometry.endKnot (K := K) e
            (∀ p ∈ puncturedTube k, ρ ≤ ‖(tubeInverse k p).2‖ →
              ηe e p = 0 ∧ ∀ v : TangentSpace I₃ p,
                bEnd e p v = ((bd e).val p v 0 0).im) ∧
            (∀ p : KnotHolonomy.Family.KnotComplement.Complement k, (p ∈ puncturedTube k → ρ ≤ ‖(tubeInverse k p).2‖) →
              ηe e p = 0 ∧
              ∀ v : TangentSpace I₃ p,
                bEnd e p v = ((bd e).val p v 0 0).im ∧
                Fs e p.val (mfderiv I₃ I₃ (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement k → UnitS3) p v) =
                  ((bd e).val p v 0 0).im) ∧
            (∀ p : KnotHolonomy.Family.KnotComplement.Complement k, ηe e p ≠ 0 →
              p ∈ puncturedTube k ∧ ‖(tubeInverse k p).2‖ < ρ) ∧
            ∀ (p : nativeTubeSourceOpen k) (v : TangentSpace sourceModel p),
              let w := nativeTubeSourceDerivativeEquiv k p v
              (ρ ≤ ‖p.1.2‖ →
                nativeTubeOneFormPullback k (ηe e) p v = 0 ∧
                nativeTubeOneFormPullback k (bEnd e) p v =
                  (nativeTubeMatrixPullback k (bd e).val p v 0 0).im) ∧
              (‖p.1.2‖ < r e →
                nativeTubeOneFormPullback k (bEnd e) p v =
                  β e p.1.1 w.1 + x.val * (χ ‖p.1.2‖ - 1) * sourceAngularForm (p : Source) w)) ∧
          (∀ e (q : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) e)) (w : TangentSpace I₃ q),
            (bd e).val q w = (bEnd e q w - x.val * ηe e q w) • BoundaryModel.generator) ∧
          ∃ b₀ : (p : Completion.Ambient d) → TangentSpace IA p →L[ℝ] ℝ,
            ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
              (fun z : TangentBundle IA (Completion.Ambient d) => b₀ z.proj z.2) ∧
            (∀ e (p : UnitS3 × Completion.PositiveTime)
                (v : TangentSpace Completion.ambientEndModel p),
              b₀ (ASDGeometry.openEndMap (d := d) e p)
                (mfderiv Completion.ambientEndModel IA (ASDGeometry.openEndMap (d := d) e) p v) =
                  Fs e p.1 v.1) ∧
            (∀ e (p : UnitS3 × Completion.PositiveTime)
                (hp : ASDGeometry.openEndMap (d := d) e p ∉ range (Completion.surfaceMap d))
                (v : TangentSpace Completion.ambientEndModel p),
              let q := ASDGeometry.endBoundaryPoint (G₀ d) e p hp
              let w := ASDGeometry.endSpatialVector (G₀ d) e p hp v
              let a := b₀ (ASDGeometry.openEndMap (d := d) e p)
                (mfderiv Completion.ambientEndModel IA (ASDGeometry.openEndMap (d := d) e) p v)
              a = bEnd e q w ∧
              a - x.val * ηe e q w = ((bd e).val q w 0 0).im ∧
              (bd e).val q w = (a - x.val * ηe e q w) • BoundaryModel.generator ∧
              ((q ∈ puncturedTube (ASDGeometry.endKnot (K := K) e) →
                  ρ ≤ ‖(tubeInverse (ASDGeometry.endKnot (K := K) e) q).2‖) →
                ηe e q = 0 ∧ a = ((bd e).val q w 0 0).im ∧
                (bd e).val q w = a • BoundaryModel.generator)) ∧
    let R := fun y => (b₀ (P y)).comp (mfderiv (𝓡 4) (𝓡 4) P y)
    ∃ a : ℝ, 0 < a ∧ a < s / 2 ∧ a < ρ / 2 ∧
      (∀ e, a < min (innerRadius (ASDGeometry.endKnot (K := K) e)) (ρ / 2)) ∧
      (∀ e (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
        openEndMap (d := d) e p ∈ O a →
        b₀ (openEndMap (d := d) e p) = R (openEndMap (d := d) e p)) ∧
    ∃ (ψ : Completion.Ambient d → ℝ)
      (α : ∀ y : Completion.Ambient d, TangentSpace (𝓡 4) y →L[ℝ] ℝ)
      (V : Set (Completion.Ambient d)),
      ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ψ ∧
      (∀ y, 0 ≤ ψ y ∧ ψ y ≤ 1) ∧ tsupport ψ ⊆ O a ∧
      IsOpen V ∧ range (Completion.surfaceMap d) ⊆ V ∧ closure V ⊆ O a ∧
      (∀ y, α y = (1 - ψ y) • b₀ y + ψ y • R y) ∧
      ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
        (fun t : TangentBundle (𝓡 4) (Completion.Ambient d) => α t.proj t.2) ∧
      (∀ᶠ y in 𝓝ˢ (O a)ᶜ, ψ y = 0 ∧ α y = b₀ y) ∧
      (∀ y ∈ closure V, ψ y = 1 ∧ α y = R y) ∧
      (∀ᶠ y in 𝓝ˢ (range (Completion.surfaceMap d)), y ∈ V ∧ ψ y = 1 ∧ α y = R y) ∧
      (∀ e (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
        α (openEndMap (d := d) e p) = b₀ (openEndMap (d := d) e p) ∧
        ∀ v : TangentSpace Completion.ambientEndModel p,
          α (openEndMap (d := d) e p)
            (mfderiv Completion.ambientEndModel (𝓡 4) (openEndMap (d := d) e) p v) =
              Fs e p.1 v.1) ∧
    (∀ e (p : UnitS3 × Completion.PositiveTime)
        (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d)),
      1 < p.2.val → ∀ v : TangentSpace Completion.ambientEndModel p,
      let q := endBoundaryPoint G e p hp
      let w := endSpatialVector G e p hp v
      let z := openEndMap (d := d) e p
      let u := mfderiv Completion.ambientEndModel (𝓡 4) (openEndMap (d := d) e) p v
      let y := η (endPoint G e p hp) (endVector G e p hp v)
      y = ηe e q w ∧ α z u = bEnd e q w ∧
      α z u - x.val * y = ((bd e).val q w 0 0).im ∧
      (bd e).val q w = (α z u - x.val * y) • BoundaryModel.generator) ∧
    (∀ (t : Completion.Surface d),
      let U := W t
      let L := L₀ t
      let C := (family t).chart
      let a := fun y : Model 2 => (b₀ (L y)).comp
        ((mfderiv 𝓘(ℝ, Model 2) (𝓡 4) L y).comp
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap))
      ContDiffOn ℝ ∞ a U ∧
      ∃ B : Model 4 → Model 4 →L[ℝ] ℝ,
        ContDiffOn ℝ ∞ B (baseCoordinates ⁻¹' U) ∧
        (∀ w u, B w u = a (baseCoordinates w) (baseCoordinates u)) ∧
        (∀ w v, B w (ASDGeometry.normalInclusion v) = 0) ∧
        (∀ ν w, B (normalUniformizingCoordinates ν w) = B w) ∧
        ∀ (ν : ℕ) (z : Model 4),
          z ∈ uniformizingSource G ν C → ASDGeometry.normalProjection z = 0 →
          let D := uniformizingMap G ν C
          ∃ r : ℝ, 0 < r ∧ ∀ w ∈ Metric.closedBall z r,
            w ∈ uniformizingSource G ν C ∧ D w ∈ V ∧ baseCoordinates w ∈ U ∧
            ψ (D w) = 1 ∧ α (D w) = R (D w) ∧
            P (D w) = L (baseCoordinates w) ∧
            ContMDiffAt 𝓘(ℝ, Model 4) (𝓡 4) ∞ (P ∘ D) w ∧
            ContDiffAt ℝ ∞ B w ∧
            (ASDGeometry.normalProjection w ≠ 0 → ∀ u : Model 4,
              α (D w) (uniformizingDerivative G ν C w
                ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm u)) = B w u)) ∧
    ∃ Abar : ASDReference.AmbientConnection E,
    ∃ Aref : ASDConfiguration.SmoothSU2Connection E,
      DiagonalReferenceWithIntegral.{u} d V₀ hT hsurf η α x.val bd ηe bEnd Abar Aref ∧
    let D : ASDGeometry.MetricData G := ⟨g, D', b, A⟩
    (∀ (J : ASDAdjoint.Geometry E) (Dref : NativeAdjointConnection E J Aref.val.val)
      (t : Completion.Surface d),
      ∃ B : Model 4 → Model 4 →L[ℝ] AdjointModel →L[ℝ] AdjointModel,
        CoverConnectionCondition E (atlas.charts t) J Aref.val.val Dref B) ∧
    ASDReference.ReferenceExistenceGoal E D x.val bd ∧
    ASDReference.JointReferenceExistenceGoal E ν x.val bd ∧
    CovariantDerivative.ContMDiffCovariantDerivative Abar ∞ ∧
    ASDReference.AmbientSU2Condition E Abar ∧
    ASDReference.ParallelReduction E red Abar ∧
    ASDReference.NormalReferenceEquation E red x.val η Abar Aref ∧
    ASDReference.EndReferenceCondition E bd Aref ∧
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
    let μ := ASDMetricVolumeConstruction.metricVolume G D.metric
    let J := AdjointGeometryConstruction.geometry E
    let Dref := NativeAdjointConnectionConstruction.nativeAdjointConnection E J Aref
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    μ = Classical.choose (ASDMetricVolumeConstruction.volumeGoal (G := G) D.metric) ∧
    ASDGeometry.MetricVolumeCondition G D.metric μ ∧
    (∀ a : ASDGeometry.Complement G,
      MeasureTheory.Measure.map (extChartAt (𝓡 4) a)
        (μ.restrict (extChartAt (𝓡 4) a).source) =
      ((MeasureTheory.volume : MeasureTheory.Measure (Model 4)).withDensity
        (fun z => ENNReal.ofReal (Real.sqrt (ASDGeometry.chartMetricGram G D.metric a z).det))).restrict
          (extChartAt (𝓡 4) a).target) ∧
    (∀ μ' : ASDGeometry.VolumeMeasure G,
      ASDGeometry.MetricVolumeCondition G D.metric μ' ↔ μ' = μ) ∧
    (∀ μ' : ASDGeometry.VolumeMeasure G,
      ASDGeometry.MetricVolumeCondition G D.metric μ' →
      (ASDConfiguration.KappaIntegrable E D.metric μ' Aref ↔
        ASDConfiguration.KappaIntegrable E D.metric μ Aref) ∧
      ASDConfiguration.kappa E D.metric μ' Aref = ASDConfiguration.kappa E D.metric μ Aref) ∧
    J = Classical.choice (AdjointGeometryConstruction.geometryGoal E) ∧
    Dref = Classical.choice (NativeAdjointConnectionConstruction.inducedConnectionGoal E J Aref) ∧
    CovariantDerivative.ContMDiffCovariantDerivative Dref.val ∞ ∧
    (∀ (T : ASDAdjoint.Section E) (σ : ASDAdjoint.OriginalSection E),
      ASDAdjoint.SmoothSection E J T → ASDAdjoint.SmoothOriginalSection E σ →
      ∀ (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q),
        ASDAdjoint.AdjointFiber.toEnd _ (Dref.val T q v) (σ q) =
          ASDAdjoint.derivativeAction E Aref.val.val T σ q v ∧
        ASDAdjoint.AdjointFiber.toEnd _ (Dref.val T q v) (σ q) =
          Aref.val.val (fun p => ASDAdjoint.AdjointFiber.toEnd _ (T p) (σ p)) q v -
            ASDAdjoint.AdjointFiber.toEnd _ (T q) (Aref.val.val σ q v) ∧
        Aref.val.val (fun p => ASDAdjoint.AdjointFiber.toEnd _ (T p) (σ p)) q v =
          ASDAdjoint.AdjointFiber.toEnd _ (Dref.val T q v) (σ q) +
            ASDAdjoint.AdjointFiber.toEnd _ (T q) (Aref.val.val σ q v)) ∧
    (∀ t : Completion.Surface d,
      let L := atlas.charts t
      ∃ C : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel,
        ASDAdjoint.CoverConnectionCondition E L J Aref.val.val Dref C ∧
        ∀ (T : ASDAdjoint.Section E) (σ : ASDAdjoint.OriginalSection E),
        ASDAdjoint.SmoothSection E J T → ASDAdjoint.SmoothOriginalSection E σ →
        ∀ (z : ASDAdjoint.OffAxisSource (G := G) ν L.chart) (w : Model 4),
          let q := ASDAdjoint.coverPoint ν L.chart z
          let v := ASDAdjoint.coverTangent ν L.chart z w
          let Y := fderivWithin ℝ (ASDAdjoint.localLift E L T)
            (ASDAdjoint.OffAxisSource (G := G) ν L.chart) z.val w +
            C z.val w (ASDAdjoint.localLift E L T z.val)
          (L.fiberIsometry z).symm Y = Dref.val T q v ∧
          ASDAdjoint.AdjointFiber.toEnd _ ((L.fiberIsometry z).symm Y) (σ q) =
            ASDAdjoint.derivativeAction E Aref.val.val T σ q v ∧
          ASDAdjoint.AdjointFiber.toEnd _ Y (L.unitaryFrame z (σ q)) =
            L.unitaryFrame z (ASDAdjoint.derivativeAction E Aref.val.val T σ q v)) ∧
    let H := EndGeometryConstruction.endGeometry E
    let DE := NativeEndConnectionConstruction.nativeEndConnection E H Aref
    ∀ (order : ℕ), 4 ≤ order →
    ∀ (weight : ASDGeometry.Complement G → ℝ) (delta : Bool → ℝ),
    let S : ASDSetup.Raw.{u} d ν x.val :=
      ⟨G, E, J, H, atlas, D, μ, Aref, Dref, DE, order, weight, delta, red, χ, η, Abar, bd⟩
    S.GeometryConditions ∧
    ASDNormalConventions.PositiveNormalConvention S ∧
    ASDCharacteristicNumbers.ReductionEndCondition S.bundle S.normalReduction ∧
    S.BoundaryIsFlat ∧
    S.completion = G ∧
    S.bundle = E ∧
    S.adjoint = J ∧
    S.endGeometry = H ∧
    S.atlas = atlas ∧
    S.metricData = D ∧
    S.measure = μ ∧
    S.reference = Aref ∧
    S.nativeAdjoint = Dref ∧
    S.nativeEnd = DE ∧
    S.order = order ∧
    S.weight = weight ∧
    S.delta = delta ∧
    S.normalReduction = red ∧
    S.cutoff = χ ∧
    S.angularForm = η ∧
    S.ambientReference = Abar ∧
    S.boundary = bd ∧
    (∀ μ' : ASDGeometry.VolumeMeasure S.completion,
      ASDGeometry.MetricVolumeCondition S.completion S.metricData.metric μ' →
      μ' = S.measure ∧
      ∀ A : ASDConfiguration.SmoothSU2Connection S.bundle,
        (ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric μ' A ↔
          ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric S.measure A) ∧
        ASDConfiguration.kappa S.bundle S.metricData.metric μ' A =
          ASDConfiguration.kappa S.bundle S.metricData.metric S.measure A) ∧
    ASDReference.ReferenceExistenceGoal S.bundle S.metricData x.val S.boundary ∧
    ASDReference.JointReferenceExistenceGoal S.bundle ν x.val S.boundary ∧
    (∀ (σ : ∀ y : Completion.Ambient d, E.AmbientFiber y),
      ASDReference.SmoothAmbientSection E σ →
      ∀ (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q),
      let a := (show E.AmbientFiber q.val from Aref.val.val (fun p => σ p.val) q v)
      let b := Abar σ q.val (mfderiv (𝓡 4) (𝓡 4)
        (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q v)
      (∀ hq : q.val ∈ red.neighborhood,
        a + (x.val * η q v) • ASDReference.residueAction E red ⟨q.val, hq⟩ (σ q.val) = b) ∧
      (q.val ∉ red.neighborhood → η q = 0 ∧ a = b) ∧
      (η q v = 0 → a = b)) ∧
    H = Classical.choice (EndGeometryConstruction.endGeometryGoal E) ∧
    DE = Classical.choice (NativeEndConnectionConstruction.nativeEndConnectionGoal E H Aref) ∧
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI := H.fiberBundle
    letI := H.vectorBundle
    letI := H.smoothBundle
    CovariantDerivative.ContMDiffCovariantDerivative Dref.val ∞ ∧
    CovariantDerivative.ContMDiffCovariantDerivative DE.val ∞ ∧
    (∀ (T : ASDAdjoint.Section E) (σ : ASDAdjoint.OriginalSection E),
      ASDAdjoint.SmoothSection E J T → ASDAdjoint.SmoothOriginalSection E σ →
      ∀ (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q),
        ASDAdjoint.AdjointFiber.toEnd _ (Dref.val T q v) (σ q) =
          ASDAdjoint.derivativeAction E Aref.val.val T σ q v ∧
        Aref.val.val (fun p => ASDAdjoint.AdjointFiber.toEnd _ (T p) (σ p)) q v =
          ASDAdjoint.AdjointFiber.toEnd _ (Dref.val T q v) (σ q) +
            ASDAdjoint.AdjointFiber.toEnd _ (T q) (Aref.val.val σ q v)) ∧
    ∀ (T : ASDWeightedGauge.EndSection E) (σ : ASDAdjoint.OriginalSection E),
      ASDWeightedGauge.SmoothEndSection E H T → ASDAdjoint.SmoothOriginalSection E σ →
      ∀ (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q),
        ASDAdjoint.FrobeniusEnd.toEnd _ (DE.val T q v) (σ q) =
          Aref.val.val (fun p => ASDAdjoint.FrobeniusEnd.toEnd _ (T p) (σ p)) q v -
            ASDAdjoint.FrobeniusEnd.toEnd _ (T q) (Aref.val.val σ q v) ∧
        Aref.val.val (fun p => ASDAdjoint.FrobeniusEnd.toEnd _ (T p) (σ p)) q v =
          ASDAdjoint.FrobeniusEnd.toEnd _ (DE.val T q v) (σ q) +
            ASDAdjoint.FrobeniusEnd.toEnd _ (T q) (Aref.val.val σ q v) := by
  intro m hm x hx ν ell hν hc K
  have boundary :=
    bothPrescribedEndsShareOneJointReferenceAndItsActualCurvatureIntegral.{u}
      m hm x hx ν ell hν hc
  refine Exists.elim boundary (fun B hB => Exists.intro B ?_)
  refine ⟨hB.1, hB.2.1, hB.2.2.1, hB.2.2.2.1, hB.2.2.2.2.1, ?_⟩
  refine Exists.elim hB.2.2.2.2.2 (fun β hβ => Exists.intro β ?_)
  refine Exists.elim hβ (fun r hr => Exists.intro r ?_)
  refine ⟨hr.1, hr.2.1, hr.2.2.1, ?_⟩
  intro d G _X
  let _ := G.ambientCharts; let _ := G.ambientManifold
  let _ := G.surfaceCharts; let _ := G.surfaceManifold
  let _ := G.surfaceT2; let _ := G.surfaceSecondCountable
  have hd := hr.2.2.2 d
  -- Reuse each witness immediately, keeping the remaining assertions together.
  refine ⟨hd.1, ?_⟩
  refine Exists.elim hd.2 (fun W hWRest => Exists.intro W ?_)
  refine Exists.elim hWRest (fun b hbRest => Exists.intro b ?_)
  refine Exists.elim hbRest (fun A hARest => Exists.intro A ?_)
  refine ⟨hARest.1, hARest.2.1, ?_⟩
  refine Exists.elim hARest.2.2 (fun s hsRest => Exists.intro s ?_)
  refine ⟨hsRest.1, hsRest.2.1, ?_⟩
  refine Exists.elim hsRest.2.2 (fun g hgRest => Exists.intro g ?_)
  refine Exists.elim hgRest (fun D' hD'Rest => Exists.intro D' ?_)
  refine ⟨hD'Rest.1, hD'Rest.2.1, hD'Rest.2.2.1, ?_⟩
  refine Exists.elim hD'Rest.2.2.2 (fun P hPRest => Exists.intro P ?_)
  refine Exists.elim hPRest (fun O hORest => Exists.intro O ?_)
  refine Exists.elim hORest (fun L₀ hL₀Rest => Exists.intro L₀ ?_)
  refine ⟨hL₀Rest.1, hL₀Rest.2.1, hL₀Rest.2.2.1, hL₀Rest.2.2.2.1, ?_⟩
  have afterhproj := hL₀Rest.2.2.2.2
  refine ⟨afterhproj.1, afterhproj.2.1, afterhproj.2.2.1, ?_⟩
  refine Exists.elim afterhproj.2.2.2 (fun hT hhTRest => Exists.intro hT ?_)
  refine Exists.elim hhTRest (fun hsurf hhsurfRest => Exists.intro hsurf ?_)
  refine ⟨hhsurfRest.1, hhsurfRest.2.1, ?_⟩
  refine Exists.elim hhsurfRest.2.2 (fun U hURest => Exists.intro U ?_)
  refine Exists.elim hURest (fun F hFRest => Exists.intro F ?_)
  refine Exists.elim hFRest (fun I hIRest => Exists.intro I ?_)
  refine ⟨hIRest.1, hIRest.2.1, hIRest.2.2.1, hIRest.2.2.2.1, ?_⟩
  have afterhDeck := hIRest.2.2.2.2
  refine ⟨afterhDeck.1, afterhDeck.2.1, afterhDeck.2.2.1, afterhDeck.2.2.2.1, ?_⟩
  have afterhSmooth := afterhDeck.2.2.2.2
  refine ⟨afterhSmooth.1, afterhSmooth.2.1, afterhSmooth.2.2.1, ?_⟩
  refine Exists.elim afterhSmooth.2.2.2 (fun atlas hatlasRest => Exists.intro atlas ?_)
  refine ⟨hatlasRest.1, hatlasRest.2.1, hatlasRest.2.2.1, hatlasRest.2.2.2.1, ?_⟩
  have afterhData := hatlasRest.2.2.2.2
  refine ⟨afterhData.1, ?_⟩
  refine Exists.elim afterhData.2 (fun ρ hρRest => Exists.intro ρ ?_)
  refine ⟨hρRest.1, hρRest.2.1, hρRest.2.2.1, hρRest.2.2.2.1, ?_⟩
  refine Exists.elim hρRest.2.2.2.2 (fun χ hχRest => Exists.intro χ ?_)
  refine Exists.elim hχRest (fun η hηRest => Exists.intro η ?_)
  refine ⟨hηRest.1, hηRest.2.1, hηRest.2.2.1, hηRest.2.2.2.1, ?_⟩
  have afterhpositive := hηRest.2.2.2.2
  refine ⟨afterhpositive.1, afterhpositive.2.1, afterhpositive.2.2.1, afterhpositive.2.2.2.1, ?_⟩
  have afterhoff := afterhpositive.2.2.2.2
  refine ⟨afterhoff.1, ?_⟩
  refine Exists.elim afterhoff.2 (fun ηe hηeRest => Exists.intro ηe ?_)
  refine Exists.elim hηeRest (fun bEnd hbEndRest => Exists.intro bEnd ?_)
  refine Exists.elim hbEndRest (fun Fs hFsRest => Exists.intro Fs ?_)
  refine ⟨hFsRest.1, hFsRest.2.1, hFsRest.2.2.1, ?_⟩
  refine Exists.elim hFsRest.2.2.2 (fun b₀ hb₀Rest => Exists.intro b₀ ?_)
  refine ⟨hb₀Rest.1, hb₀Rest.2.1, hb₀Rest.2.2.1, ?_⟩
  refine Exists.elim hb₀Rest.2.2.2 (fun a haRest => Exists.intro a ?_)
  refine ⟨haRest.1, haRest.2.1, haRest.2.2.1, haRest.2.2.2.1, ?_⟩
  have afterhbound := haRest.2.2.2.2
  refine ⟨afterhbound.1, ?_⟩
  refine Exists.elim afterhbound.2 (fun ψ hψRest => Exists.intro ψ ?_)
  refine Exists.elim hψRest (fun α hαRest => Exists.intro α ?_)
  refine Exists.elim hαRest (fun V hVRest => Exists.intro V ?_)
  refine ⟨hVRest.1, hVRest.2.1, hVRest.2.2.1, hVRest.2.2.2.1, ?_⟩
  have afterhop := hVRest.2.2.2.2
  refine ⟨afterhop.1, afterhop.2.1, afterhop.2.2.1, afterhop.2.2.2.1, ?_⟩
  have afterhα := afterhop.2.2.2.2
  refine ⟨afterhα.1, afterhα.2.1, afterhα.2.2.1, afterhα.2.2.2.1, ?_⟩
  have afterhalphaEnd := afterhα.2.2.2.2
  refine ⟨afterhalphaEnd.1, afterhalphaEnd.2.1, ?_⟩
  refine Exists.elim afterhalphaEnd.2.2 (fun Abar hAbar => Exists.intro Abar ?_)
  refine Exists.elim hAbar (fun Aref hAref => Exists.intro Aref ?_)
  refine ⟨hAref.1, ?_⟩
  have fields := hAref.2
  refine ⟨fields.1, fields.2.1, fields.2.2.1, fields.2.2.2.1, ?_⟩
  have equations := fields.2.2.2.2
  refine ⟨equations.1, equations.2.1, equations.2.2.1, equations.2.2.2.1, ?_⟩
  have volumeData := equations.2.2.2.2
  refine ⟨volumeData.1, volumeData.2.1, volumeData.2.2.1, volumeData.2.2.2.1, ?_⟩
  have nativeData := volumeData.2.2.2.2
  refine ⟨nativeData.1, nativeData.2.1, nativeData.2.2.1, nativeData.2.2.2.1, ?_⟩
  refine ⟨nativeData.2.2.2.2.1, nativeData.2.2.2.2.2, ?_⟩
  let V₀ := ⋃ t, (D' t).chart.target
  let bd : ASDReference.BoundaryConnections (K := K) := fun e => (B e).val
  let D : ASDGeometry.MetricData G := ⟨g, D', b, A⟩
  let E := TrivialFramedSU2Bundle.trivialFramedBundle.{u} G
  let U₀ : TopologicalSpace.Opens (Completion.Ambient d) := ⟨V₀, hT⟩
  let red := TrivialNormalReduction.trivialNormalReduction.{u} G U₀ hsurf
  let J := AdjointGeometryConstruction.geometry E
  let Dref := NativeAdjointConnectionConstruction.nativeAdjointConnection E J Aref
  exact theCanonicalNativeConnectionsGiveOnePositiveNormalRawSetup.{u}
    (d := d) (G := G) E ν x.val D red atlas Abar Aref bd χ η
    hD'Rest.2.2.1 volumeData.2.1 fields.2.2.2.1 equations.1 equations.2.1
    afterhoff.1 equations.2.2.1 equations.2.2.2.1 hatlasRest.1 (fields.1 J Dref)
    hD'Rest.1 hD'Rest.2.1 hhsurfRest.2.1 (hB.2.2.2.2.1 d)

private theorem checkedExpected :
  ∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m), x ∈ spectralParameters m →
    ∀ (ν ell : ℕ), 0 < (ν : ℝ) → (ν : ℝ) * x.val = (ell : ℝ) →
    let K := OrientedDoubleTwistEmbedding.actualRepresentative m
    ∃ B : ∀ e : Bool, FlatConnection (ASDGeometry.endKnot (K := K) e),
      let bd : ASDReference.BoundaryConnections (K := K) := fun e => (B e).val
      (B true).val.val = (referenceB m hm x.val).form ∧
      ASDReference.BoundaryNormalForm ν ell bd ∧
      (∀ (e : Bool) (y : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) e))
          (v : TangentSpace (𝓡 3) y), ∃ c : ℝ, (bd e).val y v = c • BoundaryModel.generator) ∧
      (∀ a : ℝ, incomingPreferredRadius a < collarExtensionInnerRadius unknotRepresentative →
        incomingPreferredRealPeriod (bd false).val a = 0) ∧
      (∀ (disk : ImmersedDisk K) (S : ASDSetup.Raw.{u} disk ν x.val),
        S.boundary = bd → S.BoundaryIsFlat) ∧
      ∃ (β : Bool → ((s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)) (r : Bool → ℝ),
        (∀ e, ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
          (fun z : TangentBundle (𝓡 1) Circle => β e z.proj z.2) ∧
          0 < r e ∧ r e ≤ innerRadius (ASDGeometry.endKnot (K := K) e) ∧
          NativeCollarNormalForm (ASDGeometry.endKnot (K := K) e) (bd e).val x.val (β e) (r e)) ∧
        (∫ θ in Icc (-Real.pi) Real.pi, β true (Circle.exp θ)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp θ ((NormedSpace.fromTangentSpace (𝕜 := ℝ) θ).symm 1))) =
          -(x.val * (2 * Real.pi)) * (correctionInteger m : ℝ) ∧
        (∫ θ in Icc (-Real.pi) Real.pi, β false (Circle.exp θ)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp θ ((NormedSpace.fromTangentSpace (𝕜 := ℝ) θ).symm 1))) = 0 ∧
  ∀ d : ImmersedDisk K,
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  let X := ASDGeometry.Complement G
  MetricGoal G ν ∧
  ∃ (W : Completion.Surface d → Set (Model 2))
    (b : Completion.Surface d → SmoothMetric (n := 2) (Model 2))
    (A : Completion.Surface d → Model 2 → Model 2 →L[ℝ] ℝ),
    (∀ a, ∀ y ∈ W a, A a y = CompletionScalarNormalReadout.chartConnection d a y) ∧
    (∀ a : Completion.Surface d,
      let χ := surfaceChart d a
      IsOpen (W a) ∧ χ.symm a ∈ W a ∧ W a ⊆ χ.source ∧ ContDiff ℝ ∞ (A a)) ∧
  ∃ s : ℝ, 0 < s ∧
      (∀ e : Bool, s ≤ innerRadius (endKnot (K := K) e)) ∧
    ∃ (g : SmoothMetric (n := 4) X) (D' : Completion.Surface d → AdaptedNormalChart G),
      (∀ a, ASDNormalConventions.PositiveNormalChartCondition G (D' a)) ∧
      ASDNormalConventions.NormalConnectionCompatibility G ⟨g, D', b, A⟩ ∧
      MetricConditions G ν ⟨g, D', b, A⟩ ∧
    ∃ (P : Completion.Ambient d → Completion.Ambient d)
      (O : ℝ → Set (Completion.Ambient d))
      (L₀ : Completion.Surface d → Model 2 → Completion.Ambient d),
    (∀ a : ℝ, 0 < a → a < s / 2 →
      IsOpen (O a) ∧ range (Completion.surfaceMap d) ⊆ O a ∧
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ P (O a)) ∧
    (∀ a : ℝ, 0 < a → a < s / 2 →
      ∀ (e : Bool) (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
      let k := ASDGeometry.endKnot (K := K) e
      let y := openEndMap (d := d) e p
      (y ∈ O a ↔ ∃ w : Source, ‖w.2‖ < a ∧ tubeMap k w = p.1) ∧
      (y ∈ O a → ∃ w : Source, w ∈ (tubeDomainOpen k : Set Source) ∧
        tubeMap k w = p.1 ∧ P y = openEndMap (d := d) e (k w.1, p.2))) ∧
    (∀ t, IsOpen (W t) ∧ ContMDiffOn 𝓘(ℝ, Model 2) (𝓡 4) ∞ (L₀ t) (W t) ∧
      ∀ (ν : ℕ) (z : Model 4), z ∈ uniformizingSource G ν (D' t) →
        ASDGeometry.normalProjection z = 0 → baseCoordinates z ∈ W t ∧
        (∀ᶠ w in 𝓝 z, P ((D' t).chart w) = L₀ t (baseCoordinates w))) ∧
    (∀ a : ℝ, 0 < a → a < s / 2 →
      MapsTo P (O a) (O a) ∧ EqOn (P ∘ P) P (O a) ∧
      O a ⊆ ⋃ t, (D' t).chart.target) ∧
    (∀ t, L₀ t = Completion.surfaceMap d ∘ surfaceChart d t) ∧
    (∀ t, (D' t).chart.source =
      {w | baseCoordinates w ∈ W t ∧ normalRadius w < s / 2}) ∧
    (∀ t, ∀ w ∈ (D' t).chart.source,
      P ((D' t).chart w) = L₀ t (baseCoordinates w) ∧
      (∀ a : ℝ, 0 < a → ((D' t).chart w ∈ O a ↔ normalRadius w < a))) ∧
    let V₀ := ⋃ a, (D' a).chart.target
    ∃ (hT : IsOpen V₀) (hsurf : range (Completion.surfaceMap d) ⊆ V₀),
    let E := TrivialFramedSU2Bundle.trivialFramedBundle.{u} G
    let U₀ : TopologicalSpace.Opens (Completion.Ambient d) := ⟨V₀, hT⟩
    let red := TrivialNormalReduction.trivialNormalReduction.{u} G U₀ hsurf
    red.neighborhood = U₀ ∧
    ASDCharacteristicNumbers.ReductionEndCondition E red ∧
    ∃ (U : Circle → SU2Model ≃ₗᵢ[ℂ] SU2Model)
      (F : ∀ q : ASDGeometry.Complement G, E.Fiber q ≃ₗᵢ[ℂ] SU2Model)
      (I : ℤ → AdjointModel ≃ₗᵢ[ℝ] AdjointModel),
      (∀ (c : Circle) (v : SU2Model),
        U c v = WithLp.toLp 2 (fun i => ∑ j : Fin 2,
          ((CompatibleCover.deckGauge ell c :
            KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) i j) * v j)) ∧
      (∀ (c : Circle) (v : SU2Model),
        U c v 0 = (((c ^ ell)⁻¹ : Circle) : ℂ) * v 0 ∧
        U c v 1 = ((c ^ ell : Circle) : ℂ) * v 1) ∧
      (∀ (c : Circle) (v : SU2Model),
        (U c).symm v 0 = ((c ^ ell : Circle) : ℂ) * v 0 ∧
        (U c).symm v 1 = (((c ^ ell)⁻¹ : Circle) : ℂ) * v 1) ∧
      (∀ (k : ℤ) (v : SU2Model),
        U (deckCircle ν k) v = deckUnitaryAction ν ell k v) ∧
      (∀ (q : ASDGeometry.Complement G) (v : E.Fiber q),
        F q v = (E.outer (⟨q.val, v⟩ : TotalSpace SU2Model E.AmbientFiber)).2) ∧
      (∀ (q : ASDGeometry.Complement G) (v : SU2Model),
        (F q).symm v = E.outer.symmL ℂ q.val v) ∧
      (∀ (side : Bool) (q : ASDGeometry.Complement G) (v : E.Fiber q),
        ASDReference.endCoefficient E side q v = F q v) ∧
      ContMDiff ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun p : ASDGeometry.Complement G × SU2Model =>
          (⟨p.1, (F p.1).symm p.2⟩ : TotalSpace SU2Model E.Fiber)) ∧
      (∀ s : OriginalSection E, SmoothOriginalSection E s ↔
        ContMDiff (𝓡 4) 𝓘(ℝ, SU2Model) ∞ (fun q => F q (s q))) ∧
      (∀ (k : ℤ) (v : SU2Model),
        (U (deckCircle ν k)).symm v = deckUnitaryAction ν ell (-k) v) ∧
      (∀ a b : Circle, (U a).symm.trans (U b) = U (b / a)) ∧
      ∃ atlas : OrbifoldAtlas E ν x.val,
        ASDReference.AtlasReductionCondition E ⟨g, D', b, A⟩ red atlas ∧
        let family := atlas.charts
        (∀ s, (family s).chart = D' s) ∧
        (∀ s, Completion.surfaceMap d s ∈ (family s).chart.chart.target) ∧
        (∀ s : Completion.Surface d,
        let L := family s
        L.ell = ell ∧
        L.isotropy = I ∧
        let B := L.chart
        let θ := fun z : OffAxisSource (G := G) ν B =>
          CompatibleCover.normalPhase (ASDGeometry.normalProjection z.val)
        (∀ z : OffAxisSource (G := G) ν B,
          L.unitaryFrame z = (F (coverPoint ν B z)).trans (U (θ z))) ∧
        (∀ z : OffAxisSource (G := G) ν B,
          L.fiberIsometry z = adjointConjugation E (coverPoint ν B z)
            ((F (coverPoint ν B z)).trans (U (θ z)))) ∧
        (∀ (z : OffAxisSource (G := G) ν B) (T : AdjointModel),
          AdjointFiber.toEnd _ ((L.fiberIsometry z).symm T) =
            (L.unitaryFrame z).symm.conjStarAlgEquiv (AdjointFiber.toEnd _ T)) ∧
        (∀ (k : ℤ) (z : Model 4), z ∈ OffAxisSource (G := G) ν B →
          deckCoordinates ν k z ∈ OffAxisSource (G := G) ν B) ∧
        (∀ (k : ℤ) (z w : OffAxisSource (G := G) ν B),
          w.val = deckCoordinates ν k z.val →
          coverPoint ν B w = coverPoint ν B z ∧
          θ w = deckCircle ν k * θ z ∧
          (∀ v : SU2Model, U (θ w) v = deckUnitaryAction ν ell k (U (θ z) v)) ∧
          (∀ v : SU2Model,
            (U (θ w)).symm v = (U (θ z)).symm (deckUnitaryAction ν ell (-k) v))) ∧
        (∀ (k : ℤ) (z w : OffAxisSource (G := G) ν B),
          w.val = deckCoordinates ν k z.val →
          ∀ (hbase : coverPoint ν B w = coverPoint ν B z)
            (v : E.Fiber (coverPoint ν B z)),
            L.unitaryFrame w (hbase.symm ▸ v) = deckUnitaryAction ν ell k (L.unitaryFrame z v)) ∧
        (∀ (k : ℤ) (z w : OffAxisSource (G := G) ν B),
          w.val = deckCoordinates ν k z.val →
          ∀ (hbase : coverPoint ν B w = coverPoint ν B z) (v : SU2Model),
            (L.unitaryFrame w).symm v =
              (hbase.symm ▸ (L.unitaryFrame z).symm (deckUnitaryAction ν ell (-k) v))) ∧
        (∀ (z : OffAxisSource (G := G) ν B) (v w : SU2Model),
          E.bundle.determinant (coverPoint ν B z).val ![(L.unitaryFrame z).symm v, (L.unitaryFrame z).symm w] =
            v 0 * w 1 - v 1 * w 0) ∧
        (∀ hOpen : IsOpen (OffAxisSource (G := G) ν B),
          let O : TopologicalSpace.Opens (Model 4) := ⟨OffAxisSource (G := G) ν B, hOpen⟩
          ContMDiff 𝓘(ℝ, Model 4) (𝓡 4) ∞ (fun z : O => coverPoint ν B z) ∧
          ContMDiff ((𝓘(ℝ, Model 4)).prod 𝓘(ℝ, SU2Model))
            ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
            (fun p : O × SU2Model =>
              (⟨coverPoint ν B p.1, (L.unitaryFrame p.1).symm p.2⟩ : TotalSpace SU2Model E.Fiber)) ∧
          (∀ s : OriginalSection E, SmoothOriginalSection E s →
            ContMDiff 𝓘(ℝ, Model 4) 𝓘(ℝ, SU2Model) ∞
              (fun z : O => L.unitaryFrame z (s (coverPoint ν B z)))) ∧
          (∀ f : O → SU2Model, ContMDiff 𝓘(ℝ, Model 4) 𝓘(ℝ, SU2Model) ∞ f →
            ContMDiff 𝓘(ℝ, Model 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
              (fun z : O =>
                (⟨coverPoint ν B z, (L.unitaryFrame z).symm (f z)⟩ : TotalSpace SU2Model E.Fiber)))) ∧
        ∀ (W : TopologicalSpace.Opens (Completion.Ambient d))
          (hW : Set.range (Completion.surfaceMap d) ⊆ (W : Set (Completion.Ambient d))),
          let R := trivialNormalReduction.{u} G W hW
          R.neighborhood = W ∧
          (∀ (z : OffAxisSource (G := G) ν B)
            (hq : (coverPoint ν B z).val ∈ R.neighborhood)
            (v : E.Fiber (coverPoint ν B z)),
            L.unitaryFrame z (R.projection ⟨(coverPoint ν B z).val, hq⟩ v) =
              WithLp.toLp 2 (fun i => if i = 0 then L.unitaryFrame z v 0 else 0)) ∧
          (∀ (z : OffAxisSource (G := G) ν B)
            (hq : (coverPoint ν B z).val ∈ R.neighborhood) (v : SU2Model),
            R.projection ⟨(coverPoint ν B z).val, hq⟩ ((L.unitaryFrame z).symm v) =
              (L.unitaryFrame z).symm (WithLp.toLp 2 (fun i => if i = 0 then v 0 else 0))) ∧
          (∀ (z : OffAxisSource (G := G) ν B)
            (hq : (coverPoint ν B z).val ∈ R.neighborhood)
            (v : E.Fiber (coverPoint ν B z)),
            L.unitaryFrame z (ASDReference.residueAction E R ⟨(coverPoint ν B z).val, hq⟩ v) =
              Complex.I • ((2 : ℂ) •
                (WithLp.toLp 2 (fun i => if i = 0 then L.unitaryFrame z v 0 else 0) : SU2Model) -
                  L.unitaryFrame z v))) ∧
        (∀ (s : Completion.Surface d)
          (z : OffAxisSource (G := G) ν (family s).chart)
          (hq : (coverPoint ν (family s).chart z).val ∈ red.neighborhood)
          (v : E.Fiber (coverPoint ν (family s).chart z)),
          (family s).unitaryFrame z
            (red.projection ⟨(coverPoint ν (family s).chart z).val, hq⟩ v) =
            WithLp.toLp 2 (fun i => if i = 0 then (family s).unitaryFrame z v 0 else 0)) ∧
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < min (r true) (r false) ∧
      ρ ≤ s / 2 ∧ (∀ e, ρ < r e) ∧
    ∃ (χ : ℝ → ℝ) (η : ∀ q : X, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
      ContDiff ℝ ∞ χ ∧
      (∀ x : ℝ, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x : ℝ, 0 ≤ x → x ≤ ρ / 2 → χ x = 1) ∧
      (∀ x : ℝ, x < ρ → 0 < χ x) ∧
      (∀ x : ℝ, ρ ≤ x → χ x = 0) ∧
      ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
        (fun t : TangentBundle (𝓡 4) X => η t.proj t.2) ∧
      (∀ (a : Completion.Surface d) (x : Model 4)
          (hx : x ∈ (D' a).chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)) (v : Model 4),
        η (normalChartPoint G (D' a) x hx hn)
          (normalChartVector G (D' a) x hx hn v) =
        χ (normalRadius x) *
          (ASDGeometry.angularCoefficient x v + A a (baseCoordinates x) (baseCoordinates v))) ∧
      (∀ q : X, q.val ∉ V₀ → η q = 0) ∧
      ASDReference.AngularModelCondition E ⟨g, D', b, A⟩ red χ η ∧
        ∃ (ηe bEnd : ∀ e : Bool, (p : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) e)) →
            TangentSpace I₃ p →L[ℝ] ℝ)
          (Fs : Bool → (p : UnitS3) → TangentSpace I₃ p →L[ℝ] ℝ),
          (∀ e : Bool, let k := ASDGeometry.endKnot (K := K) e
            ContMDiff (𝓡 3).tangent 𝓘(ℝ, ℝ) ∞
              (fun u : TangentBundle I₃ (KnotHolonomy.Family.KnotComplement.Complement k) => ηe e u.proj u.2) ∧
            ContMDiff (𝓡 3).tangent 𝓘(ℝ, ℝ) ∞
              (fun u : TangentBundle I₃ (KnotHolonomy.Family.KnotComplement.Complement k) => bEnd e u.proj u.2) ∧
            (∀ p, p ∉ puncturedTube k → ηe e p = 0) ∧
            (∀ p v, bEnd e p v - x.val * ηe e p v = ((bd e).val p v 0 0).im) ∧
            (∀ (p : nativeTubeSourceOpen k) (v : TangentSpace sourceModel p),
              let w := nativeTubeSourceDerivativeEquiv k p v
              nativeTubeOneFormPullback k (ηe e) p v = χ ‖p.1.2‖ * sourceAngularForm (p : Source) w ∧
              (‖p.1.2‖ ≤ ρ / 2 → nativeTubeOneFormPullback k (bEnd e) p v = β e p.1.1 w.1)) ∧
            ContMDiff (𝓡 3).tangent 𝓘(ℝ, ℝ) ∞
              (fun u : TangentBundle I₃ UnitS3 => Fs e u.proj u.2) ∧
            (∀ (p : KnotHolonomy.Family.KnotComplement.Complement k) (v : TangentSpace I₃ p),
              Fs e p.val (mfderiv I₃ I₃ (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement k → UnitS3) p v) = bEnd e p v) ∧
            ∀ (p : Source), ‖p.2‖ < ρ / 2 → ∀ v : TangentSpace sourceModel p,
              Fs e (tubeMap k p) (mfderiv sourceModel I₃ (tubeMap k) p v) = β e p.1 v.1) ∧
          (∀ e : Bool, let k := ASDGeometry.endKnot (K := K) e
            (∀ p ∈ puncturedTube k, ρ ≤ ‖(tubeInverse k p).2‖ →
              ηe e p = 0 ∧ ∀ v : TangentSpace I₃ p,
                bEnd e p v = ((bd e).val p v 0 0).im) ∧
            (∀ p : KnotHolonomy.Family.KnotComplement.Complement k, (p ∈ puncturedTube k → ρ ≤ ‖(tubeInverse k p).2‖) →
              ηe e p = 0 ∧
              ∀ v : TangentSpace I₃ p,
                bEnd e p v = ((bd e).val p v 0 0).im ∧
                Fs e p.val (mfderiv I₃ I₃ (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement k → UnitS3) p v) =
                  ((bd e).val p v 0 0).im) ∧
            (∀ p : KnotHolonomy.Family.KnotComplement.Complement k, ηe e p ≠ 0 →
              p ∈ puncturedTube k ∧ ‖(tubeInverse k p).2‖ < ρ) ∧
            ∀ (p : nativeTubeSourceOpen k) (v : TangentSpace sourceModel p),
              let w := nativeTubeSourceDerivativeEquiv k p v
              (ρ ≤ ‖p.1.2‖ →
                nativeTubeOneFormPullback k (ηe e) p v = 0 ∧
                nativeTubeOneFormPullback k (bEnd e) p v =
                  (nativeTubeMatrixPullback k (bd e).val p v 0 0).im) ∧
              (‖p.1.2‖ < r e →
                nativeTubeOneFormPullback k (bEnd e) p v =
                  β e p.1.1 w.1 + x.val * (χ ‖p.1.2‖ - 1) * sourceAngularForm (p : Source) w)) ∧
          (∀ e (q : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) e)) (w : TangentSpace I₃ q),
            (bd e).val q w = (bEnd e q w - x.val * ηe e q w) • BoundaryModel.generator) ∧
          ∃ b₀ : (p : Completion.Ambient d) → TangentSpace IA p →L[ℝ] ℝ,
            ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
              (fun z : TangentBundle IA (Completion.Ambient d) => b₀ z.proj z.2) ∧
            (∀ e (p : UnitS3 × Completion.PositiveTime)
                (v : TangentSpace Completion.ambientEndModel p),
              b₀ (ASDGeometry.openEndMap (d := d) e p)
                (mfderiv Completion.ambientEndModel IA (ASDGeometry.openEndMap (d := d) e) p v) =
                  Fs e p.1 v.1) ∧
            (∀ e (p : UnitS3 × Completion.PositiveTime)
                (hp : ASDGeometry.openEndMap (d := d) e p ∉ range (Completion.surfaceMap d))
                (v : TangentSpace Completion.ambientEndModel p),
              let q := ASDGeometry.endBoundaryPoint (G₀ d) e p hp
              let w := ASDGeometry.endSpatialVector (G₀ d) e p hp v
              let a := b₀ (ASDGeometry.openEndMap (d := d) e p)
                (mfderiv Completion.ambientEndModel IA (ASDGeometry.openEndMap (d := d) e) p v)
              a = bEnd e q w ∧
              a - x.val * ηe e q w = ((bd e).val q w 0 0).im ∧
              (bd e).val q w = (a - x.val * ηe e q w) • BoundaryModel.generator ∧
              ((q ∈ puncturedTube (ASDGeometry.endKnot (K := K) e) →
                  ρ ≤ ‖(tubeInverse (ASDGeometry.endKnot (K := K) e) q).2‖) →
                ηe e q = 0 ∧ a = ((bd e).val q w 0 0).im ∧
                (bd e).val q w = a • BoundaryModel.generator)) ∧
    let R := fun y => (b₀ (P y)).comp (mfderiv (𝓡 4) (𝓡 4) P y)
    ∃ a : ℝ, 0 < a ∧ a < s / 2 ∧ a < ρ / 2 ∧
      (∀ e, a < min (innerRadius (ASDGeometry.endKnot (K := K) e)) (ρ / 2)) ∧
      (∀ e (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
        openEndMap (d := d) e p ∈ O a →
        b₀ (openEndMap (d := d) e p) = R (openEndMap (d := d) e p)) ∧
    ∃ (ψ : Completion.Ambient d → ℝ)
      (α : ∀ y : Completion.Ambient d, TangentSpace (𝓡 4) y →L[ℝ] ℝ)
      (V : Set (Completion.Ambient d)),
      ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ψ ∧
      (∀ y, 0 ≤ ψ y ∧ ψ y ≤ 1) ∧ tsupport ψ ⊆ O a ∧
      IsOpen V ∧ range (Completion.surfaceMap d) ⊆ V ∧ closure V ⊆ O a ∧
      (∀ y, α y = (1 - ψ y) • b₀ y + ψ y • R y) ∧
      ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
        (fun t : TangentBundle (𝓡 4) (Completion.Ambient d) => α t.proj t.2) ∧
      (∀ᶠ y in 𝓝ˢ (O a)ᶜ, ψ y = 0 ∧ α y = b₀ y) ∧
      (∀ y ∈ closure V, ψ y = 1 ∧ α y = R y) ∧
      (∀ᶠ y in 𝓝ˢ (range (Completion.surfaceMap d)), y ∈ V ∧ ψ y = 1 ∧ α y = R y) ∧
      (∀ e (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
        α (openEndMap (d := d) e p) = b₀ (openEndMap (d := d) e p) ∧
        ∀ v : TangentSpace Completion.ambientEndModel p,
          α (openEndMap (d := d) e p)
            (mfderiv Completion.ambientEndModel (𝓡 4) (openEndMap (d := d) e) p v) =
              Fs e p.1 v.1) ∧
    (∀ e (p : UnitS3 × Completion.PositiveTime)
        (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d)),
      1 < p.2.val → ∀ v : TangentSpace Completion.ambientEndModel p,
      let q := endBoundaryPoint G e p hp
      let w := endSpatialVector G e p hp v
      let z := openEndMap (d := d) e p
      let u := mfderiv Completion.ambientEndModel (𝓡 4) (openEndMap (d := d) e) p v
      let y := η (endPoint G e p hp) (endVector G e p hp v)
      y = ηe e q w ∧ α z u = bEnd e q w ∧
      α z u - x.val * y = ((bd e).val q w 0 0).im ∧
      (bd e).val q w = (α z u - x.val * y) • BoundaryModel.generator) ∧
    (∀ (t : Completion.Surface d),
      let U := W t
      let L := L₀ t
      let C := (family t).chart
      let a := fun y : Model 2 => (b₀ (L y)).comp
        ((mfderiv 𝓘(ℝ, Model 2) (𝓡 4) L y).comp
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap))
      ContDiffOn ℝ ∞ a U ∧
      ∃ B : Model 4 → Model 4 →L[ℝ] ℝ,
        ContDiffOn ℝ ∞ B (baseCoordinates ⁻¹' U) ∧
        (∀ w u, B w u = a (baseCoordinates w) (baseCoordinates u)) ∧
        (∀ w v, B w (ASDGeometry.normalInclusion v) = 0) ∧
        (∀ ν w, B (normalUniformizingCoordinates ν w) = B w) ∧
        ∀ (ν : ℕ) (z : Model 4),
          z ∈ uniformizingSource G ν C → ASDGeometry.normalProjection z = 0 →
          let D := uniformizingMap G ν C
          ∃ r : ℝ, 0 < r ∧ ∀ w ∈ Metric.closedBall z r,
            w ∈ uniformizingSource G ν C ∧ D w ∈ V ∧ baseCoordinates w ∈ U ∧
            ψ (D w) = 1 ∧ α (D w) = R (D w) ∧
            P (D w) = L (baseCoordinates w) ∧
            ContMDiffAt 𝓘(ℝ, Model 4) (𝓡 4) ∞ (P ∘ D) w ∧
            ContDiffAt ℝ ∞ B w ∧
            (ASDGeometry.normalProjection w ≠ 0 → ∀ u : Model 4,
              α (D w) (uniformizingDerivative G ν C w
                ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm u)) = B w u)) ∧
    ∃ Abar : ASDReference.AmbientConnection E,
    ∃ Aref : ASDConfiguration.SmoothSU2Connection E,
      DiagonalReferenceWithIntegral.{u} d V₀ hT hsurf η α x.val bd ηe bEnd Abar Aref ∧
    let D : ASDGeometry.MetricData G := ⟨g, D', b, A⟩
    (∀ (J : ASDAdjoint.Geometry E) (Dref : NativeAdjointConnection E J Aref.val.val)
      (t : Completion.Surface d),
      ∃ B : Model 4 → Model 4 →L[ℝ] AdjointModel →L[ℝ] AdjointModel,
        CoverConnectionCondition E (atlas.charts t) J Aref.val.val Dref B) ∧
    ASDReference.ReferenceExistenceGoal E D x.val bd ∧
    ASDReference.JointReferenceExistenceGoal E ν x.val bd ∧
    CovariantDerivative.ContMDiffCovariantDerivative Abar ∞ ∧
    ASDReference.AmbientSU2Condition E Abar ∧
    ASDReference.ParallelReduction E red Abar ∧
    ASDReference.NormalReferenceEquation E red x.val η Abar Aref ∧
    ASDReference.EndReferenceCondition E bd Aref ∧
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
    let μ := ASDMetricVolumeConstruction.metricVolume G D.metric
    let J := AdjointGeometryConstruction.geometry E
    let Dref := NativeAdjointConnectionConstruction.nativeAdjointConnection E J Aref
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    μ = Classical.choose (ASDMetricVolumeConstruction.volumeGoal (G := G) D.metric) ∧
    ASDGeometry.MetricVolumeCondition G D.metric μ ∧
    (∀ a : ASDGeometry.Complement G,
      MeasureTheory.Measure.map (extChartAt (𝓡 4) a)
        (μ.restrict (extChartAt (𝓡 4) a).source) =
      ((MeasureTheory.volume : MeasureTheory.Measure (Model 4)).withDensity
        (fun z => ENNReal.ofReal (Real.sqrt (ASDGeometry.chartMetricGram G D.metric a z).det))).restrict
          (extChartAt (𝓡 4) a).target) ∧
    (∀ μ' : ASDGeometry.VolumeMeasure G,
      ASDGeometry.MetricVolumeCondition G D.metric μ' ↔ μ' = μ) ∧
    (∀ μ' : ASDGeometry.VolumeMeasure G,
      ASDGeometry.MetricVolumeCondition G D.metric μ' →
      (ASDConfiguration.KappaIntegrable E D.metric μ' Aref ↔
        ASDConfiguration.KappaIntegrable E D.metric μ Aref) ∧
      ASDConfiguration.kappa E D.metric μ' Aref = ASDConfiguration.kappa E D.metric μ Aref) ∧
    J = Classical.choice (AdjointGeometryConstruction.geometryGoal E) ∧
    Dref = Classical.choice (NativeAdjointConnectionConstruction.inducedConnectionGoal E J Aref) ∧
    CovariantDerivative.ContMDiffCovariantDerivative Dref.val ∞ ∧
    (∀ (T : ASDAdjoint.Section E) (σ : ASDAdjoint.OriginalSection E),
      ASDAdjoint.SmoothSection E J T → ASDAdjoint.SmoothOriginalSection E σ →
      ∀ (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q),
        ASDAdjoint.AdjointFiber.toEnd _ (Dref.val T q v) (σ q) =
          ASDAdjoint.derivativeAction E Aref.val.val T σ q v ∧
        ASDAdjoint.AdjointFiber.toEnd _ (Dref.val T q v) (σ q) =
          Aref.val.val (fun p => ASDAdjoint.AdjointFiber.toEnd _ (T p) (σ p)) q v -
            ASDAdjoint.AdjointFiber.toEnd _ (T q) (Aref.val.val σ q v) ∧
        Aref.val.val (fun p => ASDAdjoint.AdjointFiber.toEnd _ (T p) (σ p)) q v =
          ASDAdjoint.AdjointFiber.toEnd _ (Dref.val T q v) (σ q) +
            ASDAdjoint.AdjointFiber.toEnd _ (T q) (Aref.val.val σ q v)) ∧
    (∀ t : Completion.Surface d,
      let L := atlas.charts t
      ∃ C : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel,
        ASDAdjoint.CoverConnectionCondition E L J Aref.val.val Dref C ∧
        ∀ (T : ASDAdjoint.Section E) (σ : ASDAdjoint.OriginalSection E),
        ASDAdjoint.SmoothSection E J T → ASDAdjoint.SmoothOriginalSection E σ →
        ∀ (z : ASDAdjoint.OffAxisSource (G := G) ν L.chart) (w : Model 4),
          let q := ASDAdjoint.coverPoint ν L.chart z
          let v := ASDAdjoint.coverTangent ν L.chart z w
          let Y := fderivWithin ℝ (ASDAdjoint.localLift E L T)
            (ASDAdjoint.OffAxisSource (G := G) ν L.chart) z.val w +
            C z.val w (ASDAdjoint.localLift E L T z.val)
          (L.fiberIsometry z).symm Y = Dref.val T q v ∧
          ASDAdjoint.AdjointFiber.toEnd _ ((L.fiberIsometry z).symm Y) (σ q) =
            ASDAdjoint.derivativeAction E Aref.val.val T σ q v ∧
          ASDAdjoint.AdjointFiber.toEnd _ Y (L.unitaryFrame z (σ q)) =
            L.unitaryFrame z (ASDAdjoint.derivativeAction E Aref.val.val T σ q v)) ∧
    let H := EndGeometryConstruction.endGeometry E
    let DE := NativeEndConnectionConstruction.nativeEndConnection E H Aref
    ∀ (order : ℕ), 4 ≤ order →
    ∀ (weight : ASDGeometry.Complement G → ℝ) (delta : Bool → ℝ),
    let S : ASDSetup.Raw.{u} d ν x.val :=
      ⟨G, E, J, H, atlas, D, μ, Aref, Dref, DE, order, weight, delta, red, χ, η, Abar, bd⟩
    S.GeometryConditions ∧
    ASDNormalConventions.PositiveNormalConvention S ∧
    ASDCharacteristicNumbers.ReductionEndCondition S.bundle S.normalReduction ∧
    S.BoundaryIsFlat ∧
    S.completion = G ∧
    S.bundle = E ∧
    S.adjoint = J ∧
    S.endGeometry = H ∧
    S.atlas = atlas ∧
    S.metricData = D ∧
    S.measure = μ ∧
    S.reference = Aref ∧
    S.nativeAdjoint = Dref ∧
    S.nativeEnd = DE ∧
    S.order = order ∧
    S.weight = weight ∧
    S.delta = delta ∧
    S.normalReduction = red ∧
    S.cutoff = χ ∧
    S.angularForm = η ∧
    S.ambientReference = Abar ∧
    S.boundary = bd ∧
    (∀ μ' : ASDGeometry.VolumeMeasure S.completion,
      ASDGeometry.MetricVolumeCondition S.completion S.metricData.metric μ' →
      μ' = S.measure ∧
      ∀ A : ASDConfiguration.SmoothSU2Connection S.bundle,
        (ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric μ' A ↔
          ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric S.measure A) ∧
        ASDConfiguration.kappa S.bundle S.metricData.metric μ' A =
          ASDConfiguration.kappa S.bundle S.metricData.metric S.measure A) ∧
    ASDReference.ReferenceExistenceGoal S.bundle S.metricData x.val S.boundary ∧
    ASDReference.JointReferenceExistenceGoal S.bundle ν x.val S.boundary ∧
    (∀ (σ : ∀ y : Completion.Ambient d, E.AmbientFiber y),
      ASDReference.SmoothAmbientSection E σ →
      ∀ (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q),
      let a := (show E.AmbientFiber q.val from Aref.val.val (fun p => σ p.val) q v)
      let b := Abar σ q.val (mfderiv (𝓡 4) (𝓡 4)
        (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q v)
      (∀ hq : q.val ∈ red.neighborhood,
        a + (x.val * η q v) • ASDReference.residueAction E red ⟨q.val, hq⟩ (σ q.val) = b) ∧
      (q.val ∉ red.neighborhood → η q = 0 ∧ a = b) ∧
      (η q v = 0 → a = b)) ∧
    H = Classical.choice (EndGeometryConstruction.endGeometryGoal E) ∧
    DE = Classical.choice (NativeEndConnectionConstruction.nativeEndConnectionGoal E H Aref) ∧
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI := H.fiberBundle
    letI := H.vectorBundle
    letI := H.smoothBundle
    CovariantDerivative.ContMDiffCovariantDerivative Dref.val ∞ ∧
    CovariantDerivative.ContMDiffCovariantDerivative DE.val ∞ ∧
    (∀ (T : ASDAdjoint.Section E) (σ : ASDAdjoint.OriginalSection E),
      ASDAdjoint.SmoothSection E J T → ASDAdjoint.SmoothOriginalSection E σ →
      ∀ (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q),
        ASDAdjoint.AdjointFiber.toEnd _ (Dref.val T q v) (σ q) =
          ASDAdjoint.derivativeAction E Aref.val.val T σ q v ∧
        Aref.val.val (fun p => ASDAdjoint.AdjointFiber.toEnd _ (T p) (σ p)) q v =
          ASDAdjoint.AdjointFiber.toEnd _ (Dref.val T q v) (σ q) +
            ASDAdjoint.AdjointFiber.toEnd _ (T q) (Aref.val.val σ q v)) ∧
    ∀ (T : ASDWeightedGauge.EndSection E) (σ : ASDAdjoint.OriginalSection E),
      ASDWeightedGauge.SmoothEndSection E H T → ASDAdjoint.SmoothOriginalSection E σ →
      ∀ (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q),
        ASDAdjoint.FrobeniusEnd.toEnd _ (DE.val T q v) (σ q) =
          Aref.val.val (fun p => ASDAdjoint.FrobeniusEnd.toEnd _ (T p) (σ p)) q v -
            ASDAdjoint.FrobeniusEnd.toEnd _ (T q) (Aref.val.val σ q v) ∧
        Aref.val.val (fun p => ASDAdjoint.FrobeniusEnd.toEnd _ (T p) (σ p)) q v =
          ASDAdjoint.FrobeniusEnd.toEnd _ (DE.val T q v) (σ q) +
            ASDAdjoint.FrobeniusEnd.toEnd _ (T q) (Aref.val.val σ q v) := bothPrescribedEndsAdmitTheSamePositiveNormalRawSetupOnEachDisk.{u}

end KnotHolonomy.ProofExecution20261113.OriginalBothPrescribedEndsAdmitTheSamePositiveNormalRawSetupOnEachDisk
