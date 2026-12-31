import KnotHolonomy.ProofExecution20261113.OriginalOneMetricTubeSupportsPhaseChangesRetractionAndBothAngularEnds
import KnotHolonomy.ProofExecution20261113.OriginalMetricPhaseChangesSupplyTheActualReducedOrbifoldAtlas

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

open Set Function Filter Bundle Manifold Topology
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open CompletionNormalQuotientTransport CompletionNormalQuotientTopology
open CompletionNormalQuotientLocalFactory CompletionNormalQuotientTrivialization
open CompletionNormalFiberBundle CompletionNormalVectorBundle
open CompletionNormalMetricSeam
open CompletionNativeEndNormalMetric
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open CompletionRelativeNormalMetric
open CompletionOrientedNormalFrame
open OriginalRelativeNormalDisksShareOnePositiveTubularRadius
open OriginalOrderedFourCoordinatesCoverTheRelativeNormalDiskBundle
open OriginalASDLinearizationToNativeFredholm
open OriginalRelativeNormalMetricGivesASmoothSquaredRadius
open OriginalRelativeTubeCarriesAdaptedNormalChartsOfOneRadius
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis
open ASDGeometry
open OriginalTubeAndEndBilinearFormsAgreeAboveHalf
open OriginalPositiveTubeChartsCarryTheConeAndConnectionLaws
open OriginalMetricHalfTubeRetainsTheSameNormalInverse
open OriginalHighTubePointsReadTheirNativeEndCoordinates
open OriginalSmallNativeTubeLiesInTheAdaptedChartUnion
open OriginalNormalProjectionRetractsEverySmallerMetricTube
open OriginalTheMetricRetractionAndAngularCutoffsShareOneNormalInverse
open OriginalActualTubeOverlapsCarrySmoothChangesAndUnitaryTransport
open ASDAdjoint
open scoped _root_.Topology Bundle Manifold ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.FullContracts20261013.ASDSectors
open ASDAdjoint AdjointUnitaryConjugation
open TrivialFramedSU2Bundle TrivialNormalReduction
open OriginalOneMetricTubeSupportsPhaseChangesRetractionAndBothAngularEnds
open OriginalMetricPhaseChangesSupplyTheActualReducedOrbifoldAtlas

namespace KnotHolonomy.ProofExecution20261113.OriginalOneMetricTubeCarriesTheActualReducedAtlasAndEveryAngularCutoff

universe u

private theorem outerPoint {K : Representative} {d : ImmersedDisk K}
    (G : Completion.Geometry d) : Nonempty (ASDGeometry.Complement G) := by
  let q := KnotHolonomy.Family.KnotComplement.chosenPoint K
  let p : UnitS3 × Completion.PositiveTime := (q.val, ⟨1, by
    change (0 : ℝ) < 1
    exact zero_lt_one⟩)
  refine ⟨⟨Completion.outerOpenEnd d p, ?_⟩⟩
  change p ∉ Completion.outerOpenEnd d ⁻¹' range (Completion.surfaceMap d)
  rw [G.outerOpenEnd_surface_preimage]
  exact q.property

/-- The phase changes are taken from the metric that gives the angular forms.
The atlas and its projection are fixed before the cutoff radius is supplied. -/
theorem oneMetricTubeCarriesTheActualReducedAtlasAndEveryAngularCutoff :
∀ {K : Representative} (d : ImmersedDisk K) (ν ell : ℕ) (omega : ℝ),
  0 < ν → (ν : ℝ) * omega = ell →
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
    ∃ (D : Completion.Surface d → AdaptedNormalChart G)
      (H : Set (Completion.Ambient d)),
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
      (∀ (k : ℤ) (T : AdjointModel) (v : SU2Model),
        AdjointFiber.toEnd _ (I k T) v =
          deckUnitaryAction ν ell k
            (AdjointFiber.toEnd _ T (deckUnitaryAction ν ell (-k) v))) ∧
      (∀ (k : ℤ) (q : ASDGeometry.Complement G) (H : E.Fiber q ≃ₗᵢ[ℂ] SU2Model),
        I k = (adjointConjugation E q H).symm.trans
          (adjointConjugation E q (H.trans (U (deckCircle ν k))))) ∧
      (∀ J : ℤ → AdjointModel ≃ₗᵢ[ℝ] AdjointModel,
        (∀ (k : ℤ) (T : AdjointModel) (v : SU2Model),
          AdjointFiber.toEnd _ (J k T) v =
            deckUnitaryAction ν ell k
              (AdjointFiber.toEnd _ T (deckUnitaryAction ν ell (-k) v))) →
        J = I) ∧
      (∀ a b : Circle, (U a).symm.trans (U b) = U (b / a)) ∧
      ∃ atlas : OrbifoldAtlas E ν omega,
        ASDReference.AtlasReductionCondition E ⟨g, D', b, A⟩ red atlas ∧
        (∀ (W : TopologicalSpace.Opens (Completion.Ambient d))
          (hW : Set.range (Completion.surfaceMap d) ⊆ (W : Set (Completion.Ambient d))),
          ASDReference.AtlasReductionCondition E ⟨g, D', b, A⟩
            (trivialNormalReduction.{u} G W hW) atlas) ∧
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
        (∀ (s t : Completion.Surface d)
          (z : OffAxisSource (G := G) ν (family s).chart)
          (w : OffAxisSource (G := G) ν (family t).chart)
          (hbase : coverPoint ν (family t).chart w = coverPoint ν (family s).chart z),
          let a := CompatibleCover.normalPhase (ASDGeometry.normalProjection z.val)
          let b := CompatibleCover.normalPhase (ASDGeometry.normalProjection w.val)
          (∀ v : SU2Model, (family t).unitaryFrame w
            (hbase.symm ▸ ((family s).unitaryFrame z).symm v) = U (b / a) v) ∧
          (∀ v : SU2Model, (family s).unitaryFrame z
            (hbase ▸ ((family t).unitaryFrame w).symm v) = (U (b / a)).symm v) ∧
          (∀ T : AdjointModel,
            AdjointFiber.toEnd _ ((family t).fiberIsometry w
              (hbase.symm ▸ ((family s).fiberIsometry z).symm T)) =
              (U (b / a)).conjStarAlgEquiv (AdjointFiber.toEnd _ T)) ∧
          (∀ T : AdjointModel,
            AdjointFiber.toEnd _ ((family s).fiberIsometry z
              (hbase ▸ ((family t).fiberIsometry w).symm T)) =
              (U (b / a)).symm.conjStarAlgEquiv (AdjointFiber.toEnd _ T)) ∧
          ∀ P : OrbifoldTransition E (family s) (family t),
            z.val ∈ P.change.source → w.val = P.change z.val →
            ∀ T : AdjointModel,
              AdjointFiber.toEnd _ (P.linear z.val T) =
                (U (b / a)).conjStarAlgEquiv (AdjointFiber.toEnd _ T) ∧
              AdjointFiber.toEnd _ ((P.linear z.val).symm T) =
                (U (b / a)).symm.conjStarAlgEquiv (AdjointFiber.toEnd _ T)) ∧
    let Ω := ⋃ a, {q : X | q.val ∈ (D a).chart.target}
    IsClosed H ∧ V₀ ⊆ H ∧ H ⊆ (⋃ a, (D a).chart.target) ∧
    ∃ (η₀ : ∀ q : X, TangentSpace (𝓡 4) q →L[ℝ] ℝ) (R : X → ℝ),
    IsOpen Ω ∧
    ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 4) X => η₀ t.proj t.2)
      ((Bundle.TotalSpace.proj : TangentBundle (𝓡 4) X → X) ⁻¹' Ω) ∧
    ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ R Ω ∧
    (∀ q ∈ Ω, 0 < R q) ∧
    {q : X | q.val ∈ V₀} = Ω ∩ {q | R q < s / 2} ∧
    (∀ (a : Completion.Surface d) (x : Model 4)
        (hx : x ∈ (D a).chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)),
      (∀ v, η₀ (normalChartPoint G (D a) x hx hn)
        (normalChartVector G (D a) x hx hn v) =
          angularCoefficient x v + A a (baseCoordinates x) (baseCoordinates v)) ∧
      R (normalChartPoint G (D a) x hx hn) = normalRadius x) ∧
    (∀ (a : Completion.Surface d) (x : Model 4)
        (hx : x ∈ (D' a).chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)),
      (∀ v, η₀ (normalChartPoint G (D' a) x hx hn)
        (normalChartVector G (D' a) x hx hn v) =
          angularCoefficient x v + A a (baseCoordinates x) (baseCoordinates v)) ∧
      R (normalChartPoint G (D' a) x hx hn) = normalRadius x) ∧
    ∀ ρ : ℝ, 0 < ρ → ρ ≤ s / 2 →
    ∃ (χ : ℝ → ℝ) (η : ∀ q : X, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
      ContDiff ℝ ∞ χ ∧
      (∀ x : ℝ, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x : ℝ, 0 ≤ x → x ≤ ρ / 2 → χ x = 1) ∧
      (∀ x : ℝ, x < ρ → 0 < χ x) ∧
      (∀ x : ℝ, ρ ≤ x → χ x = 0) ∧
      ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
        (fun t : TangentBundle (𝓡 4) X => η t.proj t.2) ∧
      (∀ q ∈ Ω, η q = χ (R q) • η₀ q) ∧
      (∀ q ∉ Ω, η q = 0) ∧
      (∀ q ∉ Ω ∩ {q | R q < ρ}, η q = 0) ∧
      (∀ q ∈ Ω, 0 ≤ R q → R q ≤ ρ / 2 → η q = η₀ q) ∧
      (∀ (a : Completion.Surface d) (x : Model 4)
          (hx : x ∈ (D a).chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)) (v : Model 4),
        η (normalChartPoint G (D a) x hx hn)
          (normalChartVector G (D a) x hx hn v) =
        χ (normalRadius x) *
          (angularCoefficient x v + A a (baseCoordinates x) (baseCoordinates v))) ∧
      (∀ (a : Completion.Surface d) (x : Model 4)
          (hx : x ∈ (D' a).chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)) (v : Model 4),
        η (normalChartPoint G (D' a) x hx hn)
          (normalChartVector G (D' a) x hx hn v) =
        χ (normalRadius x) *
          (angularCoefficient x v + A a (baseCoordinates x) (baseCoordinates v))) ∧
      (∀ q ∈ Ω ∩ {q | R q < ρ}, q.val ∈ V₀) ∧
      (∀ q : X, q.val ∉ V₀ → η q = 0) ∧
      (∀ (E : ASDSectors.FramedSU2Bundle.{u} d G) (red : ASDReference.NormalReduction E),
        (red.neighborhood : Set (Completion.Ambient d)) ⊆ V₀ →
        (∀ q ∈ Ω ∩ {q | R q < ρ}, q.val ∈ red.neighborhood) →
        ASDReference.AngularModelCondition E ⟨g, D', b, A⟩ red χ η) ∧
      (∀ (E : ASDSectors.FramedSU2Bundle.{u} d G) (red : ASDReference.NormalReduction E),
        (red.neighborhood : Set (Completion.Ambient d)) = V₀ →
        ASDReference.AngularModelCondition E ⟨g, D', b, A⟩ red χ η) ∧
      ASDReference.AngularModelCondition E ⟨g, D', b, A⟩ red χ η ∧
      ∀ e : Bool,
        let k := ASDGeometry.endKnot (K := K) e
        ∀ (ηe : (q : KnotHolonomy.Family.KnotComplement.Complement k) →
          TangentSpace (𝓡 3) q →L[ℝ] ℝ),
        (∀ q, q ∉ puncturedTube k → ηe q = 0) →
        (∀ (p : nativeTubeSourceOpen k) (v : TangentSpace sourceModel p),
          nativeTubeOneFormPullback k ηe p v =
            χ ‖p.1.2‖ * sourceAngularForm (p : Source) (nativeTubeSourceDerivativeEquiv k p v)) →
          ∀ (p : UnitS3 × Completion.PositiveTime)
            (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d)),
            1 < p.2.val →
            ∀ v : TangentSpace Completion.ambientEndModel p,
              η (endPoint G e p hp) (endVector G e p hp v) =
                ηe (endBoundaryPoint G e p hp) (endSpatialVector G e p hp v) := by
  intro K d ν ell omega hν hInt G _X
  let _ := G.ambientCharts; let _ := G.ambientManifold
  let _ := G.surfaceCharts; let _ := G.surfaceManifold
  let _ := G.surfaceT2; let _ := G.surfaceSecondCountable
  obtain ⟨hgoal, W, b, A, hAchart, hW, s, hs, hinner, g, D', hpos, hconn, hmetric,
    hchange, _hpairs, _hradii, P, O, L₀, hsmall, hread, hcharts, hproj,
    hbase, hsrc, hrad, D, H, hT, hsurf, hneigh, hend, hang⟩ :=
    oneMetricTubeSupportsPhaseChangesRetractionAndBothAngularEnds.{u} d ν hν
  obtain ⟨q₀⟩ := outerPoint G
  let U₀ : TopologicalSpace.Opens (Completion.Ambient d) :=
    ⟨⋃ a, (D' a).chart.target, hT⟩
  obtain ⟨U, F, I, hMatrix, hU, hInverse, hDeck, hRead, hBack, hEnds,
    hSmooth, hSections, hInvDeck, hActual, hAll, hUnique, hRatio,
    atlas, hReduction, hEvery, hChart, hCover, hData, hRed, hCross, _hLift⟩ :=
    metricPhaseChangesSupplyTheActualReducedOrbifoldAtlas.{u}
      G ν ell omega ⟨g, D', b, A⟩ q₀ hmetric hInt hchange U₀ hsurf
  exact ⟨hgoal, W, b, A, hAchart, hW, s, hs, hinner, g, D', hpos, hconn, hmetric,
    P, O, L₀, hsmall, hread, hcharts, hproj, hbase, hsrc, hrad,
    D, H, hT, hsurf, hneigh, hend, U, F, I,
    hMatrix, hU, hInverse, hDeck, hRead, hBack, hEnds, hSmooth, hSections,
    hInvDeck, hActual, hAll, hUnique, hRatio, atlas, hReduction, hEvery,
    hChart, hCover, hData, hRed, hCross, hang⟩

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K) (ν ell : ℕ) (omega : ℝ),
  0 < ν → (ν : ℝ) * omega = ell →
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
    ∃ (D : Completion.Surface d → AdaptedNormalChart G)
      (H : Set (Completion.Ambient d)),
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
      (∀ (k : ℤ) (T : AdjointModel) (v : SU2Model),
        AdjointFiber.toEnd _ (I k T) v =
          deckUnitaryAction ν ell k
            (AdjointFiber.toEnd _ T (deckUnitaryAction ν ell (-k) v))) ∧
      (∀ (k : ℤ) (q : ASDGeometry.Complement G) (H : E.Fiber q ≃ₗᵢ[ℂ] SU2Model),
        I k = (adjointConjugation E q H).symm.trans
          (adjointConjugation E q (H.trans (U (deckCircle ν k))))) ∧
      (∀ J : ℤ → AdjointModel ≃ₗᵢ[ℝ] AdjointModel,
        (∀ (k : ℤ) (T : AdjointModel) (v : SU2Model),
          AdjointFiber.toEnd _ (J k T) v =
            deckUnitaryAction ν ell k
              (AdjointFiber.toEnd _ T (deckUnitaryAction ν ell (-k) v))) →
        J = I) ∧
      (∀ a b : Circle, (U a).symm.trans (U b) = U (b / a)) ∧
      ∃ atlas : OrbifoldAtlas E ν omega,
        ASDReference.AtlasReductionCondition E ⟨g, D', b, A⟩ red atlas ∧
        (∀ (W : TopologicalSpace.Opens (Completion.Ambient d))
          (hW : Set.range (Completion.surfaceMap d) ⊆ (W : Set (Completion.Ambient d))),
          ASDReference.AtlasReductionCondition E ⟨g, D', b, A⟩
            (trivialNormalReduction.{u} G W hW) atlas) ∧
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
        (∀ (s t : Completion.Surface d)
          (z : OffAxisSource (G := G) ν (family s).chart)
          (w : OffAxisSource (G := G) ν (family t).chart)
          (hbase : coverPoint ν (family t).chart w = coverPoint ν (family s).chart z),
          let a := CompatibleCover.normalPhase (ASDGeometry.normalProjection z.val)
          let b := CompatibleCover.normalPhase (ASDGeometry.normalProjection w.val)
          (∀ v : SU2Model, (family t).unitaryFrame w
            (hbase.symm ▸ ((family s).unitaryFrame z).symm v) = U (b / a) v) ∧
          (∀ v : SU2Model, (family s).unitaryFrame z
            (hbase ▸ ((family t).unitaryFrame w).symm v) = (U (b / a)).symm v) ∧
          (∀ T : AdjointModel,
            AdjointFiber.toEnd _ ((family t).fiberIsometry w
              (hbase.symm ▸ ((family s).fiberIsometry z).symm T)) =
              (U (b / a)).conjStarAlgEquiv (AdjointFiber.toEnd _ T)) ∧
          (∀ T : AdjointModel,
            AdjointFiber.toEnd _ ((family s).fiberIsometry z
              (hbase ▸ ((family t).fiberIsometry w).symm T)) =
              (U (b / a)).symm.conjStarAlgEquiv (AdjointFiber.toEnd _ T)) ∧
          ∀ P : OrbifoldTransition E (family s) (family t),
            z.val ∈ P.change.source → w.val = P.change z.val →
            ∀ T : AdjointModel,
              AdjointFiber.toEnd _ (P.linear z.val T) =
                (U (b / a)).conjStarAlgEquiv (AdjointFiber.toEnd _ T) ∧
              AdjointFiber.toEnd _ ((P.linear z.val).symm T) =
                (U (b / a)).symm.conjStarAlgEquiv (AdjointFiber.toEnd _ T)) ∧
    let Ω := ⋃ a, {q : X | q.val ∈ (D a).chart.target}
    IsClosed H ∧ V₀ ⊆ H ∧ H ⊆ (⋃ a, (D a).chart.target) ∧
    ∃ (η₀ : ∀ q : X, TangentSpace (𝓡 4) q →L[ℝ] ℝ) (R : X → ℝ),
    IsOpen Ω ∧
    ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 4) X => η₀ t.proj t.2)
      ((Bundle.TotalSpace.proj : TangentBundle (𝓡 4) X → X) ⁻¹' Ω) ∧
    ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ R Ω ∧
    (∀ q ∈ Ω, 0 < R q) ∧
    {q : X | q.val ∈ V₀} = Ω ∩ {q | R q < s / 2} ∧
    (∀ (a : Completion.Surface d) (x : Model 4)
        (hx : x ∈ (D a).chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)),
      (∀ v, η₀ (normalChartPoint G (D a) x hx hn)
        (normalChartVector G (D a) x hx hn v) =
          angularCoefficient x v + A a (baseCoordinates x) (baseCoordinates v)) ∧
      R (normalChartPoint G (D a) x hx hn) = normalRadius x) ∧
    (∀ (a : Completion.Surface d) (x : Model 4)
        (hx : x ∈ (D' a).chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)),
      (∀ v, η₀ (normalChartPoint G (D' a) x hx hn)
        (normalChartVector G (D' a) x hx hn v) =
          angularCoefficient x v + A a (baseCoordinates x) (baseCoordinates v)) ∧
      R (normalChartPoint G (D' a) x hx hn) = normalRadius x) ∧
    ∀ ρ : ℝ, 0 < ρ → ρ ≤ s / 2 →
    ∃ (χ : ℝ → ℝ) (η : ∀ q : X, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
      ContDiff ℝ ∞ χ ∧
      (∀ x : ℝ, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x : ℝ, 0 ≤ x → x ≤ ρ / 2 → χ x = 1) ∧
      (∀ x : ℝ, x < ρ → 0 < χ x) ∧
      (∀ x : ℝ, ρ ≤ x → χ x = 0) ∧
      ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
        (fun t : TangentBundle (𝓡 4) X => η t.proj t.2) ∧
      (∀ q ∈ Ω, η q = χ (R q) • η₀ q) ∧
      (∀ q ∉ Ω, η q = 0) ∧
      (∀ q ∉ Ω ∩ {q | R q < ρ}, η q = 0) ∧
      (∀ q ∈ Ω, 0 ≤ R q → R q ≤ ρ / 2 → η q = η₀ q) ∧
      (∀ (a : Completion.Surface d) (x : Model 4)
          (hx : x ∈ (D a).chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)) (v : Model 4),
        η (normalChartPoint G (D a) x hx hn)
          (normalChartVector G (D a) x hx hn v) =
        χ (normalRadius x) *
          (angularCoefficient x v + A a (baseCoordinates x) (baseCoordinates v))) ∧
      (∀ (a : Completion.Surface d) (x : Model 4)
          (hx : x ∈ (D' a).chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)) (v : Model 4),
        η (normalChartPoint G (D' a) x hx hn)
          (normalChartVector G (D' a) x hx hn v) =
        χ (normalRadius x) *
          (angularCoefficient x v + A a (baseCoordinates x) (baseCoordinates v))) ∧
      (∀ q ∈ Ω ∩ {q | R q < ρ}, q.val ∈ V₀) ∧
      (∀ q : X, q.val ∉ V₀ → η q = 0) ∧
      (∀ (E : ASDSectors.FramedSU2Bundle.{u} d G) (red : ASDReference.NormalReduction E),
        (red.neighborhood : Set (Completion.Ambient d)) ⊆ V₀ →
        (∀ q ∈ Ω ∩ {q | R q < ρ}, q.val ∈ red.neighborhood) →
        ASDReference.AngularModelCondition E ⟨g, D', b, A⟩ red χ η) ∧
      (∀ (E : ASDSectors.FramedSU2Bundle.{u} d G) (red : ASDReference.NormalReduction E),
        (red.neighborhood : Set (Completion.Ambient d)) = V₀ →
        ASDReference.AngularModelCondition E ⟨g, D', b, A⟩ red χ η) ∧
      ASDReference.AngularModelCondition E ⟨g, D', b, A⟩ red χ η ∧
      ∀ e : Bool,
        let k := ASDGeometry.endKnot (K := K) e
        ∀ (ηe : (q : KnotHolonomy.Family.KnotComplement.Complement k) →
          TangentSpace (𝓡 3) q →L[ℝ] ℝ),
        (∀ q, q ∉ puncturedTube k → ηe q = 0) →
        (∀ (p : nativeTubeSourceOpen k) (v : TangentSpace sourceModel p),
          nativeTubeOneFormPullback k ηe p v =
            χ ‖p.1.2‖ * sourceAngularForm (p : Source) (nativeTubeSourceDerivativeEquiv k p v)) →
          ∀ (p : UnitS3 × Completion.PositiveTime)
            (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d)),
            1 < p.2.val →
            ∀ v : TangentSpace Completion.ambientEndModel p,
              η (endPoint G e p hp) (endVector G e p hp v) =
                ηe (endBoundaryPoint G e p hp) (endSpatialVector G e p hp v) := oneMetricTubeCarriesTheActualReducedAtlasAndEveryAngularCutoff.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneMetricTubeCarriesTheActualReducedAtlasAndEveryAngularCutoff
