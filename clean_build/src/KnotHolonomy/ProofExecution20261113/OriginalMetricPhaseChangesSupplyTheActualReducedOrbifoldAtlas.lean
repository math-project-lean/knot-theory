import KnotHolonomy.ProofExecution20261113.OriginalSmoothPhaseRatiosGiveBothActualOrbifoldTransitions
import KnotHolonomy.ProofExecution20261113.OriginalMetricNormalChartsSupplyTheActualReducedOrbifoldAtlasGivenTransitions

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option maxHeartbeats 42000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Bundle Manifold
open scoped _root_.Topology Bundle Manifold ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open ASDAdjoint AdjointUnitaryConjugation
open KnotHolonomy.Dots.Development.SingularAnalysis
open TrivialFramedSU2Bundle TrivialNormalReduction
open OriginalSmoothPhaseRatiosGiveBothActualOrbifoldTransitions
open OriginalMetricNormalChartsSupplyTheActualReducedOrbifoldAtlasGivenTransitions

namespace KnotHolonomy.ProofExecution20261113.OriginalMetricPhaseChangesSupplyTheActualReducedOrbifoldAtlas

universe u

/-- Move the phase condition with the adapted charts, before supplying
the dependent frame data for the orbifold charts. -/
private theorem transportChanges
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d) (ν : ℕ)
    (valid : ASDGeometry.AdaptedNormalChart G → ASDGeometry.AdaptedNormalChart G →
      OpenPartialHomeomorph (Model 4) (Model 4) → (Model 4 → Circle) → Prop)
    (A B A' B' : ASDGeometry.AdaptedNormalChart G) (ha : A = A') (hb : B = B')
    (h : ∀ z w : Model 4,
      z ∈ ASDGeometry.uniformizingSource G ν A' →
      w ∈ ASDGeometry.uniformizingSource G ν B' →
      ASDGeometry.uniformizingMap G ν B' w = ASDGeometry.uniformizingMap G ν A' z →
      ∃ (e : OpenPartialHomeomorph (Model 4) (Model 4)) (a : Model 4 → Circle),
        z ∈ e.source ∧ e z = w ∧ valid A' B' e a) :
    ∀ z w : Model 4,
      z ∈ ASDGeometry.uniformizingSource G ν A →
      w ∈ ASDGeometry.uniformizingSource G ν B →
      ASDGeometry.uniformizingMap G ν B w = ASDGeometry.uniformizingMap G ν A z →
      ∃ (e : OpenPartialHomeomorph (Model 4) (Model 4)) (a : Model 4 → Circle),
        z ∈ e.source ∧ e z = w ∧ valid A B e a := by
  cases ha
  cases hb
  exact h

theorem metricPhaseChangesSupplyTheActualReducedOrbifoldAtlas :
∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (ν ell : ℕ) (omega : ℝ) (D : ASDGeometry.MetricData G)
    (q₀ : ASDGeometry.Complement G),
    ASDGeometry.MetricConditions G ν D → (ν : ℝ) * omega = ell →
    let θ := fun z : Model 4 => CompatibleCover.normalPhase (ASDGeometry.normalProjection z)
    let valid := fun (A B : ASDGeometry.AdaptedNormalChart G)
        (e : OpenPartialHomeomorph (Model 4) (Model 4)) (h : Model 4 → Circle) =>
      e.source ⊆ ASDGeometry.uniformizingSource G ν A ∧
      e.target ⊆ ASDGeometry.uniformizingSource G ν B ∧
      ContDiffOn ℝ ∞ e e.source ∧
      ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ x ∈ e.source,
        ASDGeometry.uniformizingMap G ν B (e x) =
          ASDGeometry.uniformizingMap G ν A x) ∧
      ContDiffOn ℝ ∞ (fun x => (h x : ℂ)) e.source ∧
      ∀ (x : OffAxisSource (G := G) ν A) (y : OffAxisSource (G := G) ν B),
        x.val ∈ e.source → y.val = e x.val → θ y.val / θ x.val = h x.val
    (∀ (s t : Completion.Surface d) (z w : Model 4),
      z ∈ ASDGeometry.uniformizingSource G ν (D.normalCharts s) →
      w ∈ ASDGeometry.uniformizingSource G ν (D.normalCharts t) →
      ASDGeometry.uniformizingMap G ν (D.normalCharts t) w =
        ASDGeometry.uniformizingMap G ν (D.normalCharts s) z →
      ∃ (e : OpenPartialHomeomorph (Model 4) (Model 4)) (h : Model 4 → Circle),
        z ∈ e.source ∧ e z = w ∧ valid (D.normalCharts s) (D.normalCharts t) e h) →
    let E := trivialFramedBundle.{u} G
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (U₀ : TopologicalSpace.Opens (Completion.Ambient d))
      (hsurf : Set.range (Completion.surfaceMap d) ⊆ (U₀ : Set (Completion.Ambient d))),
    let red := trivialNormalReduction.{u} G U₀ hsurf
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
        ASDReference.AtlasReductionCondition E D red atlas ∧
        (∀ (W : TopologicalSpace.Opens (Completion.Ambient d))
          (hW : Set.range (Completion.surfaceMap d) ⊆ (W : Set (Completion.Ambient d))),
          ASDReference.AtlasReductionCondition E D
            (trivialNormalReduction.{u} G W hW) atlas) ∧
        let family := atlas.charts
        (∀ s, (family s).chart = D.normalCharts s) ∧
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
        let L := fun c : Circle => (adjointConjugation E q₀ (F q₀)).symm.trans
          (adjointConjugation E q₀ ((F q₀).trans (U c)))
        (∀ k : ℤ, L (deckCircle ν k) = I k) ∧
        ∀ (s t : Completion.Surface d) (z w : Model 4),
          z ∈ ASDGeometry.uniformizingSource G ν (family s).chart →
          w ∈ ASDGeometry.uniformizingSource G ν (family t).chart →
          ASDGeometry.uniformizingMap G ν (family t).chart w =
            ASDGeometry.uniformizingMap G ν (family s).chart z →
          ∃ (e : OpenPartialHomeomorph (Model 4) (Model 4)) (h : Model 4 → Circle)
            (P : OrbifoldTransition E (family s) (family t))
            (Q : OrbifoldTransition E (family t) (family s)),
            valid (family s).chart (family t).chart e h ∧
            z ∈ P.change.source ∧ P.change z = w ∧
            w ∈ Q.change.source ∧ Q.change w = z ∧
            P.change = e ∧ Q.change = e.symm ∧
            P.linear = (fun x => L (h x)) ∧
            Q.linear = (fun y => (L (h (e.symm y))).symm) ∧
            ContDiffOn ℝ ∞ (fun y => (h (e.symm y) : ℂ)) e.target ∧
            (∀ x ∈ e.source, Q.linear (P.change x) = (P.linear x).symm) ∧
            (∀ y ∈ e.target, P.linear (Q.change y) = (Q.linear y).symm) ∧
            (∀ (x : Model 4) (T : AdjointModel) (v : SU2Model),
              AdjointFiber.toEnd _ (P.linear x T) v =
                U (h x) (AdjointFiber.toEnd _ T ((U (h x)).symm v))) ∧
            (∀ (y : Model 4) (T : AdjointModel) (v : SU2Model),
              AdjointFiber.toEnd _ (Q.linear y T) v =
                (U (h (e.symm y))).symm (AdjointFiber.toEnd _ T (U (h (e.symm y)) v))) ∧
            ∀ (x : OffAxisSource (G := G) ν (family s).chart)
              (y : OffAxisSource (G := G) ν (family t).chart),
              x.val ∈ e.source → y.val = e x.val →
              coverPoint ν (family t).chart y = coverPoint ν (family s).chart x ∧
              θ y.val / θ x.val = h x.val ∧
              θ x.val / θ y.val = (h (e.symm y.val))⁻¹ ∧
              ∀ hb : coverPoint ν (family t).chart y = coverPoint ν (family s).chart x,
                (∀ v : E.Fiber (coverPoint ν (family s).chart x),
                  (family t).unitaryFrame y (hb.symm ▸ v) =
                    U (h x.val) ((family s).unitaryFrame x v)) ∧
                (∀ v : E.Fiber (coverPoint ν (family t).chart y),
                  (family s).unitaryFrame x (hb ▸ v) =
                    (U (h x.val)).symm ((family t).unitaryFrame y v)) ∧
                (∀ T : AdjointModel, P.linear x.val T =
                  (family t).fiberIsometry y (hb.symm ▸ ((family s).fiberIsometry x).symm T)) ∧
                (∀ T : AdjointModel, Q.linear y.val T =
                  (family s).fiberIsometry x (hb ▸ ((family t).fiberIsometry y).symm T)) := by
  intro K d G ν ell omega D q₀ hD hInt θ valid hSupply E U₀ hsurf red
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  obtain ⟨U, F, I, hMatrix, hU, hInverse, hDeck, hRead, hBack, hEnds,
    hSmooth, hSections, hInvDeck, hActual, hAll, hUnique, hRatio,
    family, hChart, hCover, hData, hRed, hCross, hAtlas⟩ :=
    metricNormalChartsSupplyTheActualReducedOrbifoldAtlasGivenTransitions.{u}
      G ν ell omega D hD hInt U₀ hsurf
  let L := fun c : Circle => (adjointConjugation E q₀ (F q₀)).symm.trans
    (adjointConjugation E q₀ ((F q₀).trans (U c)))
  have hI (k : ℤ) : L (deckCircle ν k) = I k := (hAll k q₀ (F q₀)).symm
  have hChanges (s t : Completion.Surface d) (z w : Model 4)
      (hz : z ∈ ASDGeometry.uniformizingSource G ν (family s).chart)
      (hw : w ∈ ASDGeometry.uniformizingSource G ν (family t).chart)
      (he : ASDGeometry.uniformizingMap G ν (family t).chart w =
        ASDGeometry.uniformizingMap G ν (family s).chart z) :
      ∃ (e : OpenPartialHomeomorph (Model 4) (Model 4)) (h : Model 4 → Circle),
        z ∈ e.source ∧ e z = w ∧ valid (family s).chart (family t).chart e h :=
    transportChanges G ν valid (family s).chart (family t).chart
      (D.normalCharts s) (D.normalCharts t) (hChart s) (hChart t)
      (hSupply s t) z w hz hw he
  have hLift (s t : Completion.Surface d)
      (e : OpenPartialHomeomorph (Model 4) (Model 4)) (h : Model 4 → Circle)
      (hv : valid (family s).chart (family t).chart e h) :=
    smoothPhaseRatiosGiveBothActualOrbifoldTransitions E q₀ (F q₀) ell U hU hInverse
      ν omega (family s) (family t) e h hv.1 hv.2.1 hv.2.2.1 hv.2.2.2.1
      hv.2.2.2.2.1 hv.2.2.2.2.2.1 hv.2.2.2.2.2.2
      (fun x y hb => (hCross s t x y hb).1)
  have hOverlap (s t : Completion.Surface d) (z w : Model 4)
      (hz : z ∈ ASDGeometry.uniformizingSource G ν (family s).chart)
      (hw : w ∈ ASDGeometry.uniformizingSource G ν (family t).chart)
      (he : ASDGeometry.uniformizingMap G ν (family s).chart z =
        ASDGeometry.uniformizingMap G ν (family t).chart w) :
      ∃ P : OrbifoldTransition E (family s) (family t),
        z ∈ P.change.source ∧ P.change z = w := by
    obtain ⟨e, h, hsrc, hval, hv⟩ := hChanges s t z w hz hw he.symm
    obtain ⟨P, _, hP, _⟩ := hLift s t e h hv
    refine ⟨P, ?_⟩
    rw [hP]
    exact ⟨hsrc, hval⟩
  obtain ⟨atlas, hFamily, hReduction, _, _, _, hEvery⟩ := hAtlas hOverlap
  refine ⟨U, F, I, hMatrix, hU, hInverse, hDeck, hRead, hBack, hEnds,
    hSmooth, hSections, hInvDeck, hActual, hAll, hUnique, hRatio,
    atlas, hReduction, hEvery, ?_⟩
  rw [hFamily]
  refine ⟨hChart, hCover, hData, hRed, hCross, hI, ?_⟩
  intro s t z w hz hw he
  obtain ⟨e, h, hsrc, hval, hv⟩ := hChanges s t z w hz hw he
  obtain ⟨P, Q, hP, hQ, hPL, hQL, hPQ, hQP, hInvSmooth,
    _, _, _, _, _, _, hAct, hInvAct, hPair⟩ := hLift s t e h hv
  have hSource : z ∈ P.change.source := by
    rw [hP]
    exact hsrc
  have hValue : P.change z = w := by
    rw [hP]
    exact hval
  have hTarget : w ∈ Q.change.source := by
    rw [hQ, ← hval]
    exact e.map_source hsrc
  have hInverseValue : Q.change w = z := by
    rw [← hValue]
    exact (hPQ z hsrc).1
  refine ⟨e, h, P, Q, hv, hSource, hValue, hTarget, hInverseValue, hP, hQ,
    hPL, hQL, hInvSmooth, fun x hx => (hPQ x hx).2, fun y hy => (hQP y hy).2,
    hAct, hInvAct, ?_⟩
  intro x y hx hy
  obtain ⟨hBase, hForward, hReverse, hFrames⟩ := hPair x y hx hy
  refine ⟨hBase, hForward, hReverse, ?_⟩
  intro hb
  obtain ⟨hf, hg, _, _, _, _, hAdj, hInvAdj⟩ := hFrames hb
  exact ⟨hf, hg, hAdj, hInvAdj⟩

end KnotHolonomy.ProofExecution20261113.OriginalMetricPhaseChangesSupplyTheActualReducedOrbifoldAtlas
