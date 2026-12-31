import KnotHolonomy.ProofExecution20261113.OriginalCorrectedFramesRealizeTheSameOrbifoldIsotropyOnEveryNormalChart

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
open KnotHolonomy.Dots.Development.SingularAnalysis
open ASDAdjoint
open TrivialFramedSU2Bundle TrivialNormalReduction
open AdjointUnitaryConjugation
open OriginalCorrectedFramesRealizeTheSameOrbifoldIsotropyOnEveryNormalChart

namespace KnotHolonomy.ProofExecution20261113.OriginalMetricNormalChartsSupplyTheActualReducedOrbifoldAtlasGivenTransitions

universe u

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}

private theorem innerEndPoint (G : Completion.Geometry d) :
    Nonempty (ASDGeometry.Complement G) := by
  obtain ⟨p⟩ := KnotHolonomy.Family.KnotComplement.complement_nonempty
    (ASDGeometry.endKnot (K := K) false)
  let z : UnitS3 × Completion.PositiveTime :=
    ⟨p.val, ⟨2, by change (0 : ℝ) < 2; norm_num⟩⟩
  refine ⟨⟨Completion.innerOpenEnd d z, ?_⟩⟩
  change Completion.innerOpenEnd d z ∉ Set.range (Completion.surfaceMap d)
  intro hz
  change z ∈ Completion.innerOpenEnd d ⁻¹' Set.range (Completion.surfaceMap d) at hz
  rw [G.innerOpenEnd_surface_preimage] at hz
  exact p.property hz

/-- Read a transition and its inverse on arbitrary model vectors. The
inverse transports a physical fiber element back along the very same
equality used by the forward map. -/
private theorem transitionInBothDirections (E : FramedSU2Bundle.{u} d G)
    {ν : ℕ} {omega : ℝ} (L L' : OrbifoldChart E ν omega)
    (P : OrbifoldTransition E L L')
    (z : OffAxisSource (G := G) ν L.chart)
    (w : OffAxisSource (G := G) ν L'.chart)
    (hz : z.val ∈ P.change.source) (hw : w.val = P.change z.val)
    (hbase : coverPoint ν L'.chart w = coverPoint ν L.chart z) :
    (∀ T : AdjointModel, P.linear z.val T =
      L'.fiberIsometry w (hbase.symm ▸ (L.fiberIsometry z).symm T)) ∧
    (∀ T : AdjointModel, (P.linear z.val).symm T =
      L.fiberIsometry z (hbase ▸ (L'.fiberIsometry w).symm T)) := by
  constructor
  · intro T
    have h := P.actual_transition z w hz hw hbase ((L.fiberIsometry z).symm T)
    rw [LinearIsometryEquiv.apply_symm_apply] at h
    exact h
  · intro T
    let Y := (L'.fiberIsometry w).symm T
    let X : ASDAdjoint.Fiber E (coverPoint ν L.chart z) := hbase ▸ Y
    have hCancel (p q : ASDGeometry.Complement G) (e : p = q)
        (v : ASDAdjoint.Fiber E p) :
        (e.symm ▸ (show ASDAdjoint.Fiber E q from e ▸ v) : ASDAdjoint.Fiber E p) = v := by
      cases e
      rfl
    have hXY : (hbase.symm ▸ X : ASDAdjoint.Fiber E (coverPoint ν L'.chart w)) = Y :=
      hCancel _ _ hbase Y
    apply (P.linear z.val).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    change T = P.linear z.val (L.fiberIsometry z X)
    rw [P.actual_transition z w hz hw hbase X, hXY]
    exact ((L'.fiberIsometry w).apply_symm_apply T).symm

theorem metricNormalChartsSupplyTheActualReducedOrbifoldAtlasGivenTransitions :
∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (ν ell : ℕ) (omega : ℝ) (D : ASDGeometry.MetricData G),
    ASDGeometry.MetricConditions G ν D → (ν : ℝ) * omega = ell →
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
      ∃ family : Completion.Surface d → OrbifoldChart E ν omega,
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
        ((∀ (s t : Completion.Surface d) (z w : Model 4),
          z ∈ ASDGeometry.uniformizingSource G ν (family s).chart →
          w ∈ ASDGeometry.uniformizingSource G ν (family t).chart →
          ASDGeometry.uniformizingMap G ν (family s).chart z =
            ASDGeometry.uniformizingMap G ν (family t).chart w →
          ∃ P : OrbifoldTransition E (family s) (family t),
            z ∈ P.change.source ∧ P.change z = w) →
          ∃ atlas : OrbifoldAtlas E ν omega,
            atlas.charts = family ∧
            ASDReference.AtlasReductionCondition E D red atlas ∧
            (∀ s, (atlas.charts s).chart = D.normalCharts s) ∧
            (∀ s, (atlas.charts s).ell = ell) ∧
            (∀ s, (atlas.charts s).isotropy = I) ∧
            ∀ (W : TopologicalSpace.Opens (Completion.Ambient d))
              (hW : Set.range (Completion.surfaceMap d) ⊆ (W : Set (Completion.Ambient d))),
              ASDReference.AtlasReductionCondition E D
                (trivialNormalReduction.{u} G W hW) atlas) := by
  intro K d G ν ell omega D hD hInt E U₀ hsurf red
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  obtain ⟨q₀⟩ := innerEndPoint G
  obtain ⟨U, F, I, hMatrix, hU, hInverse, hDeck, hRead, hBack, hEnds,
      hSmooth, hSections, hInvDeck, hActual, hAll, hUnique, hRatio,
      _hSeed, hCross, hCharts⟩ :=
    correctedFramesRealizeTheSameOrbifoldIsotropyOnEveryNormalChart.{u}
      G ν ell omega hD.1 hInt q₀
  let family := fun s : Completion.Surface d =>
    Classical.choose (hCharts (D.normalCharts s))
  have hChart (s : Completion.Surface d) : (family s).chart = D.normalCharts s :=
    (Classical.choose_spec (hCharts (D.normalCharts s))).1
  have hCover (s : Completion.Surface d) :
      Completion.surfaceMap d s ∈ (family s).chart.chart.target := by
    rw [hChart s]
    exact hD.2.1.1 s
  have hData := fun s : Completion.Surface d =>
    (Classical.choose_spec (hCharts (D.normalCharts s))).2
  have hRed (W : TopologicalSpace.Opens (Completion.Ambient d))
      (hW : Set.range (Completion.surfaceMap d) ⊆ (W : Set (Completion.Ambient d)))
      (s : Completion.Surface d) :
      let R := trivialNormalReduction.{u} G W hW
      ∀ (z : OffAxisSource (G := G) ν (family s).chart)
        (hq : (coverPoint ν (family s).chart z).val ∈ R.neighborhood)
        (v : E.Fiber (coverPoint ν (family s).chart z)),
        (family s).unitaryFrame z
          (R.projection ⟨(coverPoint ν (family s).chart z).val, hq⟩ v) =
          WithLp.toLp 2 (fun i => if i = 0 then (family s).unitaryFrame z v 0 else 0) := by
    obtain ⟨_hell, _hI, _hUnit, _hAdj, _hInv, _hOff, _hRotate,
      _hFrame, _hInvFrame, _hDet, _hLocal, hReduction⟩ := hData s
    exact (hReduction W hW).2.1
  refine ⟨U, F, I, hMatrix, hU, hInverse, hDeck, hRead, hBack, hEnds,
    hSmooth, hSections, hInvDeck, hActual, hAll, hUnique, hRatio,
    family, hChart, hCover, hData, hRed U₀ hsurf, ?_, ?_⟩
  · intro s t z w hbase a b
    have hUnit (r : Completion.Surface d)
        (x : OffAxisSource (G := G) ν (family r).chart) :
        (family r).unitaryFrame x = (F (coverPoint ν (family r).chart x)).trans
          (U (CompatibleCover.normalPhase (ASDGeometry.normalProjection x.val))) :=
      (hData r).2.2.1 x
    have hAdj (r : Completion.Surface d)
        (x : OffAxisSource (G := G) ν (family r).chart) :
        (family r).fiberIsometry x = adjointConjugation E (coverPoint ν (family r).chart x)
          ((F (coverPoint ν (family r).chart x)).trans
            (U (CompatibleCover.normalPhase (ASDGeometry.normalProjection x.val)))) :=
      (hData r).2.2.2.1 x
    obtain ⟨hFor, hRev, hForAdj, hRevAdj⟩ :=
      hCross (coverPoint ν (family s).chart z) (coverPoint ν (family t).chart w) hbase a b
    have hBoth :
        (∀ T : AdjointModel,
          AdjointFiber.toEnd _ ((family t).fiberIsometry w
            (hbase.symm ▸ ((family s).fiberIsometry z).symm T)) =
            (U (b / a)).conjStarAlgEquiv (AdjointFiber.toEnd _ T)) ∧
        (∀ T : AdjointModel,
          AdjointFiber.toEnd _ ((family s).fiberIsometry z
            (hbase ▸ ((family t).fiberIsometry w).symm T)) =
            (U (b / a)).symm.conjStarAlgEquiv (AdjointFiber.toEnd _ T)) := by
      rw [hAdj s z, hAdj t w, ← hRatio a b]
      exact ⟨hForAdj, hRevAdj⟩
    refine ⟨?_, ?_, hBoth.1, hBoth.2, ?_⟩
    · intro v
      rw [hUnit s z, hUnit t w, ← hRatio a b]
      exact hFor v
    · intro v
      rw [hUnit s z, hUnit t w, ← hRatio a b]
      exact hRev v
    · intro P hz hw T
      obtain ⟨hP, hPinv⟩ :=
        transitionInBothDirections E (family s) (family t) P z w hz hw hbase
      rw [hP T, hPinv T]
      exact ⟨hBoth.1 T, hBoth.2 T⟩
  · intro hOverlap
    let atlas : OrbifoldAtlas E ν omega := {
      charts := family
      covers_surface := hCover
      overlap := hOverlap
    }
    have hAtlas (W : TopologicalSpace.Opens (Completion.Ambient d))
        (hW : Set.range (Completion.surfaceMap d) ⊆ (W : Set (Completion.Ambient d))) :
        ASDReference.AtlasReductionCondition E D
          (trivialNormalReduction.{u} G W hW) atlas :=
      ⟨hChart, hRed W hW⟩
    exact ⟨atlas, rfl, hAtlas U₀ hsurf, hChart, fun s => (hData s).1,
      fun s => (hData s).2.1, hAtlas⟩

end KnotHolonomy.ProofExecution20261113.OriginalMetricNormalChartsSupplyTheActualReducedOrbifoldAtlasGivenTransitions
