import KnotHolonomy.ProofExecution20261113.OriginalNormalPhaseCorrectsTheGlobalFrameOnEveryAdaptedCover
import KnotHolonomy.ProofExecution20261113.OriginalDeckGaugeInducesOneCommonAdjointIsotropy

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
open OriginalNormalPhaseCorrectsTheGlobalFrameOnEveryAdaptedCover
open OriginalDeckGaugeInducesOneCommonAdjointIsotropy
open OriginalNormalPhaseSuppliesTheAdaptedCoverDeckLaws

namespace KnotHolonomy.ProofExecution20261113.OriginalCorrectedFramesRealizeTheSameOrbifoldIsotropyOnEveryNormalChart

universe u

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}

/-- Changing the normal phase at a fixed physical point cancels the entire
outer trivialization. Both maps are retained to read either orientation
of a prospective transition. -/
private theorem changeAtOnePoint (E : FramedSU2Bundle.{u} d G)
    (q : ASDGeometry.Complement G) (F : E.Fiber q ≃ₗᵢ[ℂ] SU2Model)
    (A B : SU2Model ≃ₗᵢ[ℂ] SU2Model) :
    let H := F.trans A
    let J := F.trans B
    let V := A.symm.trans B
    (∀ v : SU2Model, J (H.symm v) = V v) ∧
    (∀ T : AdjointModel,
      AdjointFiber.toEnd _ (adjointConjugation E q J
        ((adjointConjugation E q H).symm T)) =
      V.conjStarAlgEquiv (AdjointFiber.toEnd _ T)) := by
  intro H J V
  have hCancel : H.symm.trans J = V := by
    apply LinearIsometryEquiv.ext
    intro v
    change B (F (F.symm (A.symm v))) = B (A.symm v)
    rw [F.apply_symm_apply]
  constructor
  · intro v
    exact congrArg (fun L : SU2Model ≃ₗᵢ[ℂ] SU2Model => L v) hCancel
  · intro T
    have hRead := congrFun (adjointConjugation_transition_full_value E q H J) T
    change AdjointFiber.toEnd _ (adjointConjugation E q J
      ((adjointConjugation E q H).symm T)) =
      (H.symm.trans J).conjStarAlgEquiv (AdjointFiber.toEnd _ T) at hRead
    rw [hCancel] at hRead
    exact hRead

/-- The two constructions select their unitary actions independently.
Reading them on the actual deck orbit identifies them without transporting
any chart through an equality of choice witnesses. -/
private theorem sameDeckOrbit (ν ell : ℕ)
    (U V : Circle → SU2Model ≃ₗᵢ[ℂ] SU2Model)
    (hU : ∀ (k : ℤ) (v : SU2Model),
      U (deckCircle ν k) v = deckUnitaryAction ν ell k v)
    (hV : ∀ (k : ℤ) (v : SU2Model),
      V (deckCircle ν k) v = deckUnitaryAction ν ell k v) :
    ∀ k : ℤ, U (deckCircle ν k) = V (deckCircle ν k) := by
  intro k
  apply LinearIsometryEquiv.ext
  intro v
  exact (hU k v).trans (hV k v).symm

/-- On the axis the off-axis transport law alone says nothing about the
source. Take the two base laws on the whole uniformizer. -/
private theorem fullDeckLaws (G : Completion.Geometry d)
    (ν ell : ℕ) (hν : 0 < ν) (C : ASDGeometry.AdaptedNormalChart G) :
    (∀ (k : ℤ) (z : Model 4), z ∈ ASDGeometry.uniformizingSource G ν C →
      deckCoordinates ν k z ∈ ASDGeometry.uniformizingSource G ν C) ∧
    (∀ (k : ℤ) (z : Model 4), z ∈ ASDGeometry.uniformizingSource G ν C →
      ASDGeometry.uniformizingMap G ν C (deckCoordinates ν k z) =
        ASDGeometry.uniformizingMap G ν C z) := by
  obtain ⟨_U, _hM, _hU, _hInv, _hLine, _hSmooth, hChart⟩ :=
    normalPhaseSuppliesTheAdaptedCoverDeckLaws ν ell hν
  obtain ⟨_hOpen, _hOff, hSource, hMap, _hRest⟩ := hChart G C
  exact ⟨hSource, hMap⟩

/-- The change between phases depends only on their quotient.  This is
the same choice of U used for the physical unitary frame. -/
private theorem phaseQuotient (ν ell : ℕ) (hν : 0 < ν)
    (U : Circle → SU2Model ≃ₗᵢ[ℂ] SU2Model)
    (hMatrix : ∀ (c : Circle) (v : SU2Model),
      U c v = WithLp.toLp 2 (fun i => ∑ j : Fin 2,
        ((CompatibleCover.deckGauge ell c :
          KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) i j) * v j)) :
    ∀ a b : Circle, (U a).symm.trans (U b) = U (b / a) := by
  obtain ⟨W, hW, _hCoord, _hPreimage, _hOne, hMul, hInv, _hRest⟩ :=
    OriginalInverseDeckGaugeActsUnitarilyOnTheActualModel.inverseDeckGaugeActsUnitarilyOnTheActualModel
      ν ell hν
  have hUW : U = W := by
    funext c
    apply LinearIsometryEquiv.ext
    intro v
    exact (hMatrix c v).trans (hW c v).symm
  intro a b
  rw [hUW, div_eq_mul_inv, hMul, hInv]

theorem correctedFramesRealizeTheSameOrbifoldIsotropyOnEveryNormalChart :
∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (ν ell : ℕ) (omega : ℝ), 0 < ν → (ν : ℝ) * omega = ell →
    ∀ q₀ : ASDGeometry.Complement G,
    let E := trivialFramedBundle.{u} G
    letI := G.ambientCharts
    letI := G.ambientManifold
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
      (∀ k : ℤ, I k = (adjointConjugation E q₀ (F q₀)).symm.trans
        (adjointConjugation E q₀ ((F q₀).trans (U (deckCircle ν k))))) ∧
      (∀ (q w : ASDGeometry.Complement G) (hbase : w = q) (a b : Circle),
        let H := (F q).trans (U a)
        let J := (F w).trans (U b)
        let V := (U a).symm.trans (U b)
        (∀ v : SU2Model, J (hbase.symm ▸ H.symm v) = V v) ∧
        (∀ v : SU2Model, H (hbase ▸ J.symm v) = V.symm v) ∧
        (∀ T : AdjointModel,
          AdjointFiber.toEnd _ (adjointConjugation E w J
            (hbase.symm ▸ (adjointConjugation E q H).symm T)) =
          V.conjStarAlgEquiv (AdjointFiber.toEnd _ T)) ∧
        (∀ T : AdjointModel,
          AdjointFiber.toEnd _ (adjointConjugation E q H
            (hbase ▸ (adjointConjugation E w J).symm T)) =
          V.symm.conjStarAlgEquiv (AdjointFiber.toEnd _ T))) ∧
      ∀ C : ASDGeometry.AdaptedNormalChart G,
        ∃ L : OrbifoldChart E ν omega, L.chart = C ∧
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
                  L.unitaryFrame z v)) := by
  intro K d G ν ell omega hν hInt q₀ E
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  obtain ⟨U, F, hMatrix, hU, hInverse, hDeck, hRead, hBack, hEnds,
      hSmooth, hSections, hLocal⟩ :=
    normalPhaseCorrectsTheGlobalFrameOnEveryAdaptedCover.{u} G ν ell hν
  obtain ⟨V, I, _hMatrixV, hDeckV, hInverseV, hSeed, hActual, hZero, hAdd,
      hOrder, hAll, _hSame, _hTransport, _hPoint, hLift, hUnique⟩ :=
    deckGaugeInducesOneCommonAdjointIsotropy E ν ell hν q₀ (F q₀)
  have hOrbit := sameDeckOrbit ν ell U V hDeck hDeckV
  refine ⟨U, F, I, hMatrix, hU, hInverse, hDeck, hRead, hBack, hEnds,
    hSmooth, hSections, ?_, hActual, ?_, hUnique,
    phaseQuotient ν ell hν U hMatrix, ?_, ?_, ?_⟩
  · intro k v
    rw [hOrbit k]
    exact hInverseV k v
  · intro k q H
    rw [hOrbit k]
    exact hAll k q H
  · intro k
    rw [hOrbit k]
    exact hSeed k
  · intro q w hbase a b
    subst w
    obtain ⟨hAB, hAdjAB⟩ := changeAtOnePoint E q (F q) (U a) (U b)
    obtain ⟨hBA, hAdjBA⟩ := changeAtOnePoint E q (F q) (U b) (U a)
    exact ⟨hAB, hBA, hAdjAB, hAdjBA⟩
  · intro C
    let θ := fun z : OffAxisSource (G := G) ν C =>
      CompatibleCover.normalPhase (ASDGeometry.normalProjection z.val)
    let frame := fun z : OffAxisSource (G := G) ν C =>
      (F (coverPoint ν C z)).trans (U (θ z))
    let adj := fun z : OffAxisSource (G := G) ν C =>
      adjointConjugation E (coverPoint ν C z) (frame z)
    obtain ⟨hOpen, hOff, hOffDeck, hRotate, hFrame, hInvFrame,
      hDet, hLocalSmooth, hRed⟩ := hLocal C
    obtain ⟨_hBaseSmooth, hInvSmooth, hEvalSmooth, _hEvalInv⟩ := hLocalSmooth hOff
    obtain ⟨hSource, hMap⟩ := fullDeckLaws G ν ell hν C
    have hConj (z : OffAxisSource (G := G) ν C)
        (T : ASDAdjoint.Fiber E (coverPoint ν C z)) :
        AdjointFiber.toEnd _ (adj z T) =
          conjugateInFrame E (coverPoint ν C z) (frame z) T :=
      congrFun (adjointConjugation_full_value E (coverPoint ν C z) (frame z)) T
    have hConjInv (z : OffAxisSource (G := G) ν C) (T : AdjointModel) :
        AdjointFiber.toEnd _ ((adj z).symm T) =
          (frame z).symm.conjStarAlgEquiv (AdjointFiber.toEnd _ T) :=
      congrFun (adjointConjugation_symm_full_value E (coverPoint ν C z) (frame z)) T
    let L : OrbifoldChart E ν omega := {
      chart := C
      positive_order := hν
      uniformizing_open := hOpen
      ell := ell
      original_cover_integrality := hInt
      offAxis_open := hOff
      fiberIsometry := adj
      unitaryFrame := frame
      frame_inverse_smooth := hInvSmooth
      frame_evaluation_smooth := hEvalSmooth
      frame_conjugation := hConj
      isotropy := I
      isotropy_actual := hActual
      isotropy_zero := hZero
      isotropy_add := hAdd
      isotropy_order := hOrder
      deck_source := hSource
      deck_base := hMap
      deck_fibers := hLift C frame hFrame
    }
    exact ⟨L, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, hConjInv, hOffDeck,
      hRotate, hFrame, hInvFrame, hDet, hLocalSmooth, hRed⟩

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (ν ell : ℕ) (omega : ℝ), 0 < ν → (ν : ℝ) * omega = ell →
    ∀ q₀ : ASDGeometry.Complement G,
    let E := trivialFramedBundle.{u} G
    letI := G.ambientCharts
    letI := G.ambientManifold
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
      (∀ k : ℤ, I k = (adjointConjugation E q₀ (F q₀)).symm.trans
        (adjointConjugation E q₀ ((F q₀).trans (U (deckCircle ν k))))) ∧
      (∀ (q w : ASDGeometry.Complement G) (hbase : w = q) (a b : Circle),
        let H := (F q).trans (U a)
        let J := (F w).trans (U b)
        let V := (U a).symm.trans (U b)
        (∀ v : SU2Model, J (hbase.symm ▸ H.symm v) = V v) ∧
        (∀ v : SU2Model, H (hbase ▸ J.symm v) = V.symm v) ∧
        (∀ T : AdjointModel,
          AdjointFiber.toEnd _ (adjointConjugation E w J
            (hbase.symm ▸ (adjointConjugation E q H).symm T)) =
          V.conjStarAlgEquiv (AdjointFiber.toEnd _ T)) ∧
        (∀ T : AdjointModel,
          AdjointFiber.toEnd _ (adjointConjugation E q H
            (hbase ▸ (adjointConjugation E w J).symm T)) =
          V.symm.conjStarAlgEquiv (AdjointFiber.toEnd _ T))) ∧
      ∀ C : ASDGeometry.AdaptedNormalChart G,
        ∃ L : OrbifoldChart E ν omega, L.chart = C ∧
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
                  L.unitaryFrame z v)) := correctedFramesRealizeTheSameOrbifoldIsotropyOnEveryNormalChart.{u}

end KnotHolonomy.ProofExecution20261113.OriginalCorrectedFramesRealizeTheSameOrbifoldIsotropyOnEveryNormalChart
