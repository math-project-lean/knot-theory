import KnotHolonomy.ProofExecution20261113.OriginalInverseDeckGaugeActsUnitarilyOnTheActualModel
import KnotHolonomy.ProofExecution20261113.AdjointUnitaryConjugation

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 19000
set_option maxHeartbeats 42000000
set_option synthInstance.maxHeartbeats 1200000

open Set Function Filter Bundle Manifold
open scoped _root_.Topology Bundle Manifold ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.SingularAnalysis
open ASDAdjoint

open AdjointUnitaryConjugation
open OriginalInverseDeckGaugeActsUnitarilyOnTheActualModel

namespace KnotHolonomy.ProofExecution20261113.OriginalDeckGaugeInducesOneCommonAdjointIsotropy

universe u

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}

/-- The endomorphisms determine the elements even with the Frobenius norm
and the traceless skew-adjoint submodule used in the physical model. -/
private theorem modelExt (A B : AdjointModel)
    (h : ∀ v : SU2Model, AdjointFiber.toEnd _ A v = AdjointFiber.toEnd _ B v) :
    A = B := by
  apply Subtype.ext
  change AdjointFiber.toEnd SU2Model A = AdjointFiber.toEnd SU2Model B
  exact ContinuousLinearMap.ext h

/-- The transition theorem applies to two frames in the *same* physical
fiber. Composing the second frame with the inverse of the first cancels
the arbitrary choice of point and frame. -/
private theorem transitionRead (E : FramedSU2Bundle.{u} d G)
    (q : ASDGeometry.Complement G) (F : E.Fiber q ≃ₗᵢ[ℂ] SU2Model)
    (D : SU2Model ≃ₗᵢ[ℂ] SU2Model) (T : AdjointModel) (v : SU2Model) :
    AdjointFiber.toEnd SU2Model
      (((adjointConjugation E q F).symm.trans
        (adjointConjugation E q (F.trans D))) T) v =
      D (AdjointFiber.toEnd SU2Model T (D.symm v)) := by
  have hCancel : F.symm.trans (F.trans D) = D := by
    apply LinearIsometryEquiv.ext
    intro x
    change D (F (F.symm x)) = D x
    rw [F.apply_symm_apply]
  have hTransition := congrFun
    (adjointConjugation_transition_full_value E q F (F.trans D)) T
  change AdjointFiber.toEnd SU2Model
    (adjointConjugation E q (F.trans D) ((adjointConjugation E q F).symm T)) =
    (F.symm.trans (F.trans D)).conjStarAlgEquiv (AdjointFiber.toEnd SU2Model T)
    at hTransition
  rw [hCancel] at hTransition
  rw [LinearIsometryEquiv.trans_apply, hTransition]
  rfl

/-- Verify the group law at the level of actual endomorphisms. The
inverse of the composite occurs in the opposite order on the argument. -/
private theorem transportedLaws
    (ν : ℕ) (D : ℤ → SU2Model ≃ₗᵢ[ℂ] SU2Model)
    (I : ℤ → AdjointModel ≃ₗᵢ[ℝ] AdjointModel)
    (hZero : D 0 = LinearIsometryEquiv.refl ℂ SU2Model)
    (hAdd : ∀ k l : ℤ, D (k+l) = (D l).trans (D k))
    (hOrder : D (ν : ℤ) = LinearIsometryEquiv.refl ℂ SU2Model)
    (hRead : ∀ (k : ℤ) (T : AdjointModel) (v : SU2Model),
      AdjointFiber.toEnd _ (I k T) v = D k (AdjointFiber.toEnd _ T ((D k).symm v))) :
    I 0 = LinearIsometryEquiv.refl ℝ AdjointModel ∧
    (∀ (k l : ℤ) (T : AdjointModel), I (k+l) T = I k (I l T)) ∧
    (∀ T : AdjointModel, I (ν : ℤ) T = T) := by
  have hIdentity : ∀ k : ℤ, D k = LinearIsometryEquiv.refl ℂ SU2Model →
      ∀ T : AdjointModel, I k T = T := by
    intro k hk T
    apply modelExt
    intro v
    rw [hRead, hk]
    rfl
  refine ⟨LinearIsometryEquiv.ext (hIdentity 0 hZero), ?_, hIdentity _ hOrder⟩
  intro k l T
  apply modelExt
  intro v
  rw [hRead (k+l), hRead k, hRead l, hAdd]
  rfl

/-- Equality of bases only transports the physical fiber. The deck
character acts after evaluating the original frame, on the fixed model. -/
private theorem transportedFrames
    (E : FramedSU2Bundle.{u} d G) (ν ell : ℕ)
    (D : ℤ → SU2Model ≃ₗᵢ[ℂ] SU2Model)
    (I : ℤ → AdjointModel ≃ₗᵢ[ℝ] AdjointModel)
    (hD : ∀ (k : ℤ) (v : SU2Model), D k v = deckUnitaryAction ν ell k v)
    (hRead : ∀ (k : ℤ) (T : AdjointModel) (v : SU2Model),
      AdjointFiber.toEnd _ (I k T) v = D k (AdjointFiber.toEnd _ T ((D k).symm v))) :
    (∀ (k : ℤ) (q : ASDGeometry.Complement G)
      (F : E.Fiber q ≃ₗᵢ[ℂ] SU2Model),
      I k = (adjointConjugation E q F).symm.trans
        (adjointConjugation E q (F.trans (D k)))) ∧
    (∀ (k : ℤ) (q : ASDGeometry.Complement G)
      (F : E.Fiber q ≃ₗᵢ[ℂ] SU2Model) (T : ASDAdjoint.Fiber E q),
      adjointConjugation E q (F.trans (D k)) T =
        I k (adjointConjugation E q F T)) ∧
    (∀ (k : ℤ) (q w : ASDGeometry.Complement G) (hbase : w = q)
      (F : E.Fiber q ≃ₗᵢ[ℂ] SU2Model) (H : E.Fiber w ≃ₗᵢ[ℂ] SU2Model),
      H = (hbase.symm ▸ (F.trans (D k))) →
      ∀ T : ASDAdjoint.Fiber E q,
        adjointConjugation E w H (hbase.symm ▸ T) =
          I k (adjointConjugation E q F T)) ∧
    (∀ (k : ℤ) (q w : ASDGeometry.Complement G) (hbase : w = q)
      (F : E.Fiber q ≃ₗᵢ[ℂ] SU2Model) (H : E.Fiber w ≃ₗᵢ[ℂ] SU2Model),
      (∀ v : E.Fiber q, H (hbase.symm ▸ v) = deckUnitaryAction ν ell k (F v)) →
      ∀ T : ASDAdjoint.Fiber E q,
        adjointConjugation E w H (hbase.symm ▸ T) =
          I k (adjointConjugation E q F T)) := by
  have hAll : ∀ (k : ℤ) (q : ASDGeometry.Complement G)
      (F : E.Fiber q ≃ₗᵢ[ℂ] SU2Model),
      I k = (adjointConjugation E q F).symm.trans
        (adjointConjugation E q (F.trans (D k))) := by
    intro k q F
    apply LinearIsometryEquiv.ext
    intro T
    apply modelExt
    intro v
    exact (hRead k T v).trans (transitionRead E q F (D k) T v).symm
  have hSame : ∀ (k : ℤ) (q : ASDGeometry.Complement G)
      (F : E.Fiber q ≃ₗᵢ[ℂ] SU2Model) (T : ASDAdjoint.Fiber E q),
      adjointConjugation E q (F.trans (D k)) T =
        I k (adjointConjugation E q F T) := by
    intro k q F T
    rw [hAll k q F, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.symm_apply_apply]
  refine ⟨hAll, hSame, ?_, ?_⟩
  · intro k q w hbase F H hH T
    subst w
    change H = F.trans (D k) at hH
    subst H
    exact hSame k q F T
  · intro k q w hbase F H hH T
    subst w
    have hFrame : H = F.trans (D k) := by
      apply LinearIsometryEquiv.ext
      intro v
      exact (hH v).trans (hD k (F v)).symm
    rw [hFrame]
    exact hSame k q F T

theorem deckGaugeInducesOneCommonAdjointIsotropy :
∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (ν ell : ℕ), 0 < ν →
    ∀ (q₀ : ASDGeometry.Complement G) (F₀ : E.Fiber q₀ ≃ₗᵢ[ℂ] SU2Model),
    ∃ (U : Circle → SU2Model ≃ₗᵢ[ℂ] SU2Model)
      (isotropy : ℤ → AdjointModel ≃ₗᵢ[ℝ] AdjointModel),
      (∀ (c : Circle) (v : SU2Model),
        U c v = WithLp.toLp 2 (fun i => ∑ j : Fin 2,
          ((CompatibleCover.deckGauge ell c :
            KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) i j) * v j)) ∧
      (∀ (k : ℤ) (v : SU2Model),
        U (deckCircle ν k) v = deckUnitaryAction ν ell k v) ∧
      (∀ (k : ℤ) (v : SU2Model),
        (U (deckCircle ν k)).symm v = deckUnitaryAction ν ell (-k) v) ∧
      (∀ k : ℤ, isotropy k = (adjointConjugation E q₀ F₀).symm.trans
        (adjointConjugation E q₀ (F₀.trans (U (deckCircle ν k))))) ∧
      (∀ (k : ℤ) (T : AdjointModel) (v : SU2Model),
        AdjointFiber.toEnd _ (isotropy k T) v =
          deckUnitaryAction ν ell k
            (AdjointFiber.toEnd _ T (deckUnitaryAction ν ell (-k) v))) ∧
      isotropy 0 = LinearIsometryEquiv.refl ℝ AdjointModel ∧
      (∀ (k l : ℤ) (T : AdjointModel),
        isotropy (k+l) T = isotropy k (isotropy l T)) ∧
      (∀ T : AdjointModel, isotropy (ν : ℤ) T = T) ∧
      (∀ (k : ℤ) (q : ASDGeometry.Complement G)
        (F : E.Fiber q ≃ₗᵢ[ℂ] SU2Model),
        isotropy k = (adjointConjugation E q F).symm.trans
          (adjointConjugation E q (F.trans (U (deckCircle ν k))))) ∧
      (∀ (k : ℤ) (q : ASDGeometry.Complement G)
        (F : E.Fiber q ≃ₗᵢ[ℂ] SU2Model) (T : ASDAdjoint.Fiber E q),
        adjointConjugation E q (F.trans (U (deckCircle ν k))) T =
          isotropy k (adjointConjugation E q F T)) ∧
      (∀ (k : ℤ) (q w : ASDGeometry.Complement G) (hbase : w = q)
        (F : E.Fiber q ≃ₗᵢ[ℂ] SU2Model) (H : E.Fiber w ≃ₗᵢ[ℂ] SU2Model),
        H = (hbase.symm ▸ (F.trans (U (deckCircle ν k)))) →
        ∀ T : ASDAdjoint.Fiber E q,
          adjointConjugation E w H (hbase.symm ▸ T) =
            isotropy k (adjointConjugation E q F T)) ∧
      (∀ (k : ℤ) (q w : ASDGeometry.Complement G) (hbase : w = q)
        (F : E.Fiber q ≃ₗᵢ[ℂ] SU2Model) (H : E.Fiber w ≃ₗᵢ[ℂ] SU2Model),
        (∀ v : E.Fiber q, H (hbase.symm ▸ v) = deckUnitaryAction ν ell k (F v)) →
        ∀ T : ASDAdjoint.Fiber E q,
          adjointConjugation E w H (hbase.symm ▸ T) =
            isotropy k (adjointConjugation E q F T)) ∧
      (∀ (C : ASDGeometry.AdaptedNormalChart G)
        (frame : ∀ z : OffAxisSource (G := G) ν C,
          E.Fiber (coverPoint ν C z) ≃ₗᵢ[ℂ] SU2Model),
        (∀ (k : ℤ) (z w : OffAxisSource (G := G) ν C),
          w.val = deckCoordinates ν k z.val →
          ∀ (hbase : coverPoint ν C w = coverPoint ν C z)
            (v : E.Fiber (coverPoint ν C z)),
            frame w (hbase.symm ▸ v) = deckUnitaryAction ν ell k (frame z v)) →
        ∀ (k : ℤ) (z w : OffAxisSource (G := G) ν C),
          w.val = deckCoordinates ν k z.val →
          ∀ (hbase : coverPoint ν C w = coverPoint ν C z)
            (T : ASDAdjoint.Fiber E (coverPoint ν C z)),
            adjointConjugation E (coverPoint ν C w) (frame w) (hbase.symm ▸ T) =
              isotropy k (adjointConjugation E (coverPoint ν C z) (frame z) T)) ∧
      (∀ (I : ℤ → AdjointModel ≃ₗᵢ[ℝ] AdjointModel),
        (∀ (k : ℤ) (T : AdjointModel) (v : SU2Model),
          AdjointFiber.toEnd _ (I k T) v =
            deckUnitaryAction ν ell k
              (AdjointFiber.toEnd _ T (deckUnitaryAction ν ell (-k) v))) →
        I = isotropy) := by
  intro K d G E ν ell hν q₀ F₀
  obtain ⟨U, hMatrix, _hCoord, _hPreimage, _hOne, _hMul, _hInv, _hSq, _hPow,
    hD, hBack, hZero, hAdd, _hNeg, hOrder, _hPeriod, _hIterate⟩ :=
    inverseDeckGaugeActsUnitarilyOnTheActualModel ν ell hν
  let D : ℤ → SU2Model ≃ₗᵢ[ℂ] SU2Model := fun k => U (deckCircle ν k)
  let I : ℤ → AdjointModel ≃ₗᵢ[ℝ] AdjointModel := fun k =>
    (adjointConjugation E q₀ F₀).symm.trans
      (adjointConjugation E q₀ (F₀.trans (D k)))
  have hRead : ∀ (k : ℤ) (T : AdjointModel) (v : SU2Model),
      AdjointFiber.toEnd _ (I k T) v = D k (AdjointFiber.toEnd _ T ((D k).symm v)) :=
    fun k T v => transitionRead E q₀ F₀ (D k) T v
  have hActual : ∀ (k : ℤ) (T : AdjointModel) (v : SU2Model),
      AdjointFiber.toEnd _ (I k T) v =
        deckUnitaryAction ν ell k
          (AdjointFiber.toEnd _ T (deckUnitaryAction ν ell (-k) v)) := by
    intro k T v
    rw [hRead]
    change U (deckCircle ν k)
      (AdjointFiber.toEnd _ T ((U (deckCircle ν k)).symm v)) = _
    rw [hBack, hD]
  obtain ⟨hz, ha, ho⟩ := transportedLaws ν D I hZero hAdd hOrder hRead
  obtain ⟨hAll, hSame, hTransport, hPoint⟩ :=
    transportedFrames E ν ell D I hD hRead
  refine ⟨U, I, hMatrix, hD, hBack, fun _ => rfl, hActual, hz, ha, ho,
    hAll, hSame, hTransport, hPoint, ?_, ?_⟩
  · intro C frame hframe k z w hw hbase T
    exact hPoint k (coverPoint ν C z) (coverPoint ν C w) hbase
      (frame z) (frame w) (hframe k z w hw hbase) T
  · intro J hJ
    funext k
    apply LinearIsometryEquiv.ext
    intro T
    apply modelExt
    intro v
    exact (hJ k T v).trans (hActual k T v).symm

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (ν ell : ℕ), 0 < ν →
    ∀ (q₀ : ASDGeometry.Complement G) (F₀ : E.Fiber q₀ ≃ₗᵢ[ℂ] SU2Model),
    ∃ (U : Circle → SU2Model ≃ₗᵢ[ℂ] SU2Model)
      (isotropy : ℤ → AdjointModel ≃ₗᵢ[ℝ] AdjointModel),
      (∀ (c : Circle) (v : SU2Model),
        U c v = WithLp.toLp 2 (fun i => ∑ j : Fin 2,
          ((CompatibleCover.deckGauge ell c :
            KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) i j) * v j)) ∧
      (∀ (k : ℤ) (v : SU2Model),
        U (deckCircle ν k) v = deckUnitaryAction ν ell k v) ∧
      (∀ (k : ℤ) (v : SU2Model),
        (U (deckCircle ν k)).symm v = deckUnitaryAction ν ell (-k) v) ∧
      (∀ k : ℤ, isotropy k = (adjointConjugation E q₀ F₀).symm.trans
        (adjointConjugation E q₀ (F₀.trans (U (deckCircle ν k))))) ∧
      (∀ (k : ℤ) (T : AdjointModel) (v : SU2Model),
        AdjointFiber.toEnd _ (isotropy k T) v =
          deckUnitaryAction ν ell k
            (AdjointFiber.toEnd _ T (deckUnitaryAction ν ell (-k) v))) ∧
      isotropy 0 = LinearIsometryEquiv.refl ℝ AdjointModel ∧
      (∀ (k l : ℤ) (T : AdjointModel),
        isotropy (k+l) T = isotropy k (isotropy l T)) ∧
      (∀ T : AdjointModel, isotropy (ν : ℤ) T = T) ∧
      (∀ (k : ℤ) (q : ASDGeometry.Complement G)
        (F : E.Fiber q ≃ₗᵢ[ℂ] SU2Model),
        isotropy k = (adjointConjugation E q F).symm.trans
          (adjointConjugation E q (F.trans (U (deckCircle ν k))))) ∧
      (∀ (k : ℤ) (q : ASDGeometry.Complement G)
        (F : E.Fiber q ≃ₗᵢ[ℂ] SU2Model) (T : ASDAdjoint.Fiber E q),
        adjointConjugation E q (F.trans (U (deckCircle ν k))) T =
          isotropy k (adjointConjugation E q F T)) ∧
      (∀ (k : ℤ) (q w : ASDGeometry.Complement G) (hbase : w = q)
        (F : E.Fiber q ≃ₗᵢ[ℂ] SU2Model) (H : E.Fiber w ≃ₗᵢ[ℂ] SU2Model),
        H = (hbase.symm ▸ (F.trans (U (deckCircle ν k)))) →
        ∀ T : ASDAdjoint.Fiber E q,
          adjointConjugation E w H (hbase.symm ▸ T) =
            isotropy k (adjointConjugation E q F T)) ∧
      (∀ (k : ℤ) (q w : ASDGeometry.Complement G) (hbase : w = q)
        (F : E.Fiber q ≃ₗᵢ[ℂ] SU2Model) (H : E.Fiber w ≃ₗᵢ[ℂ] SU2Model),
        (∀ v : E.Fiber q, H (hbase.symm ▸ v) = deckUnitaryAction ν ell k (F v)) →
        ∀ T : ASDAdjoint.Fiber E q,
          adjointConjugation E w H (hbase.symm ▸ T) =
            isotropy k (adjointConjugation E q F T)) ∧
      (∀ (C : ASDGeometry.AdaptedNormalChart G)
        (frame : ∀ z : OffAxisSource (G := G) ν C,
          E.Fiber (coverPoint ν C z) ≃ₗᵢ[ℂ] SU2Model),
        (∀ (k : ℤ) (z w : OffAxisSource (G := G) ν C),
          w.val = deckCoordinates ν k z.val →
          ∀ (hbase : coverPoint ν C w = coverPoint ν C z)
            (v : E.Fiber (coverPoint ν C z)),
            frame w (hbase.symm ▸ v) = deckUnitaryAction ν ell k (frame z v)) →
        ∀ (k : ℤ) (z w : OffAxisSource (G := G) ν C),
          w.val = deckCoordinates ν k z.val →
          ∀ (hbase : coverPoint ν C w = coverPoint ν C z)
            (T : ASDAdjoint.Fiber E (coverPoint ν C z)),
            adjointConjugation E (coverPoint ν C w) (frame w) (hbase.symm ▸ T) =
              isotropy k (adjointConjugation E (coverPoint ν C z) (frame z) T)) ∧
      (∀ (I : ℤ → AdjointModel ≃ₗᵢ[ℝ] AdjointModel),
        (∀ (k : ℤ) (T : AdjointModel) (v : SU2Model),
          AdjointFiber.toEnd _ (I k T) v =
            deckUnitaryAction ν ell k
              (AdjointFiber.toEnd _ T (deckUnitaryAction ν ell (-k) v))) →
        I = isotropy) := deckGaugeInducesOneCommonAdjointIsotropy.{u}

end KnotHolonomy.ProofExecution20261113.OriginalDeckGaugeInducesOneCommonAdjointIsotropy
