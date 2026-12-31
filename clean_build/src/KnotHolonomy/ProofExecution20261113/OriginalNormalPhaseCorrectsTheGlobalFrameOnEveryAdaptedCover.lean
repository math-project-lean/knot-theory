import KnotHolonomy.ProofExecution20261113.OriginalTrivialOuterCoordinatesGiveAGlobalSmoothUnitaryFrame
import KnotHolonomy.ProofExecution20261113.OriginalNormalPhaseSuppliesTheAdaptedCoverDeckLaws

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
open OriginalTrivialOuterCoordinatesGiveAGlobalSmoothUnitaryFrame
open OriginalNormalPhaseSuppliesTheAdaptedCoverDeckLaws

namespace KnotHolonomy.ProofExecution20261113.OriginalNormalPhaseCorrectsTheGlobalFrameOnEveryAdaptedCover

universe u

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}

/-- Smoothness of a change of frame over a moving base map.  The first
component of the graph is the map to the complement and the second
component is evaluated with the inverse of the phase correction. -/
private theorem smoothCorrection (E : FramedSU2Bundle.{u} d G)
    (F : ∀ q : ASDGeometry.Complement G, E.Fiber q ≃ₗᵢ[ℂ] SU2Model)
    (O : TopologicalSpace.Opens (Model 4))
    (q : O → ASDGeometry.Complement G)
    (A : O → SU2Model ≃ₗᵢ[ℂ] SU2Model) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiff ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun p : ASDGeometry.Complement G × SU2Model =>
        (⟨p.1, (F p.1).symm p.2⟩ : TotalSpace SU2Model E.Fiber)) →
    (∀ s : OriginalSection E, SmoothOriginalSection E s ↔
      ContMDiff (𝓡 4) 𝓘(ℝ, SU2Model) ∞ (fun x => F x (s x))) →
    ContMDiff 𝓘(ℝ, Model 4) (𝓡 4) ∞ q →
    ContMDiff ((𝓘(ℝ, Model 4)).prod 𝓘(ℝ, SU2Model))
      ((𝓘(ℝ, Model 4)).prod 𝓘(ℝ, SU2Model)) ∞
      (fun p : O × SU2Model => (p.1, (A p.1).symm p.2)) →
    (∀ f : O → SU2Model, ContMDiff 𝓘(ℝ, Model 4) 𝓘(ℝ, SU2Model) ∞ f →
      ContMDiff 𝓘(ℝ, Model 4) 𝓘(ℝ, SU2Model) ∞ (fun z => A z (f z))) →
    let frame := fun z : O => (F (q z)).trans (A z)
    ContMDiff ((𝓘(ℝ, Model 4)).prod 𝓘(ℝ, SU2Model))
      ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun p : O × SU2Model =>
        (⟨q p.1, (frame p.1).symm p.2⟩ : TotalSpace SU2Model E.Fiber)) ∧
    (∀ s : OriginalSection E, SmoothOriginalSection E s →
      ContMDiff 𝓘(ℝ, Model 4) 𝓘(ℝ, SU2Model) ∞
        (fun z : O => frame z (s (q z)))) ∧
    (∀ f : O → SU2Model, ContMDiff 𝓘(ℝ, Model 4) 𝓘(ℝ, SU2Model) ∞ f →
      ContMDiff 𝓘(ℝ, Model 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun z : O => (⟨q z, (frame z).symm (f z)⟩ : TotalSpace SU2Model E.Fiber))) := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro hInverse hSection hq hBack hEval frame
  have hFst : ContMDiff ((𝓘(ℝ, Model 4)).prod 𝓘(ℝ, SU2Model))
      𝓘(ℝ, Model 4) ∞ (Prod.fst : O × SU2Model → O) :=
    contMDiff_fst
  have hPair : ContMDiff ((𝓘(ℝ, Model 4)).prod 𝓘(ℝ, SU2Model))
      ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun p : O × SU2Model => (q p.1, (A p.1).symm p.2)) :=
    (hq.comp hFst).prodMk hBack.snd
  have hTotal : ContMDiff ((𝓘(ℝ, Model 4)).prod 𝓘(ℝ, SU2Model))
      ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun p : O × SU2Model =>
        (⟨q p.1, (frame p.1).symm p.2⟩ : TotalSpace SU2Model E.Fiber)) :=
    hInverse.comp hPair
  refine ⟨hTotal, ?_, ?_⟩
  · intro s hs
    have hRead : ContMDiff 𝓘(ℝ, Model 4) 𝓘(ℝ, SU2Model) ∞
        (fun z => F (q z) (s (q z))) :=
      ((hSection s).mp hs).comp hq
    exact hEval _ hRead
  · intro f hf
    have hId : ContMDiff 𝓘(ℝ, Model 4) 𝓘(ℝ, Model 4) ∞ (id : O → O) := contMDiff_id
    exact hTotal.comp (hId.prodMk hf)

/-- Eliminate equality of the base points only after isolating them
from the chart coordinates.  This accounts for the dependent transport
of a physical vector and for the reverse transport of its coordinates. -/
private theorem transportedCorrection (E : FramedSU2Bundle.{u} d G)
    (F : ∀ q : ASDGeometry.Complement G, E.Fiber q ≃ₗᵢ[ℂ] SU2Model)
    (ν ell : ℕ) (k : ℤ) (q w : ASDGeometry.Complement G)
    (A B : SU2Model ≃ₗᵢ[ℂ] SU2Model)
    (hAB : ∀ v : SU2Model, B v = deckUnitaryAction ν ell k (A v))
    (hBA : ∀ v : SU2Model, B.symm v = A.symm (deckUnitaryAction ν ell (-k) v)) :
    (∀ (hbase : w = q) (v : E.Fiber q),
      ((F w).trans B) (hbase.symm ▸ v) =
        deckUnitaryAction ν ell k (((F q).trans A) v)) ∧
    (∀ (hbase : w = q) (v : SU2Model),
      ((F w).trans B).symm v =
        (hbase.symm ▸ ((F q).trans A).symm (deckUnitaryAction ν ell (-k) v))) := by
  constructor
  · intro hbase v
    subst w
    exact hAB (F q v)
  · intro hbase v
    subst w
    exact congrArg (fun y => (F q).symm y) (hBA v)

/-- Inverse phases have determinant one with the original sign convention.
Both entries are tracked on the circle before coercing to the complex field. -/
private theorem inverseArea (A : SU2Model ≃ₗᵢ[ℂ] SU2Model) (a : Circle)
    (h : ∀ v : SU2Model, A.symm v 0 = (a : ℂ) * v 0 ∧
      A.symm v 1 = ((a⁻¹ : Circle) : ℂ) * v 1)
    (v w : SU2Model) :
    A.symm v 0 * A.symm w 1 - A.symm v 1 * A.symm w 0 =
      v 0 * w 1 - v 1 * w 0 := by
  have ha : (a : ℂ) * ((a⁻¹ : Circle) : ℂ) = 1 := by
    rw [← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
  have hb : ((a⁻¹ : Circle) : ℂ) * (a : ℂ) = 1 := by
    rw [mul_comm, ha]
  rw [(h v).1, (h v).2, (h w).1, (h w).2,
    mul_mul_mul_comm (a : ℂ) (v 0), mul_mul_mul_comm ((a⁻¹ : Circle) : ℂ) (v 1),
    ha, hb, one_mul, one_mul]

/-- The first line is fixed under each phase, in the precise form used by
the reference condition.  The same computation works in every fiber. -/
private theorem firstLineCorrection (E : FramedSU2Bundle.{u} d G)
    (q : ASDGeometry.Complement G) (F : E.Fiber q ≃ₗᵢ[ℂ] SU2Model)
    (A : SU2Model ≃ₗᵢ[ℂ] SU2Model)
    (hLine : ∀ v : SU2Model,
      A (WithLp.toLp 2 ![v 0, 0]) = WithLp.toLp 2 ![A v 0, 0])
    (P : E.Fiber q →L[ℂ] E.Fiber q)
    (hP : ∀ v : E.Fiber q, F (P v) =
      WithLp.toLp 2 (fun i => if i = 0 then F v 0 else 0)) :
    (∀ v : E.Fiber q, (F.trans A) (P v) =
      WithLp.toLp 2 (fun i => if i = 0 then (F.trans A) v 0 else 0)) ∧
    (∀ v : SU2Model, P ((F.trans A).symm v) =
      (F.trans A).symm (WithLp.toLp 2 (fun i => if i = 0 then v 0 else 0))) := by
  have hAxis (v : SU2Model) :
      (WithLp.toLp 2 (fun i => if i = 0 then v 0 else 0) : SU2Model) =
        WithLp.toLp 2 ![v 0, 0] := by
    apply WithLp.ofLp_injective 2
    funext i
    fin_cases i <;> rfl
  have hRead (v : E.Fiber q) : (F.trans A) (P v) =
      WithLp.toLp 2 (fun i => if i = 0 then (F.trans A) v 0 else 0) := by
    change A (F (P v)) = WithLp.toLp 2 (fun i => if i = 0 then A (F v) 0 else 0)
    rw [hP, hAxis (F v), hAxis (A (F v)), hLine]
  refine ⟨hRead, ?_⟩
  intro v
  apply (F.trans A).injective
  rw [hRead, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]

/-- All charts use the physical outer coordinates and the very same
circle representation.  The deck law is stated on transported vectors,
so it can be applied before any adjoint atlas has been constructed. -/
theorem normalPhaseCorrectsTheGlobalFrameOnEveryAdaptedCover :
∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (ν ell : ℕ), 0 < ν →
    let E := trivialFramedBundle.{u} G
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∃ (U : Circle → SU2Model ≃ₗᵢ[ℂ] SU2Model)
      (F : ∀ q : ASDGeometry.Complement G, E.Fiber q ≃ₗᵢ[ℂ] SU2Model),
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
      ∀ C : ASDGeometry.AdaptedNormalChart G,
        let θ := fun z : OffAxisSource (G := G) ν C =>
          CompatibleCover.normalPhase (ASDGeometry.normalProjection z.val)
        let frame := fun z : OffAxisSource (G := G) ν C =>
          (F (coverPoint ν C z)).trans (U (θ z))
        IsOpen (ASDGeometry.uniformizingSource G ν C) ∧
        IsOpen (OffAxisSource (G := G) ν C) ∧
        (∀ (k : ℤ) (z : Model 4), z ∈ OffAxisSource (G := G) ν C →
          deckCoordinates ν k z ∈ OffAxisSource (G := G) ν C) ∧
        (∀ (k : ℤ) (z w : OffAxisSource (G := G) ν C),
          w.val = deckCoordinates ν k z.val →
          coverPoint ν C w = coverPoint ν C z ∧
          θ w = deckCircle ν k * θ z ∧
          (∀ v : SU2Model, U (θ w) v = deckUnitaryAction ν ell k (U (θ z) v)) ∧
          (∀ v : SU2Model,
            (U (θ w)).symm v = (U (θ z)).symm (deckUnitaryAction ν ell (-k) v))) ∧
        (∀ (k : ℤ) (z w : OffAxisSource (G := G) ν C),
          w.val = deckCoordinates ν k z.val →
          ∀ (hbase : coverPoint ν C w = coverPoint ν C z)
            (v : E.Fiber (coverPoint ν C z)),
            frame w (hbase.symm ▸ v) = deckUnitaryAction ν ell k (frame z v)) ∧
        (∀ (k : ℤ) (z w : OffAxisSource (G := G) ν C),
          w.val = deckCoordinates ν k z.val →
          ∀ (hbase : coverPoint ν C w = coverPoint ν C z) (v : SU2Model),
            (frame w).symm v =
              (hbase.symm ▸ (frame z).symm (deckUnitaryAction ν ell (-k) v))) ∧
        (∀ (z : OffAxisSource (G := G) ν C) (v w : SU2Model),
          E.bundle.determinant (coverPoint ν C z).val ![(frame z).symm v, (frame z).symm w] =
            v 0 * w 1 - v 1 * w 0) ∧
        (∀ hOpen : IsOpen (OffAxisSource (G := G) ν C),
          let O : TopologicalSpace.Opens (Model 4) := ⟨OffAxisSource (G := G) ν C, hOpen⟩
          ContMDiff 𝓘(ℝ, Model 4) (𝓡 4) ∞ (fun z : O => coverPoint ν C z) ∧
          ContMDiff ((𝓘(ℝ, Model 4)).prod 𝓘(ℝ, SU2Model))
            ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
            (fun p : O × SU2Model =>
              (⟨coverPoint ν C p.1, (frame p.1).symm p.2⟩ : TotalSpace SU2Model E.Fiber)) ∧
          (∀ s : OriginalSection E, SmoothOriginalSection E s →
            ContMDiff 𝓘(ℝ, Model 4) 𝓘(ℝ, SU2Model) ∞
              (fun z : O => frame z (s (coverPoint ν C z)))) ∧
          (∀ f : O → SU2Model, ContMDiff 𝓘(ℝ, Model 4) 𝓘(ℝ, SU2Model) ∞ f →
            ContMDiff 𝓘(ℝ, Model 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
              (fun z : O =>
                (⟨coverPoint ν C z, (frame z).symm (f z)⟩ : TotalSpace SU2Model E.Fiber)))) ∧
        ∀ (W : TopologicalSpace.Opens (Completion.Ambient d))
          (hW : Set.range (Completion.surfaceMap d) ⊆ (W : Set (Completion.Ambient d))),
          let R := trivialNormalReduction.{u} G W hW
          R.neighborhood = W ∧
          (∀ (z : OffAxisSource (G := G) ν C)
            (hq : (coverPoint ν C z).val ∈ R.neighborhood)
            (v : E.Fiber (coverPoint ν C z)),
            frame z (R.projection ⟨(coverPoint ν C z).val, hq⟩ v) =
              WithLp.toLp 2 (fun i => if i = 0 then frame z v 0 else 0)) ∧
          (∀ (z : OffAxisSource (G := G) ν C)
            (hq : (coverPoint ν C z).val ∈ R.neighborhood) (v : SU2Model),
            R.projection ⟨(coverPoint ν C z).val, hq⟩ ((frame z).symm v) =
              (frame z).symm (WithLp.toLp 2 (fun i => if i = 0 then v 0 else 0))) ∧
          (∀ (z : OffAxisSource (G := G) ν C)
            (hq : (coverPoint ν C z).val ∈ R.neighborhood)
            (v : E.Fiber (coverPoint ν C z)),
            frame z (ASDReference.residueAction E R ⟨(coverPoint ν C z).val, hq⟩ v) =
              Complex.I • ((2 : ℂ) •
                (WithLp.toLp 2 (fun i => if i = 0 then frame z v 0 else 0) : SU2Model) -
                  frame z v)) := by
  intro K d G ν ell hν E
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  obtain ⟨F, hRead, hBack, hDet, hEnds, hInverse, _hForward, hSections,
    _hLift, _hUnique, hReduction⟩ :=
    trivialOuterCoordinatesGiveAGlobalSmoothUnitaryFrame.{u} G
  obtain ⟨U, hMatrix, hU, hInv, hLine, _hSmooth, hChart⟩ :=
    normalPhaseSuppliesTheAdaptedCoverDeckLaws ν ell hν
  have hDeck (k : ℤ) (v : SU2Model) :
      U (deckCircle ν k) v = deckUnitaryAction ν ell k v :=
    hMatrix (deckCircle ν k) v
  refine ⟨U, F, hMatrix, hU, hInv, hDeck, hRead, hBack, hEnds, hInverse, hSections, ?_⟩
  intro C θ frame
  obtain ⟨hSource, _hOff, _hSourceDeck, _hMapDeck, hOffDeck, hRotate, hOpen, hLocal⟩ :=
    hChart G C
  have hTransport (k : ℤ) (z w : OffAxisSource (G := G) ν C)
      (hw : w.val = deckCoordinates ν k z.val) :
      (∀ (hbase : coverPoint ν C w = coverPoint ν C z)
        (v : E.Fiber (coverPoint ν C z)),
        frame w (hbase.symm ▸ v) = deckUnitaryAction ν ell k (frame z v)) ∧
      (∀ (hbase : coverPoint ν C w = coverPoint ν C z) (v : SU2Model),
        (frame w).symm v =
          (hbase.symm ▸ (frame z).symm (deckUnitaryAction ν ell (-k) v))) := by
    obtain ⟨_hbase, _hθ, hAB, hBA, _hCancel⟩ := hRotate k z w hw
    exact transportedCorrection E F ν ell k (coverPoint ν C z) (coverPoint ν C w)
      (U (θ z)) (U (θ w)) hAB hBA
  refine ⟨hSource, hOpen, hOffDeck, ?_,
    fun k z w hw => (hTransport k z w hw).1,
    fun k z w hw => (hTransport k z w hw).2, ?_, ?_, ?_⟩
  · intro k z w hw
    obtain ⟨hbase, hθ, hAB, hBA, _hCancel⟩ := hRotate k z w hw
    exact ⟨hbase, hθ, hAB, hBA⟩
  · intro z v w
    exact (hDet (coverPoint ν C z) ((U (θ z)).symm v) ((U (θ z)).symm w)).trans
      (inverseArea (U (θ z)) (θ z ^ ell) (hInv (θ z)) v w)
  · intro h O
    obtain ⟨hq, _hAct, hInvAct, hEval⟩ := hLocal h
    refine ⟨hq, ?_⟩
    exact smoothCorrection E F O (fun z => coverPoint ν C z) (fun z => U (θ z))
      hInverse hSections hq hInvAct (fun f hf => (hEval f hf).1)
  · intro W hW R
    obtain ⟨hN, hP, _hPinv, _hResidue⟩ := hReduction W hW
    have hBoth (z : OffAxisSource (G := G) ν C)
        (hq : (coverPoint ν C z).val ∈ R.neighborhood) :
        (∀ v : E.Fiber (coverPoint ν C z),
          frame z (R.projection ⟨(coverPoint ν C z).val, hq⟩ v) =
            WithLp.toLp 2 (fun i => if i = 0 then frame z v 0 else 0)) ∧
        (∀ v : SU2Model,
          R.projection ⟨(coverPoint ν C z).val, hq⟩ ((frame z).symm v) =
            (frame z).symm (WithLp.toLp 2 (fun i => if i = 0 then v 0 else 0))) :=
      firstLineCorrection E (coverPoint ν C z) (F (coverPoint ν C z)) (U (θ z))
        (fun v => (hLine (θ z) v).1) (R.projection ⟨(coverPoint ν C z).val, hq⟩)
        (hP (coverPoint ν C z) hq)
    refine ⟨hN, fun z hq => (hBoth z hq).1, fun z hq => (hBoth z hq).2, ?_⟩
    intro z hq v
    let y : E.Fiber (coverPoint ν C z) := R.projection ⟨(coverPoint ν C z).val, hq⟩ v
    have hy : frame z y =
        WithLp.toLp 2 (fun i => if i = 0 then frame z v 0 else 0) :=
      (hBoth z hq).1 v
    change frame z (Complex.I • ((2 : ℂ) • y - v)) = _
    rw [map_smul, map_sub, map_smul, hy]

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (ν ell : ℕ), 0 < ν →
    let E := trivialFramedBundle.{u} G
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∃ (U : Circle → SU2Model ≃ₗᵢ[ℂ] SU2Model)
      (F : ∀ q : ASDGeometry.Complement G, E.Fiber q ≃ₗᵢ[ℂ] SU2Model),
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
      ∀ C : ASDGeometry.AdaptedNormalChart G,
        let θ := fun z : OffAxisSource (G := G) ν C =>
          CompatibleCover.normalPhase (ASDGeometry.normalProjection z.val)
        let frame := fun z : OffAxisSource (G := G) ν C =>
          (F (coverPoint ν C z)).trans (U (θ z))
        IsOpen (ASDGeometry.uniformizingSource G ν C) ∧
        IsOpen (OffAxisSource (G := G) ν C) ∧
        (∀ (k : ℤ) (z : Model 4), z ∈ OffAxisSource (G := G) ν C →
          deckCoordinates ν k z ∈ OffAxisSource (G := G) ν C) ∧
        (∀ (k : ℤ) (z w : OffAxisSource (G := G) ν C),
          w.val = deckCoordinates ν k z.val →
          coverPoint ν C w = coverPoint ν C z ∧
          θ w = deckCircle ν k * θ z ∧
          (∀ v : SU2Model, U (θ w) v = deckUnitaryAction ν ell k (U (θ z) v)) ∧
          (∀ v : SU2Model,
            (U (θ w)).symm v = (U (θ z)).symm (deckUnitaryAction ν ell (-k) v))) ∧
        (∀ (k : ℤ) (z w : OffAxisSource (G := G) ν C),
          w.val = deckCoordinates ν k z.val →
          ∀ (hbase : coverPoint ν C w = coverPoint ν C z)
            (v : E.Fiber (coverPoint ν C z)),
            frame w (hbase.symm ▸ v) = deckUnitaryAction ν ell k (frame z v)) ∧
        (∀ (k : ℤ) (z w : OffAxisSource (G := G) ν C),
          w.val = deckCoordinates ν k z.val →
          ∀ (hbase : coverPoint ν C w = coverPoint ν C z) (v : SU2Model),
            (frame w).symm v =
              (hbase.symm ▸ (frame z).symm (deckUnitaryAction ν ell (-k) v))) ∧
        (∀ (z : OffAxisSource (G := G) ν C) (v w : SU2Model),
          E.bundle.determinant (coverPoint ν C z).val ![(frame z).symm v, (frame z).symm w] =
            v 0 * w 1 - v 1 * w 0) ∧
        (∀ hOpen : IsOpen (OffAxisSource (G := G) ν C),
          let O : TopologicalSpace.Opens (Model 4) := ⟨OffAxisSource (G := G) ν C, hOpen⟩
          ContMDiff 𝓘(ℝ, Model 4) (𝓡 4) ∞ (fun z : O => coverPoint ν C z) ∧
          ContMDiff ((𝓘(ℝ, Model 4)).prod 𝓘(ℝ, SU2Model))
            ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
            (fun p : O × SU2Model =>
              (⟨coverPoint ν C p.1, (frame p.1).symm p.2⟩ : TotalSpace SU2Model E.Fiber)) ∧
          (∀ s : OriginalSection E, SmoothOriginalSection E s →
            ContMDiff 𝓘(ℝ, Model 4) 𝓘(ℝ, SU2Model) ∞
              (fun z : O => frame z (s (coverPoint ν C z)))) ∧
          (∀ f : O → SU2Model, ContMDiff 𝓘(ℝ, Model 4) 𝓘(ℝ, SU2Model) ∞ f →
            ContMDiff 𝓘(ℝ, Model 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
              (fun z : O =>
                (⟨coverPoint ν C z, (frame z).symm (f z)⟩ : TotalSpace SU2Model E.Fiber)))) ∧
        ∀ (W : TopologicalSpace.Opens (Completion.Ambient d))
          (hW : Set.range (Completion.surfaceMap d) ⊆ (W : Set (Completion.Ambient d))),
          let R := trivialNormalReduction.{u} G W hW
          R.neighborhood = W ∧
          (∀ (z : OffAxisSource (G := G) ν C)
            (hq : (coverPoint ν C z).val ∈ R.neighborhood)
            (v : E.Fiber (coverPoint ν C z)),
            frame z (R.projection ⟨(coverPoint ν C z).val, hq⟩ v) =
              WithLp.toLp 2 (fun i => if i = 0 then frame z v 0 else 0)) ∧
          (∀ (z : OffAxisSource (G := G) ν C)
            (hq : (coverPoint ν C z).val ∈ R.neighborhood) (v : SU2Model),
            R.projection ⟨(coverPoint ν C z).val, hq⟩ ((frame z).symm v) =
              (frame z).symm (WithLp.toLp 2 (fun i => if i = 0 then v 0 else 0))) ∧
          (∀ (z : OffAxisSource (G := G) ν C)
            (hq : (coverPoint ν C z).val ∈ R.neighborhood)
            (v : E.Fiber (coverPoint ν C z)),
            frame z (ASDReference.residueAction E R ⟨(coverPoint ν C z).val, hq⟩ v) =
              Complex.I • ((2 : ℂ) •
                (WithLp.toLp 2 (fun i => if i = 0 then frame z v 0 else 0) : SU2Model) -
                  frame z v)) := normalPhaseCorrectsTheGlobalFrameOnEveryAdaptedCover.{u}

end KnotHolonomy.ProofExecution20261113.OriginalNormalPhaseCorrectsTheGlobalFrameOnEveryAdaptedCover
