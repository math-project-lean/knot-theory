import KnotHolonomy.ProofExecution20261113.OriginalASDAtlasChartHasItsActualFiniteDeckAndAxisCenter
import KnotHolonomy.ProofExecution20261113.OriginalASDOrbifoldOverlapCarriesItsActualFullEndTransition
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientCoverGeometry

noncomputable section
open Set Function MeasureTheory Filter ContinuousLinearMap KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff MeasureTheory ENNReal InnerProductSpace BigOperators Matrix.Norms.Elementwise Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option linter.unusedVariables false
set_option maxHeartbeats 16000000

open KnotHolonomy.FullContracts20261013.ASDSectors

open Bundle Manifold KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped Manifold
namespace KnotHolonomy.ProofExecution20261113.OriginalASDEndCoverHasItsActualFiniteFrobeniusDeck
universe u

private def OriginalFiniteEndDeckContract : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let M := ASDGeometry.Complement G;
  let E := S.bundle;
  let H := S.endGeometry;
  let V := SU2Model;
  let X := ASDWeightedGauge.EndModel;
  let Y := ASDWeightedGauge.EndFiber E;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  letI : ∀ q : M, NormedAddCommGroup (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber E q;
  letI : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q;
  letI : ∀ q : M, NormedSpace ℝ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q;
  letI : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower E q;
  letI : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional E q;
  letI : ∀ q : M, CompleteSpace (E.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace E q;
  let Z := Model 4;
  let A := EuclideanSpace ℝ (Fin ASDWeightedGauge.endCoefficientDimension);
  let Ad := ASDAdjoint.AdjointModel;
  ∀ s : Completion.Surface disk,
    let C := S.atlas.charts s;
    let U := ASDGeometry.uniformizingSource G ν C.chart;
    let U₀ := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
    let c := C.chart.chart.symm (Completion.surfaceMap disk s);
    let equiv := ASDAdjoint.FrobeniusEnd.operatorEquiv V;
    let op := ASDAdjoint.FrobeniusEnd.toEnd V;
    ∃ (R : X ≃ₗᵢ[ℝ] A)
      (Γ : Subgroup ((Z ≃ₗᵢ[ℝ] Z) × (A ≃ₗᵢ[ℝ] A))) (_ : Fintype Γ),
      let IsActual := fun (h : Γ) (k : ℤ) =>
        (∀ z : Z, h.val.1 z = ASDAdjoint.deckCoordinates ν k z) ∧
        ∀ (T : X) (v : V),
          op (R.symm (h.val.2 (R T))) v =
            ASDAdjoint.deckUnitaryAction ν C.ell k
              (op T (ASDAdjoint.deckUnitaryAction ν C.ell (-k) v));
      (∀ h : Γ, ∃ k : ℤ, IsActual h k) ∧
      (∀ k : ℤ, ∃ h : Γ, IsActual h k) ∧
      c ∈ U ∧ ASDGeometry.normalProjection c = 0 ∧
      ASDGeometry.uniformizingMap G ν C.chart c = Completion.surfaceMap disk s ∧
      (∀ h : Γ, h.val.1 c = c ∧ MapsTo (h.val.1 : Z → Z) U U) ∧
      (∀ (z : U₀) (h : Γ), h.val.1 z.val = z.val → h = 1) ∧
      (∀ h : Γ, ∀ r : ℝ,
        MapsTo (h.val.1 : Z → Z) (Metric.ball c r) (Metric.ball c r) ∧
        MapsTo (h.val.1 : Z → Z) (Metric.closedBall c r) (Metric.closedBall c r)) ∧
      let readCover := fun (p : ℕ) (T : CovariantSobolev.Tensor (n := 4) (V := Y) p)
        (z : U₀) (v : Fin p → Z) =>
          let q := ASDAdjoint.coverPoint ν C.chart z;
          let Cq := C.unitaryFrame z;
          let L := ASDAdjoint.FrobeniusEnd.toEnd (E.Fiber q)
            (T q (fun j => ASDAdjoint.coverTangent ν C.chart z (v j)));
          equiv.symm (Cq.toContinuousLinearEquiv.toContinuousLinearMap.comp
            (L.comp Cq.symm.toContinuousLinearEquiv.toContinuousLinearMap));
      ∀ (p : ℕ) (T : CovariantSobolev.Tensor (n := 4) (V := Y) p)
        (h : Γ) (z w : U₀), w.val = h.val.1 z.val → ∀ v : Fin p → Z,
        R (readCover p T w (fun j => h.val.1 (v j))) = h.val.2 (R (readCover p T z v))


open private pack_identity liftEnd lift_pack conjugation_eq_lift readInFrame readInFrame_value
  compare_frames_at_same_point transport_adjoint_value
  from KnotHolonomy.ProofExecution20261113.OriginalASDOrbifoldOverlapCarriesItsActualFullEndTransition

open private conjugation conjugation_value op_ofOp
  from KnotHolonomy.ProofExecution20261113.OriginalASDEndFrobeniusHasItsSmoothEquivariantSU2Retraction

open private deck_action_has_unitary_frame
  from KnotHolonomy.ProofExecution20261113.OriginalASDEndRetractionGivesItsActualSmoothGauge

private abbrev EndX := ASDWeightedGauge.EndModel
private abbrev Coord := Model 4
private abbrev Coeff := EuclideanSpace ℝ (Fin ASDWeightedGauge.endCoefficientDimension)
private abbrev Adjoint := ASDAdjoint.AdjointModel
private abbrev AdjIso := Adjoint ≃ₗᵢ[ℝ] Adjoint
private abbrev SpaceIso := Coord ≃ₗᵢ[ℝ] Coord
private abbrev CoeffIso := Coeff ≃ₗᵢ[ℝ] Coeff
private abbrev modelOp := ASDAdjoint.FrobeniusEnd.toEnd SU2Model
private abbrev modelOpEquiv := ASDAdjoint.FrobeniusEnd.operatorEquiv SU2Model

private theorem lift_end_one_value (T : EndX) : liftEnd (1 : AdjIso) T = T := by
  conv_lhs => rw [← pack_identity T, lift_pack]
  exact pack_identity T

private theorem lift_end_mul_value (g h : AdjIso) (T : EndX) :
    liftEnd (g * h) T = liftEnd g (liftEnd h T) := by
  rw [← pack_identity T]
  simp only [lift_pack]
  rfl

private def realEndLift (g : AdjIso) : EndX ≃ₗᵢ[ℝ] EndX where
  toLinearEquiv := (liftEnd g).toLinearEquiv.restrictScalars ℝ
  norm_map' x := (liftEnd g).norm_map x

private def coefficientLift (R : EndX ≃ₗᵢ[ℝ] Coeff) (g : AdjIso) : CoeffIso :=
  (R.symm.trans (realEndLift g)).trans R

private theorem coefficient_lift_value (R : EndX ≃ₗᵢ[ℝ] Coeff) (g : AdjIso) (T : EndX) :
    coefficientLift R g (R T) = R (liftEnd g T) := by
  change R (liftEnd g (R.symm (R T))) = _
  rw [R.symm_apply_apply]

/-- The spatial component is unchanged under the lift of the actual adjoint subgroup. -/
private def simultaneousEndLift (R : EndX ≃ₗᵢ[ℝ] Coeff) :
    (SpaceIso × AdjIso) →* (SpaceIso × CoeffIso) where
  toFun g := (g.1, coefficientLift R g.2)
  map_one' := by
    apply Prod.ext
    · rfl
    · apply LinearIsometryEquiv.ext
      intro a
      change R (liftEnd (1 : AdjIso) (R.symm a)) = a
      rw [lift_end_one_value, R.apply_symm_apply]
  map_mul' g h := by
    apply Prod.ext
    · rfl
    · apply LinearIsometryEquiv.ext
      intro a
      change R (liftEnd (g.2 * h.2) (R.symm a)) =
        R (liftEnd g.2 (R.symm (R (liftEnd h.2 (R.symm a)))))
      rw [R.symm_apply_apply, lift_end_mul_value]

private theorem conjugation_operator_value (U : SU2Model ≃ₗᵢ[ℂ] SU2Model)
    (T : EndX) (v : SU2Model) :
    modelOp (conjugation U.toContinuousLinearEquiv T) v =
      U (modelOp T (U.symm v)) := by
  change ASDAdjoint.FrobeniusEnd.toEnd SU2Model (conjugation U.toContinuousLinearEquiv T) v = _
  rw [conjugation_value]
  change (modelOpEquiv (modelOpEquiv.symm _)) v = _
  rw [modelOpEquiv.apply_symm_apply]
  rfl

/-- The lift has the original inverse-gauge deck character on the whole operator. -/
private theorem actual_isotropy_lift_on_operator
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) {ν : ℕ} {omega : ℝ}
    (C : ASDAdjoint.OrbifoldChart E ν omega) (k : ℤ) (T : EndX) (v : SU2Model) :
    modelOp (liftEnd (C.isotropy k) T) v =
      ASDAdjoint.deckUnitaryAction ν C.ell k
        (modelOp T (ASDAdjoint.deckUnitaryAction ν C.ell (-k) v)) := by
  obtain ⟨U, hU, hInv⟩ := deck_action_has_unitary_frame ν C.ell k
  have hAdj (a : Adjoint) : conjugation U.toContinuousLinearEquiv a.val = (C.isotropy k a).val := by
    apply modelOpEquiv.injective
    apply ContinuousLinearMap.ext
    intro v
    change modelOp (conjugation U.toContinuousLinearEquiv a.val) v =
      modelOp (C.isotropy k a).val v
    rw [conjugation_operator_value, hInv, hU]
    exact (C.isotropy_actual k a v).symm
  rw [← conjugation_eq_lift (C.isotropy k) U hAdj, conjugation_operator_value, hInv, hU]

private theorem same_center_balls (e : SpaceIso) (c : Coord) (h : e c = c) (r : ℝ) :
    MapsTo (e : Coord → Coord) (Metric.ball c r) (Metric.ball c r) ∧
    MapsTo (e : Coord → Coord) (Metric.closedBall c r) (Metric.closedBall c r) := by
  have hd (x : Coord) : dist (e x) c = dist x c := by
    calc
      _ = dist (e x) (e c) := congrArg (dist (e x)) h.symm
      _ = _ := e.isometry.dist_eq x c
  constructor
  · intro x hx
    simpa only [Metric.mem_ball, hd] using hx
  · intro x hx
    simpa only [Metric.mem_closedBall, hd] using hx

set_option linter.style.haveILetI false in
/-- The two actual unitary frames at the same base point determine the full lift. -/
private theorem actual_deck_compares_full_end_frames
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G)
    {ν : ℕ} {omega : ℝ} (C : ASDAdjoint.OrbifoldChart E ν omega) :
    let M := ASDGeometry.Complement G;
    letI : ∀ q : M, NormedAddCommGroup (E.Fiber q) := FramedSU2Bundle.normedFiber E;
    letI : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) := FramedSU2Bundle.hermitianFiber E;
    letI : ∀ q : M, NormedSpace ℝ (E.Fiber q) := FramedSU2Bundle.realNormedFiber E;
    letI : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) := FramedSU2Bundle.scalarTower E;
    letI : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) := ASDAdjoint.fiberFiniteDimensional E;
    letI : ∀ q : M, CompleteSpace (E.Fiber q) := ASDAdjoint.fiberCompleteSpace E;
    ∀ (k : ℤ) (z w : ASDAdjoint.OffAxisSource (G := G) ν C.chart)
      (hw : w.val = ASDAdjoint.deckCoordinates ν k z.val)
      (hb : ASDAdjoint.coverPoint ν C.chart w = ASDAdjoint.coverPoint ν C.chart z)
      (T : ASDWeightedGauge.EndFiber E (ASDAdjoint.coverPoint ν C.chart z)),
      liftEnd (C.isotropy k) (readInFrame (C.unitaryFrame z) T) =
        readInFrame (C.unitaryFrame w) (hb.symm ▸ T) := by
  intro M
  letI : ∀ q : M, NormedAddCommGroup (E.Fiber q) := FramedSU2Bundle.normedFiber E
  letI : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) := FramedSU2Bundle.hermitianFiber E
  letI : ∀ q : M, NormedSpace ℝ (E.Fiber q) := FramedSU2Bundle.realNormedFiber E
  letI : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) := FramedSU2Bundle.scalarTower E
  letI : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) := ASDAdjoint.fiberFiniteDimensional E
  letI : ∀ q : M, CompleteSpace (E.Fiber q) := ASDAdjoint.fiberCompleteSpace E
  intro k z w hw hb T
  let e := C.unitaryFrame z
  let f := C.unitaryFrame w
  let U : SU2Model ≃ₗᵢ[ℂ] SU2Model := e.symm.trans (hb ▸ f)
  have hCompare (x : ASDWeightedGauge.EndFiber E (ASDAdjoint.coverPoint ν C.chart z)) :
      conjugation U.toContinuousLinearEquiv (readInFrame e x) = readInFrame f (hb.symm ▸ x) :=
    compare_frames_at_same_point E.Fiber hb e f x
  have hAdj (a : Adjoint) : conjugation U.toContinuousLinearEquiv a.val = (C.isotropy k a).val := by
    let t₀ := (C.fiberIsometry z).symm a
    let t₁ : ASDAdjoint.Fiber E (ASDAdjoint.coverPoint ν C.chart w) := hb.symm ▸ t₀
    have he : readInFrame e t₀.val = (C.fiberIsometry z t₀).val := by
      apply modelOpEquiv.injective
      rw [readInFrame_value, modelOpEquiv.apply_symm_apply]
      exact (C.frame_conjugation z t₀).symm
    have hf : readInFrame f t₁.val = (C.fiberIsometry w t₁).val := by
      apply modelOpEquiv.injective
      rw [readInFrame_value, modelOpEquiv.apply_symm_apply]
      exact (C.frame_conjugation w t₁).symm
    have hA₀ : C.fiberIsometry z t₀ = a := (C.fiberIsometry z).apply_symm_apply a
    have hAct : C.fiberIsometry w t₁ = C.isotropy k (C.fiberIsometry z t₀) :=
      C.deck_fibers k z w hw hb t₀
    have hTrans : (hb.symm ▸ t₀.val : ASDWeightedGauge.EndFiber E
        (ASDAdjoint.coverPoint ν C.chart w)) = t₁.val :=
      transport_adjoint_value E.Fiber hb t₀
    rw [← hA₀, ← he, hCompare, hTrans, hf, hAct, hA₀]
  rw [← conjugation_eq_lift (C.isotropy k) U hAdj]
  exact hCompare T

private theorem tensor_value_on_equal_base {M : Type*} (F : M → Type*) (p : ℕ)
    (T : ∀ q, (Fin p → Coord) → F q) {q q' : M} (hb : q' = q)
    (a b : Fin p → Coord) (hab : a = b) : T q' a = hb.symm ▸ T q b := by
  subst q'
  subst b
  rfl

private theorem literal_deck_differential (e : SpaceIso) (ν : ℕ) (k : ℤ)
    (he : ∀ x : Coord, e x = ASDAdjoint.deckCoordinates ν k x) (z v : Coord) :
    fderiv ℝ (ASDAdjoint.deckCoordinates ν k) z v = e v := by
  rw [← funext he]
  exact congrArg (fun f : Coord →L[ℝ] Coord => f v)
    (e.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt (x := z)).fderiv


private abbrev ActualAction (ν ell : ℕ) (R : EndX ≃ₗᵢ[ℝ] Coeff)
    (g : SpaceIso × CoeffIso) (k : ℤ) : Prop :=
  (∀ z : Coord, g.1 z = ASDAdjoint.deckCoordinates ν k z) ∧
    ∀ (T : EndX) (v : SU2Model), modelOp (R.symm (g.2 (R T))) v =
      ASDAdjoint.deckUnitaryAction ν ell k
        (modelOp T (ASDAdjoint.deckUnitaryAction ν ell (-k) v))

set_option linter.style.haveILetI false in
theorem the_same_original_cover_deck_acts_on_all_actual_frobenius_tensor_slots :
    OriginalFiniteEndDeckContract.{u} := by
  classical
  intro K disk ν omega S
  dsimp only
  intro s
  let G := S.completion
  let M := ASDGeometry.Complement G
  let E := S.bundle
  let H := S.endGeometry
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI : ∀ q : M, NormedAddCommGroup (E.Fiber q) := FramedSU2Bundle.normedFiber E
  letI : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) := FramedSU2Bundle.hermitianFiber E
  letI : ∀ q : M, NormedSpace ℝ (E.Fiber q) := FramedSU2Bundle.realNormedFiber E
  letI : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) := FramedSU2Bundle.scalarTower E
  letI : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) := ASDAdjoint.fiberFiniteDimensional E
  letI : ∀ q : M, CompleteSpace (E.Fiber q) := ASDAdjoint.fiberCompleteSpace E
  let C := S.atlas.charts s
  let U₀ := ASDAdjoint.OffAxisSource (G := G) ν C.chart
  let c := C.chart.chart.symm (Completion.surfaceMap disk s)
  let R : EndX ≃ₗᵢ[ℝ] Coeff := (stdOrthonormalBasis ℝ EndX).repr
  have hDeck :=
    OriginalASDAtlasChartHasItsActualFiniteDeckAndAxisCenter.same_original_axis_chart_has_its_actual_finite_free_punctured_deck S s
  dsimp only at hDeck
  obtain ⟨hc, hNormal, hCenter, Δ, hFinite, hEvery, hIntegers, hMotion, hFree, _⟩ := hDeck
  let : Fintype Δ := hFinite
  let ψ : Δ →* SpaceIso × CoeffIso := (simultaneousEndLift R).comp Δ.subtype
  let Γ := ψ.range
  let push : Δ →* Γ := ψ.rangeRestrict
  have hSur : Function.Surjective push := ψ.rangeRestrict_surjective
  let : Finite Γ := Finite.of_surjective push hSur
  have hLift (a : Δ) (k : ℤ)
      (hS : ∀ z : Coord, a.val.1 z = ASDAdjoint.deckCoordinates ν k z)
      (hA : ∀ t : Adjoint, a.val.2 t = C.isotropy k t) :
      ActualAction ν C.ell R (push a).val k := by
    refine ⟨hS, ?_⟩
    intro T v
    have hEq : a.val.2 = C.isotropy k := LinearIsometryEquiv.ext hA
    change modelOp (R.symm (coefficientLift R a.val.2 (R T))) v = _
    rw [coefficient_lift_value, R.symm_apply_apply, hEq]
    exact actual_isotropy_lift_on_operator E C k T v
  refine ⟨R, Γ, Fintype.ofFinite Γ, ?_, ?_, hc, hNormal, hCenter, ?_, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨a, rfl⟩ := hSur h
    obtain ⟨k, hS, hA⟩ := hEvery a
    exact ⟨k, hLift a k hS hA⟩
  · intro k
    obtain ⟨a, hS, hA⟩ := hIntegers k
    exact ⟨push a, hLift a k hS hA⟩
  · intro h
    obtain ⟨a, rfl⟩ := hSur h
    exact hMotion a
  · intro z h hFix
    obtain ⟨a, rfl⟩ := hSur h
    have ha : a = 1 := hFree z a hFix
    rw [ha, map_one]
  · intro h r
    obtain ⟨a, rfl⟩ := hSur h
    exact same_center_balls a.val.1 c (hMotion a).1 r
  · intro p T h z w hw v
    obtain ⟨a, rfl⟩ := hSur h
    obtain ⟨k, hSpatial, hAdjoint⟩ := hEvery a
    have hAdjointEq : a.val.2 = C.isotropy k := LinearIsometryEquiv.ext hAdjoint
    have hwk : w.val = ASDAdjoint.deckCoordinates ν k z.val := hw.trans (hSpatial z.val)
    have hb : ASDAdjoint.coverPoint ν C.chart w = ASDAdjoint.coverPoint ν C.chart z := by
      apply Subtype.ext
      change ASDGeometry.uniformizingMap G ν C.chart w.val =
        ASDGeometry.uniformizingMap G ν C.chart z.val
      rw [hwk, C.deck_base k z.val z.property.1]
    let az (j : Fin p) : Coord := ASDAdjoint.coverTangent ν C.chart z (v j)
    let aw (j : Fin p) : Coord := ASDAdjoint.coverTangent ν C.chart w (a.val.1 (v j))
    have hTangent : aw = az := by
      funext j
      change ASDAdjoint.coverTangent ν C.chart w (a.val.1 (v j)) =
        ASDAdjoint.coverTangent ν C.chart z (v j)
      rw [← literal_deck_differential a.val.1 ν k hSpatial z.val (v j)]
      exact OriginalASDDataToCoulombQuotient.original_cover_tangent_deck E C k z w hwk hb (v j)
    have hValue :
        T (ASDAdjoint.coverPoint ν C.chart w) aw =
          hb.symm ▸ T (ASDAdjoint.coverPoint ν C.chart z) az :=
      tensor_value_on_equal_base (ASDWeightedGauge.EndFiber E) p (fun q t => T q t)
        hb aw az hTangent
    let read (y : U₀) (W : ASDWeightedGauge.EndFiber E (ASDAdjoint.coverPoint ν C.chart y)) : EndX :=
      modelOpEquiv.symm ((C.unitaryFrame y).toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((ASDAdjoint.FrobeniusEnd.toEnd _ W).comp
          (C.unitaryFrame y).symm.toContinuousLinearEquiv.toContinuousLinearMap))
    change R (read w (T (ASDAdjoint.coverPoint ν C.chart w) aw)) =
      coefficientLift R a.val.2 (R (read z (T (ASDAdjoint.coverPoint ν C.chart z) az)))
    rw [coefficient_lift_value, hAdjointEq, hValue]
    have hFrame := actual_deck_compares_full_end_frames E C k z w hwk hb
      (T (ASDAdjoint.coverPoint ν C.chart z) az)
    exact congrArg R (show liftEnd (C.isotropy k) (read z _) = read w _ from by
      simpa only [read, readInFrame_value] using hFrame).symm

end KnotHolonomy.ProofExecution20261113.OriginalASDEndCoverHasItsActualFiniteFrobeniusDeck
