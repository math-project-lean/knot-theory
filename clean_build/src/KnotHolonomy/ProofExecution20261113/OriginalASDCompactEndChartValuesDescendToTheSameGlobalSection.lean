import KnotHolonomy.ProofExecution20261113.OriginalASDEndOffAxisChartsGiveTheirActualTensorRecoding
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalCoverHasItsActualSmoothMetricDensity
import KnotHolonomy.ProofExecution20261113.OriginalASDEndCoverHasItsActualFiniteFrobeniusDeck
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalAtlasOverlapsHaveActualCompactEndBranches

noncomputable section
open Set Function MeasureTheory Filter ContinuousLinearMap KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff MeasureTheory ENNReal InnerProductSpace BigOperators Matrix.Norms.Elementwise Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 24000000

open KnotHolonomy.FullContracts20261013.ASDSectors

open Bundle Manifold KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped Manifold
namespace KnotHolonomy.ProofExecution20261113.OriginalASDCompactEndChartValuesDescendToTheSameGlobalSection
universe u

private abbrev Coord := Model 4
private abbrev EndX := ASDWeightedGauge.EndModel
private abbrev V := SU2Model
private abbrev opEquiv := ASDAdjoint.FrobeniusEnd.operatorEquiv V
private abbrev op := ASDAdjoint.FrobeniusEnd.toEnd V

open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
open private liftEnd readInFrame readInFrame_value from
  KnotHolonomy.ProofExecution20261113.OriginalASDOrbifoldOverlapCarriesItsActualFullEndTransition
open private actual_deck_compares_full_end_frames actual_isotropy_lift_on_operator from
  KnotHolonomy.ProofExecution20261113.OriginalASDEndCoverHasItsActualFiniteFrobeniusDeck
open private adjoint_in_unitary_frame from
  KnotHolonomy.ProofExecution20261113.OriginalASDEndRetractionGivesItsActualSmoothGauge
open private transport_eq_mp from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalAtlasOverlapsHaveActualCompactEndBranches

private def frameLinear {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] [CompleteSpace F] (U : F ≃ₗᵢ[ℂ] V) :
    ASDAdjoint.FrobeniusEnd F ≃ₗ[ℂ] EndX :=
  (ASDAdjoint.FrobeniusEnd.operatorLinearEquiv F).trans
    (U.conjStarAlgEquiv.toAlgEquiv.toLinearEquiv.trans opEquiv.symm.toLinearEquiv)

private theorem frameLinear_value {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] [CompleteSpace F] (U : F ≃ₗᵢ[ℂ] V) (T : ASDAdjoint.FrobeniusEnd F) :
    frameLinear U T = readInFrame U T := rfl

private theorem normalized_frame_norm {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] [CompleteSpace F] (U : F ≃ₗᵢ[ℂ] V) (T : ASDAdjoint.FrobeniusEnd F) :
    ‖frameLinear U T‖ = ‖T‖ := by
  let L := ASDAdjoint.FrobeniusEnd.toEnd F T
  let Q := U.conjStarAlgEquiv L
  have hQ : op (frameLinear U T) = Q := opEquiv.apply_symm_apply _
  have hMul : Q.adjoint.comp Q = U.conjStarAlgEquiv (L.adjoint.comp L) := by
    rw [← adjoint_in_unitary_frame U L]
    exact (map_mul U.conjStarAlgEquiv L.adjoint L).symm
  have hTrace (A : F →L[ℂ] F) :
      LinearMap.trace ℂ V (U.conjStarAlgEquiv A).toLinearMap = LinearMap.trace ℂ F A.toLinearMap := by
    exact LinearMap.trace_conj' A.toLinearMap U.toLinearEquiv
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
    ASDAdjoint.FrobeniusEnd.inner_eq_trace, ASDAdjoint.FrobeniusEnd.inner_eq_trace]
  change ((1 / 2 : ℂ) * LinearMap.trace ℂ V
    ((op (frameLinear U T)).adjoint.comp (op (frameLinear U T))).toLinearMap).re =
      ((1 / 2 : ℂ) * LinearMap.trace ℂ F (L.adjoint.comp L).toLinearMap).re
  rw [hQ, hMul, hTrace]

private def frameIso {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] [CompleteSpace F] (U : F ≃ₗᵢ[ℂ] V) :
    ASDAdjoint.FrobeniusEnd F ≃ₗᵢ[ℂ] EndX :=
  { toLinearEquiv := frameLinear U, norm_map' := normalized_frame_norm U }

private theorem finite_root_is_actual_deck {ν : ℕ} (hν : 0 < ν) (e : Circle) (he : e ^ ν = 1) :
    ∃ k : ℤ, e = ASDAdjoint.deckCircle ν k := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective e
  have hc : Circle.exp ((ν : ℝ) * θ) = 1 := (Circle.exp_natCast_mul θ ν).trans he
  obtain ⟨k, hk⟩ := Circle.exp_eq_one.mp hc
  refine ⟨k, congrArg Circle.exp ?_⟩
  apply (eq_div_iff (by exact_mod_cast hν.ne' : (ν : ℝ) ≠ 0)).2
  rw [mul_comm θ, hk]
  ring

private theorem reconstructed_deck {ν : ℕ} (k : ℤ) {z w : Coord}
    (hb : ASDGeometry.baseCoordinates w = ASDGeometry.baseCoordinates z)
    (hn : ASDGeometry.normalProjection w = normalRotation (ASDAdjoint.deckCircle ν k)
      (ASDGeometry.normalProjection z)) :
    w = ASDAdjoint.deckCoordinates ν k z := by
  have h0 : w 0 = z 0 := by
    simpa [ASDGeometry.baseCoordinates, EuclideanSpace.inner_single_left] using
      congrArg (fun v : Model 2 => v 0) hb
  have h1 : w 1 = z 1 := by
    simpa [ASDGeometry.baseCoordinates, EuclideanSpace.inner_single_left] using
      congrArg (fun v : Model 2 => v 1) hb
  rw [ASDAdjoint.deckCoordinates, ← hn]
  ext j
  fin_cases j <;> simp [ASDGeometry.tangentialProjection, ASDGeometry.normalInclusion,
    ASDGeometry.normalProjection, EuclideanSpace.inner_single_left, h0, h1]

/-- A fiber of the literal radius-preserving normal map is one deck orbit off the axis. -/
private theorem actual_fiber_is_one_deck_orbit
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    {ν : ℕ} (hν : 0 < ν) (C : ASDGeometry.AdaptedNormalChart G)
    (z w : ASDAdjoint.OffAxisSource (G := G) ν C)
    (h : ASDAdjoint.coverPoint ν C w = ASDAdjoint.coverPoint ν C z) :
    ∃ k : ℤ, w.val = ASDAdjoint.deckCoordinates ν k z.val := by
  have hLift : ASDGeometry.normalUniformizingCoordinates ν w.val =
      ASDGeometry.normalUniformizingCoordinates ν z.val :=
    C.chart.injOn w.property.1 z.property.1 (congrArg Subtype.val h)
  have hb := congrArg ASDGeometry.baseCoordinates hLift
  rw [(original_normal_uniformizing_base_and_normal ν w.val).1,
    (original_normal_uniformizing_base_and_normal ν z.val).1] at hb
  have hn := congrArg ASDGeometry.normalProjection hLift
  rw [(original_normal_uniformizing_base_and_normal ν w.val).2,
    (original_normal_uniformizing_base_and_normal ν z.val).2] at hn
  have hz' : z.val ∈ ASDGeometry.uniformizingSource G ν C ∩
      {x | ASDGeometry.normalProjection x ≠ 0} :=
    Eq.mp (congrArg (fun A : Set Coord => z.val ∈ A) (original_off_axis_source_eq ν C)) z.property
  have hz : ASDGeometry.normalProjection z.val ≠ 0 := hz'.2
  obtain ⟨e,he,heval⟩ := (coverMap_fiber_iff ν hz (ASDGeometry.normalProjection w.val)).mp hn
  obtain ⟨k,rfl⟩ := finite_root_is_actual_deck hν e he
  exact ⟨k,reconstructed_deck k hb heval⟩

private theorem dense_equal_on_open {D U : Set Coord} (hU : IsOpen U)
    (hDense : U ⊆ closure D) {f g : Coord → EndX} (hf : ContinuousOn f U)
    (hg : ContinuousOn g U) (heq : EqOn f g (D ∩ U)) : EqOn f g U := by
  intro x hx
  have hD : NeBot (𝓝[D] x) := mem_closure_iff_nhdsWithin_neBot.mp (hDense hx)
  let _ : NeBot (𝓝[D ∩ U] x) := by
    rwa [nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hx))]
  have hfg : f =ᶠ[𝓝[D ∩ U] x] g := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact heq ht
  exact tendsto_nhds_unique ((hf x hx).mono inter_subset_right)
    (((hg x hx).mono inter_subset_right).congr' hfg.symm)

/-- Assemble local lifts using equality on their common dense physical readings. -/
private theorem glue_actual_cover_reads {D U Q : Set Coord}
    (hU : IsOpen U) (hDU : D ⊆ U) (hDense : U ⊆ closure D) (read : D → EndX)
    (localRead : ∀ x ∈ U, ∃ (N : Set Coord) (g : Coord → EndX),
      IsOpen N ∧ x ∈ N ∧ N ⊆ U ∧ ContDiffOn ℝ ∞ g N ∧
      (∀ y : D, y.val ∈ N → g y.val = read y) ∧ ∀ y ∈ N, y ∈ Q → g y = 0) :
    ∃ f : Coord → EndX, ContDiffOn ℝ ∞ f U ∧ (∀ x : D, f x.val = read x) ∧
      ∀ x ∈ U, x ∈ Q → f x = 0 := by
  classical
  choose N g hN hSelf hSub hG hRead hZero using fun x : U => localRead x.val x.property
  let f (x : Coord) : EndX := if hx : x ∈ U then g ⟨x,hx⟩ x else 0
  have hGerm (x : U) : f =ᶠ[𝓝 x.val] g x := by
    filter_upwards [(hN x).mem_nhds (hSelf x)] with y hy
    let q : U := ⟨y,hSub x hy⟩
    have hEq : EqOn (g q) (g x) (N q ∩ N x) :=
      dense_equal_on_open ((hN q).inter (hN x))
        (fun _ ht => hDense (hSub x ht.2))
        ((hG q).continuousOn.mono inter_subset_left) ((hG x).continuousOn.mono inter_subset_right)
        (fun z hz => (hRead q ⟨z,hz.1⟩ hz.2.1).trans (hRead x ⟨z,hz.1⟩ hz.2.2).symm)
    dsimp only [f]
    rw [dite_eq_left (hSub x hy)]
    exact hEq ⟨hSelf q,hy⟩
  refine ⟨f, ?_, ?_, ?_⟩
  · intro x hx
    let q : U := ⟨x,hx⟩
    exact (((hG q).contDiffAt ((hN q).mem_nhds (hSelf q))).congr_of_eventuallyEq
      (hGerm q)).contDiffWithinAt
  · intro x
    dsimp only [f]
    rw [dite_eq_left (hDU x.property)]
    exact hRead ⟨x.val,hDU x.property⟩ x (hSelf _)
  · intro x hx hxQ
    dsimp only [f]
    rw [dite_eq_left hx]
    exact hZero ⟨x,hx⟩ x (hSelf _) hxQ

private theorem section_value_transport {M : Type*} (Y : M → Type*) (σ : ∀ q, Y q)
    {p q : M} (h : p = q) : (h ▸ σ p : Y q) = σ q := by
  subst q
  rfl

private theorem apply_transported_iso {M : Type*} (D : M → Type*)
    [∀ q, NormedAddCommGroup (D q)] [∀ q, NormedSpace ℂ (D q)]
    {p q : M} (h : p = q) (L : D q ≃ₗᵢ[ℂ] EndX) (v : D p) :
    (Eq.mp (congrArg (fun t => D t ≃ₗᵢ[ℂ] EndX) h.symm) L) v = L (Eq.mp (congrArg D h) v) := by
  subst q
  rfl

private theorem composed_fibre_transport {M : Type*} (D : M → Type*) {p q r : M}
    (h : p = q) (k : q = r) (l : p = r) (a : D p) :
    Eq.mp (congrArg D k) (Eq.mp (congrArg D h) a) = Eq.mp (congrArg D l) a := by
  subst q
  subst r
  rfl

private theorem fibre_read_congr {A M : Type*} {D : M → Type*} (p : A → M)
    (R : ∀ a : A, D (p a) → EndX) {a b : A} (h : a = b) {q : M}
    (ha : q = p a) (hb : q = p b) (v : D q) :
    R a (Eq.mp (congrArg D ha) v) = R b (Eq.mp (congrArg D hb) v) := by
  subst b
  rfl



theorem the_same_compact_end_values_descend_and_extend_over_every_actual_cover :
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
  letI := Classical.propDecidable;
  let Z := Model 4;
  let Chart := (M × (Z ≃L[ℝ] Z)) ⊕ Completion.Surface disk;
  let origin := fun s : Completion.Surface disk =>
    (S.atlas.charts s).chart.chart.symm (Completion.surfaceMap disk s);
  let regular := fun a : M × (Z ≃L[ℝ] Z) => extChartAt (𝓡 4) a.1;
  let ordCoord := fun (a : M × (Z ≃L[ℝ] Z)) (z : Z) => regular a a.1 + a.2 z;
  let domain : Chart → Set Z := fun w =>
    match w with
    | Sum.inl a => ordCoord a ⁻¹' CovariantWeakSobolev.chartDomain (n := 4) X (V := Y) a.1
    | Sum.inr s => (fun z : Z => origin s + z) ⁻¹'
        ASDGeometry.uniformizingSource G ν (S.atlas.charts s).chart;
  let base : Chart → Z → Completion.Ambient disk := fun w =>
    match w with
    | Sum.inl a => fun z => ((regular a).symm (ordCoord a z)).val
    | Sum.inr s => fun z => ASDGeometry.uniformizingMap G ν (S.atlas.charts s).chart (origin s + z);
  let endFrame := fun a : M => trivializationAt X Y a;
  let ofOp := (ASDAdjoint.FrobeniusEnd.operatorEquiv V).symm;
  let read : ∀ (w : Chart) (z : Z) (q : M), q.val = base w z → Y q → X :=
    fun w => match w with
    | Sum.inl a => fun _ q _ T =>
        if hq : q ∈ (endFrame a.1).baseSet then
          (endFrame a.1).continuousLinearEquivAt ℝ q hq T
        else 0
    | Sum.inr s => fun z q hq T =>
        let C := S.atlas.charts s;
        if hz : origin s + z ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart then
          let off : ASDAdjoint.OffAxisSource (G := G) ν C.chart := ⟨origin s + z, hz⟩;
          let q' := ASDAdjoint.coverPoint ν C.chart off;
          let h : q = q' := Subtype.ext hq;
          let T' : Y q' := Eq.mp (congrArg (fun p : M => Y p) h) T;
          let F := C.unitaryFrame off;
          ofOp (F.toContinuousLinearEquiv.toContinuousLinearMap.comp
            ((ASDAdjoint.FrobeniusEnd.toEnd (E.Fiber q') T').comp
              F.symm.toContinuousLinearEquiv.toContinuousLinearMap))
        else 0;
  let op := ASDAdjoint.FrobeniusEnd.toEnd V;
  let deck := fun (w : Chart) (f : Z → X) =>
    match w with
    | Sum.inl _ => True
    | Sum.inr s =>
      ∀ (k : ℤ) (z : Z) (v : V),
        let C := S.atlas.charts s;
        op (f (ASDAdjoint.deckCoordinates ν k (origin s + z) - origin s)) v =
          ASDAdjoint.deckUnitaryAction ν C.ell k
            (op (f z) (ASDAdjoint.deckUnitaryAction ν C.ell (-k) v));
  0 < ν → S.GeometryConditions →
  ∀ (i : Chart) (B : Set Z) (W : Set (Completion.Ambient disk)),
    IsOpen B → B ⊆ domain i → IsOpen W → W = base i '' B →
    (∀ x ∈ domain i, base i x ∈ W ↔ x ∈ B) →
    ∀ (f : Z → X), ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ B → deck i f →
  let F := base i '' tsupport f;
  ∃ T : ∀ q : M, Y q,
    IsCompact F ∧ F ⊆ W ∧ ASDWeightedGauge.SmoothEndSection E H T ∧
    (∀ q : M, q.val ∉ F → T q = 0) ∧
    (∀ x ∈ B, ∀ (q : M) (h : q.val = base i x),
      read i x q h (T q) = f x ∧ ∀ P : Y q, ‖read i x q h (T q) - read i x q h P‖ = ‖T q - P‖) ∧
    ∀ s : Completion.Surface disk,
      let C := S.atlas.charts s;
      let U := ASDGeometry.uniformizingSource G ν C.chart;
      let U₀ := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
      let Φ := ASDGeometry.uniformizingMap G ν C.chart;
      ∃ f_s : Z → X,
        ContDiffOn ℝ ∞ f_s U ∧
        (∀ z ∈ U, Φ z ∉ F → f_s z = 0) ∧
        (∀ z : U₀, ∀ v : V,
          op (f_s z.val) v = (C.unitaryFrame z)
            (ASDAdjoint.FrobeniusEnd.toEnd _ (T (ASDAdjoint.coverPoint ν C.chart z))
              ((C.unitaryFrame z).symm v))) ∧
        ∀ (k : ℤ) (z : Z), z ∈ U → ∀ v : V,
          op (f_s (ASDAdjoint.deckCoordinates ν k z)) v =
            ASDAdjoint.deckUnitaryAction ν C.ell k
              (op (f_s z) (ASDAdjoint.deckUnitaryAction ν C.ell (-k) v)) := by
  classical
  intro K disk ν omega S G M E H _V _X Y
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientT2
  let _ := H.fiberBundle
  let _ := H.vectorBundle
  let _ := H.smoothBundle
  let _ : ∀ q : M, NormedAddCommGroup (E.Fiber q) := ASDSectors.FramedSU2Bundle.normedFiber E
  let _ : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) := ASDSectors.FramedSU2Bundle.hermitianFiber E
  let _ : ∀ q : M, NormedSpace ℝ (E.Fiber q) := ASDSectors.FramedSU2Bundle.realNormedFiber E
  let _ : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) := ASDSectors.FramedSU2Bundle.scalarTower E
  let _ : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) := ASDAdjoint.fiberFiniteDimensional E
  let _ : ∀ q : M, CompleteSpace (E.Fiber q) := ASDAdjoint.fiberCompleteSpace E
  intro _Z Chart origin regular ordCoord domain base endFrame ofOp read actualOp deck
    hν hGeom i B W hB hBD hW hWimage hSat f hf hfC hfB hfDeck F

  obtain ⟨hDom, hOverlap⟩ :=
    OriginalASDPhysicalAtlasOverlapsHaveActualCompactEndBranches.each_actual_compact_atlas_overlap_has_finitely_many_end_transport_branches
      S hν.ne'
  let Off (s : Completion.Surface disk) :=
    ASDAdjoint.OffAxisSource (G := G) ν (S.atlas.charts s).chart
  let cp (s : Completion.Surface disk) (z : Off s) :=
    ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z
  let coordOff (s : Completion.Surface disk) (x : Coord) (hx : x ∈ domain (.inr s))
      (q : M) (hq : q.val = base (.inr s) x) : Off s :=
    ⟨origin s + x, hx, by
      change base (.inr s) x ∉ Set.range (Completion.surfaceMap disk)
      rw [← hq]
      exact q.property⟩
  let qOrd (a : M × (Coord ≃L[ℝ] Coord)) (x : Coord) :=
    (regular a).symm (ordCoord a x)
  have ord_frame_mem (a : M × (Coord ≃L[ℝ] Coord)) (x : Coord)
      (hx : x ∈ domain (.inl a)) (q : M) (hq : q.val = base (.inl a) x) :
      q ∈ (endFrame a.1).baseSet :=
    (Subtype.ext hq : q = qOrd a x).symm ▸ hx.2
  have read_regular (a : M × (Coord ≃L[ℝ] Coord)) (x : Coord) (q : M)
      (hq : q.val = base (.inl a) x) (hqF : q ∈ (endFrame a.1).baseSet) (v : Y q) :
      read (.inl a) x q hq v = (endFrame a.1).continuousLinearEquivAt ℝ q hqF v := by
    change (dite _ _ _) = _
    rw [dite_eq_left hqF]
  have read_axis (s : Completion.Surface disk) (x : Coord) (hx : x ∈ domain (.inr s))
      (q : M) (hq : q.val = base (.inr s) x) (v : Y q) :
      let z := coordOff s x hx q hq
      let h : q = cp s z := Subtype.ext hq
      read (.inr s) x q hq v =
        readInFrame ((S.atlas.charts s).unitaryFrame z) (Eq.mp (congrArg Y h) v) := by
    dsimp only
    rw [readInFrame_value]
    change (dite _ _ _) = _
    rw [dite_eq_left (coordOff s x hx q hq).property]
  have read_axis_centered (s : Completion.Surface disk) (z : Off s) (x : Coord)
      (hz : origin s + x = z.val) (q : M) (hq : q.val = base (.inr s) x)
      (he : q = cp s z) (v : Y q) :
      read (.inr s) x q hq v =
        readInFrame ((S.atlas.charts s).unitaryFrame z) (Eq.mp (congrArg Y he) v) := by
    have hx : x ∈ domain (.inr s) := by
      change origin s + x ∈ ASDGeometry.uniformizingSource G ν (S.atlas.charts s).chart
      rw [hz]
      exact z.property.1
    have hs : coordOff s x hx q hq = z := Subtype.ext hz
    have h := read_axis s x hx q hq v
    dsimp only at h
    exact h.trans (fibre_read_congr (cp s)
      (fun w P => readInFrame ((S.atlas.charts s).unitaryFrame w) P)
      hs (Subtype.ext hq) he v)
  let actualFrame : ∀ (w : Chart) (x : Coord), x ∈ domain w →
      ∀ (q : M), q.val = base w x → Y q ≃ₗᵢ[ℂ] EndX := by
    intro w x hx q hq
    cases w with
    | inl a => exact frameIso (H.unitaryFrame a.1 q (ord_frame_mem a x hx q hq))
    | inr s =>
      let z := coordOff s x hx q hq
      have h : q = cp s z := Subtype.ext hq
      exact Eq.mp (congrArg (fun t : M => Y t ≃ₗᵢ[ℂ] EndX) h.symm)
        (frameIso ((S.atlas.charts s).unitaryFrame z))
  have frame_reads (w : Chart) (x : Coord) (hx : x ∈ domain w)
      (q : M) (hq : q.val = base w x) (v : Y q) :
      actualFrame w x hx q hq v = read w x q hq v := by
    cases w with
    | inl a =>
      let hqF := ord_frame_mem a x hx q hq
      rw [read_regular a x q hq hqF]
      apply opEquiv.injective
      change opEquiv (opEquiv.symm ((H.unitaryFrame a.1 q hqF).conjStarAlgEquiv
        (ASDAdjoint.FrobeniusEnd.toEnd (E.Fiber q) v))) = _
      rw [opEquiv.apply_symm_apply, LinearIsometryEquiv.conjStarAlgEquiv_apply]
      exact (H.frame_conjugation a.1 q hqF v).symm
    | inr s =>
      let z := coordOff s x hx q hq
      have h : q = cp s z := Subtype.ext hq
      have hval : actualFrame (.inr s) x hx q hq v =
          readInFrame ((S.atlas.charts s).unitaryFrame z) (Eq.mp (congrArg Y h) v) := by
        change (Eq.mp (congrArg (fun t : M => Y t ≃ₗᵢ[ℂ] EndX) h.symm)
          (frameIso ((S.atlas.charts s).unitaryFrame z))) v = _
        exact (apply_transported_iso Y h (frameIso ((S.atlas.charts s).unitaryFrame z)) v).trans
          (frameLinear_value _ _)
      exact hval.trans (read_axis s x hx q hq v).symm
  have hF : IsCompact F :=
    hfC.image_of_continuousOn ((hDom i).2.mono (hfB.trans hBD))
  have hFW : F ⊆ W := by
    rw [hWimage]
    exact image_mono hfB
  have lift_on_window (q : M) (hq : q.val ∈ W) : ∃ x, x ∈ B ∧ q.val = base i x := by
    obtain ⟨x,hx,h⟩ := hWimage ▸ hq
    exact ⟨x,hx,h.symm⟩

  have reads_agree (x y : Coord) (hx : x ∈ B) (hy : y ∈ B) (q : M)
      (hqx : q.val = base i x) (hqy : q.val = base i y) (v : Y q)
      (hread : read i x q hqx v = f x) : read i y q hqy v = f y := by
    cases i with
    | inl a =>
      have hxy : qOrd a x = qOrd a y := Subtype.ext (hqx.symm.trans hqy)
      have hcoord : ordCoord a x = ordCoord a y :=
        (regular a).symm.injOn (hBD hx).1 (hBD hy).1 hxy
      have h : x = y := a.2.injective (add_left_cancel hcoord)
      subst y
      exact hread
    | inr s =>
      let C := S.atlas.charts s
      let z := coordOff s x (hBD hx) q hqx
      let w := coordOff s y (hBD hy) q hqy
      have hb : cp s w = cp s z := Subtype.ext (hqy.symm.trans hqx)
      obtain ⟨k,hk⟩ := actual_fiber_is_one_deck_orbit hν C.chart z w hb
      have hX : q = cp s z := Subtype.ext hqx
      have hY : q = cp s w := Subtype.ext hqy
      let v₀ : Y (cp s z) := Eq.mp (congrArg Y hX) v
      have hFx : readInFrame (C.unitaryFrame z) v₀ = f x :=
        (read_axis s x (hBD hx) q hqx v).symm.trans hread
      have hv : Eq.mp (congrArg Y hb.symm) v₀ = Eq.mp (congrArg Y hY) v :=
        composed_fibre_transport Y hX hb.symm hY v
      have hStep' := actual_deck_compares_full_end_frames E C k z w hk hb v₀
      have hStep : liftEnd (C.isotropy k) (f x) =
          readInFrame (C.unitaryFrame w) (Eq.mp (congrArg Y hY) v) := by
        rw [← hFx, ← hv, transport_eq_mp Y hb.symm]
        exact hStep'
      have hShift : ASDAdjoint.deckCoordinates ν k (origin s + x) - origin s = y := by
        change ASDAdjoint.deckCoordinates ν k z.val - origin s = y
        rw [← hk]
        change origin s + y - origin s = y
        abel
      have hDy : liftEnd (C.isotropy k) (f x) = f y := by
        apply opEquiv.injective
        apply ContinuousLinearMap.ext
        intro u
        have hd := hfDeck k x u
        change op (f (ASDAdjoint.deckCoordinates ν k (origin s + x) - origin s)) u =
          ASDAdjoint.deckUnitaryAction ν C.ell k
            (op (f x) (ASDAdjoint.deckUnitaryAction ν C.ell (-k) u)) at hd
        rw [hShift] at hd
        exact (actual_isotropy_lift_on_operator E C k (f x) u).trans hd.symm
      exact (read_axis s y (hBD hy) q hqy v).trans (hStep.symm.trans hDy)
  let T (q : M) : Y q :=
    if h : q.val ∈ W then
      let x := (lift_on_window q h).choose
      let hp := (lift_on_window q h).choose_spec
      (actualFrame i x (hBD hp.1) q hp.2).symm (f x)
    else 0
  have hZero (q : M) (hqF : q.val ∉ F) : T q = 0 := by
    by_cases hw : q.val ∈ W
    · dsimp only [T]
      rw [dite_eq_left hw]
      let x := (lift_on_window q hw).choose
      have hx := (lift_on_window q hw).choose_spec
      have hfn : f x = 0 := image_eq_zero_of_notMem_tsupport
        (fun h => hqF ⟨x,h,hx.2.symm⟩)
      change (actualFrame i x (hBD hx.1) q hx.2).symm (f x) = 0
      rw [hfn, map_zero]
    · dsimp only [T]
      rw [dite_eq_right hw]
  have hRead (x : Coord) (hx : x ∈ B) (q : M) (hq : q.val = base i x) :
      read i x q hq (T q) = f x := by
    have hqW : q.val ∈ W := hWimage.symm ▸ ⟨x,hx,hq.symm⟩
    let x₀ := (lift_on_window q hqW).choose
    have hx₀ := (lift_on_window q hqW).choose_spec
    apply reads_agree x₀ x hx₀.1 hx q hx₀.2 hq
    rw [← frame_reads i x₀ (hBD hx₀.1) q hx₀.2]
    dsimp only [T]
    rw [dite_eq_left hqW]
    exact (actualFrame i x₀ (hBD hx₀.1) q hx₀.2).apply_symm_apply (f x₀)
  have hDifference (x : Coord) (hx : x ∈ B) (q : M) (hq : q.val = base i x) (P : Y q) :
      ‖read i x q hq (T q) - read i x q hq P‖ = ‖T q - P‖ := by
    rw [← frame_reads i x (hBD hx) q hq, ← frame_reads i x (hBD hx) q hq, ← map_sub]
    exact (actualFrame i x (hBD hx) q hq).norm_map _
  have hFC : IsClosed F := hF.isClosed


  have hTSmooth : ASDWeightedGauge.SmoothEndSection E H T := by
    change ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,EndX)) ∞
      (fun p => (⟨p,T p⟩ : TotalSpace EndX Y))
    intro q
    by_cases hqW : q.val ∈ W
    · obtain ⟨x,hx,hxq⟩ := lift_on_window q hqW
      let a : M × (Coord ≃L[ℝ] Coord) := (q,ContinuousLinearEquiv.refl ℝ Coord)
      let j : Chart := .inl a
      let c := regular a
      let τ := endFrame q
      let y (p : M) : Coord := c p - c q
      have hy0 : y q = 0 := sub_self _
      have hOrd (p : M) : ordCoord a (y p) = c p := by
        change c q + (c p - c q) = c p
        abel
      have hOrd0 : ordCoord a 0 = c q := by
        rw [← hy0, hOrd]
      have hqSrc : q ∈ c.source := mem_extChartAt_source q
      have hqτ : q ∈ τ.baseSet := mem_baseSet_trivializationAt EndX Y q
      have h0 : (0 : Coord) ∈ domain j := by
        change ordCoord a 0 ∈ CovariantWeakSobolev.chartDomain (n := 4) EndX (V := Y) q
        rw [hOrd0]
        refine ⟨c.map_source hqSrc, ?_⟩
        change c.symm (c q) ∈ τ.baseSet
        rw [c.left_inv hqSrc]
        exact hqτ
      have hBase0 : base j 0 = q.val := by
        change (c.symm (ordCoord a 0)).val = q.val
        rw [hOrd0, c.left_inv hqSrc]
      obtain ⟨φ,A,h0φ,_,hSrc,hTar,hCoord,_,hA,hAction⟩ :=
        (hOverlap i j B (domain j) hB (hDom j).1 hBD subset_rfl).1 x hx 0 h0 (hxq.symm.trans hBase0.symm)
      let g (z : Coord) := A z (f (φ z))
      have hg : ContDiffOn ℝ ∞ g φ.source := hA.clm_apply (hf.comp_contDiffOn hCoord)
      have hy : ContMDiffAt (𝓡 4) 𝓘(ℝ,Coord) ∞ y q :=
        contMDiffAt_extChartAt.sub contMDiffAt_const
      have hComp : ContMDiffAt (𝓡 4) 𝓘(ℝ,EndX) ∞ (g ∘ y) q :=
        ((hg.contDiffAt (φ.open_source.mem_nhds (hy0.symm ▸ h0φ))).contMDiffAt).comp q hy
      apply (τ.contMDiffAt_section_iff hqτ).mpr
      apply hComp.congr_of_eventuallyEq
      have hNear : ∀ᶠ p in 𝓝 q, y p ∈ φ.source :=
        hy.continuousAt.tendsto.eventually (φ.open_source.mem_nhds (hy0.symm ▸ h0φ))
      filter_upwards [hNear, (isOpen_extChartAt_source q).mem_nhds hqSrc] with p hp hpC
      have hpBase : p.val = base j (y p) := by
        change p.val = (c.symm (ordCoord a (y p))).val
        rw [hOrd, c.left_inv hpC]
      have hpFrame := ord_frame_mem a (y p) (hSrc hp) p hpBase
      obtain ⟨hb, hMap⟩ := hAction (y p) hp
      have hR : A (y p) (read i (φ (y p)) p (hpBase.trans hb.symm) (T p)) =
          read j (y p) p hpBase (T p) := hMap p hpBase (T p)
      rw [hRead (φ (y p)) (hTar (φ.map_source hp)) p (hpBase.trans hb.symm)] at hR
      change (τ ⟨p,T p⟩).2 = A (y p) (f (φ (y p)))
      rw [hR, read_regular a (y p) p hpBase hpFrame (T p)]
      rfl
    · have hqF : q.val ∉ F := fun hz => hqW (hFW hz)
      have hNear : ∀ᶠ p : M in 𝓝 q, p.val ∉ F :=
        continuous_subtype_val.continuousAt.tendsto.eventually (hFC.isOpen_compl.mem_nhds hqF)
      apply (Bundle.contMDiffAt_zeroSection ℝ Y).congr_of_eventuallyEq
      filter_upwards [hNear] with p hp
      change (⟨p,T p⟩ : TotalSpace EndX Y) = ⟨p,0⟩
      rw [hZero p hp]
  refine ⟨T,hF,hFW,hTSmooth,hZero,fun x hx q hq => ⟨hRead x hx q hq, hDifference x hx q hq⟩,?_⟩

  intro s C U U₀ Φ
  let j : Chart := .inr s
  let axisCoord (z : Coord) := z - origin s
  have axisCoord_shift (z : Coord) : origin s + axisCoord z = z := by
    dsimp only [axisCoord]
    abel
  have hU : IsOpen U := C.uniformizing_open
  have hU₀U : U₀ ⊆ U := fun _ hz => hz.1
  have hDensity : U ⊆ closure U₀ := by
    have h := (OriginalASDNormalCoverHasItsActualSmoothMetricDensity.the_same_original_normal_cover_metric_extends_with_its_positive_physical_density
      S hGeom s).2.1
    rw [h]
    exact subset_closure
  have hΦ : ContinuousOn Φ U :=
    C.chart.chart.continuousOn.comp (ASDGeometry.normalUniformizingCoordinates_continuous ν).continuousOn
      (fun _ hz => hz)
  let value (z : U₀) := readInFrame (C.unitaryFrame z) (T (cp s z))
  let zeroRegion := Φ ⁻¹' Fᶜ
  have localRead (z : Coord) (hz : z ∈ U) :
      ∃ (N : Set Coord) (g : Coord → EndX),
        IsOpen N ∧ z ∈ N ∧ N ⊆ U ∧ ContDiffOn ℝ ∞ g N ∧
        (∀ q : U₀, q.val ∈ N → g q.val = value q) ∧
        (∀ y ∈ N, y ∈ zeroRegion → g y = 0) := by
    by_cases hBase : Φ z ∈ F
    · have hzW := hFW hBase
      obtain ⟨x,hx,hxz⟩ := hWimage ▸ hzW
      have hy : axisCoord z ∈ domain j := by
        change origin s + axisCoord z ∈ U
        rw [axisCoord_shift]
        exact hz
      have hBaseY (v : Coord) : base j (axisCoord v) = Φ v := by
        change Φ (origin s + axisCoord v) = Φ v
        rw [axisCoord_shift]
      obtain ⟨φ,A,hyp,_,hSrc,hTar,hCoord,_,hA,hAction⟩ :=
        (hOverlap i j B (domain j) hB (hDom j).1 hBD subset_rfl).1
          x hx (axisCoord z) hy (hxz.trans (hBaseY z).symm)
      let g₀ (y : Coord) := A y (f (φ y))
      let N := axisCoord ⁻¹' φ.source
      have hSmoothCoord : ContDiff ℝ ∞ axisCoord := contDiff_id.sub contDiff_const
      have hg : ContDiffOn ℝ ∞ (g₀ ∘ axisCoord) N :=
        (hA.clm_apply (hf.comp_contDiffOn hCoord)).comp hSmoothCoord.contDiffOn (fun _ ht => ht)
      have hNU : N ⊆ U := by
        intro y hyN
        have hyU : origin s + axisCoord y ∈ U := hSrc hyN
        rwa [axisCoord_shift] at hyU
      refine ⟨N,g₀ ∘ axisCoord,φ.open_source.preimage hSmoothCoord.continuous,hyp,hNU,hg,?_,?_⟩
      · intro q hq
        obtain ⟨hb,hChange⟩ := hAction (axisCoord q.val) hq
        have hqBase : (cp s q).val = base j (axisCoord q.val) := (hBaseY q.val).symm
        have hReadX := hRead (φ (axisCoord q.val)) (hTar (φ.map_source hq))
          (cp s q) (hqBase.trans hb.symm)
        have hValue : A (axisCoord q.val) (read i (φ (axisCoord q.val)) (cp s q)
            (hqBase.trans hb.symm) (T (cp s q))) =
            read j (axisCoord q.val) (cp s q) hqBase (T (cp s q)) :=
          hChange (cp s q) hqBase (T (cp s q))
        rw [hReadX] at hValue
        exact hValue.trans (read_axis_centered s q (axisCoord q.val) (axisCoord_shift q.val)
          (cp s q) hqBase rfl (T (cp s q)))
      · intro y hyN hyZero
        obtain ⟨hb,_⟩ := hAction (axisCoord y) hyN
        have hOutside : φ (axisCoord y) ∉ tsupport f := by
          intro hh
          apply hyZero
          refine ⟨φ (axisCoord y), hh, ?_⟩
          exact hb.trans (hBaseY y)
        change A (axisCoord y) (f (φ (axisCoord y))) = 0
        rw [image_eq_zero_of_notMem_tsupport hOutside,map_zero]
    · let N := U ∩ zeroRegion
      have hN : IsOpen N := hΦ.isOpen_inter_preimage hU hFC.isOpen_compl
      refine ⟨N,0,hN,⟨hz,hBase⟩,inter_subset_left,contDiffOn_const,?_,fun _ _ _ => rfl⟩
      intro q hq
      have h := hZero (cp s q) hq.2
      change 0 = readInFrame (C.unitaryFrame q) (T (cp s q))
      rw [h]
      exact (map_zero (frameLinear (C.unitaryFrame q))).symm
  obtain ⟨f_s, hf_s, hValue, hSupport⟩ :=
    glue_actual_cover_reads hU hU₀U hDensity value localRead
  refine ⟨f_s,hf_s,hSupport,?_,?_⟩
  · intro z v
    rw [hValue z]
    dsimp only [value]
    rw [readInFrame_value]
    change opEquiv (opEquiv.symm _) v = _
    rw [opEquiv.apply_symm_apply]
    rfl
  · intro k z hz v
    let d := ASDAdjoint.deckCoordinates ν k
    let L := liftEnd (C.isotropy k)
    have hd : Continuous d := (originalDeckLinear ν k).continuous
    have hdU : MapsTo d U U := C.deck_source k
    have hL : Continuous L := L.continuous
    have hEq : EqOn (fun z => f_s (d z)) (fun z => L (f_s z)) U := by
      apply dense_equal_on_open hU hDensity (hf_s.continuousOn.comp hd.continuousOn hdU)
        (hL.comp_continuousOn hf_s.continuousOn)
      intro y hy
      let q : U₀ := ⟨y,hy.1⟩
      have hW : d y ∈ U₀ := by
        refine ⟨hdU hy.2, ?_⟩
        change Φ (d y) ∉ Set.range (Completion.surfaceMap disk)
        have hb : Φ (d y) = Φ y := C.deck_base k y hy.2
        rw [hb]
        exact hy.1.2
      let w : U₀ := ⟨d y,hW⟩
      have hb : cp s w = cp s q := Subtype.ext (C.deck_base k y hy.2)
      have hAct := actual_deck_compares_full_end_frames E C k q w rfl hb (T (cp s q))
      rw [section_value_transport Y T hb.symm] at hAct
      change f_s w.val = L (f_s q.val)
      rw [hValue w, hValue q]
      exact hAct.symm
    have h := congrArg (fun a : EndX => op a v) (hEq hz)
    exact h.trans (actual_isotropy_lift_on_operator E C k (f_s z) v)



end KnotHolonomy.ProofExecution20261113.OriginalASDCompactEndChartValuesDescendToTheSameGlobalSection
