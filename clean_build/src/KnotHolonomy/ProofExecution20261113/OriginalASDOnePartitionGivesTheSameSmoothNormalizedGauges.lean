import KnotHolonomy.ProofExecution20261113.OriginalASDEndFrobeniusHasItsSmoothEquivariantSU2Retraction
import KnotHolonomy.ProofExecution20261113.OriginalASDEndRetractionGivesItsActualSmoothGauge
import KnotHolonomy.ProofExecution20261113.OriginalASDActualLocallyFiniteEndPatchIsOneSmoothGauge
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalCoverHasItsActualSmoothMetricDensity
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeWeakEndTensorsHaveTheirFullAxisCoverLp
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactEndChartValuesDescendToTheSameGlobalSection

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
namespace KnotHolonomy.ProofExecution20261113.OriginalASDOnePartitionGivesTheSameSmoothNormalizedGauges
universe u

private def expectedType : Prop :=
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
  let U := fun s => ASDGeometry.uniformizingSource G ν (S.atlas.charts s).chart;
  let Φ := fun s => ASDGeometry.uniformizingMap G ν (S.atlas.charts s).chart;
  let liftRead := fun (s : Completion.Surface disk)
      (z : ASDAdjoint.OffAxisSource (G := G) ν (S.atlas.charts s).chart)
      (P : Y (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)) =>
    let C := (S.atlas.charts s).unitaryFrame z;
    ofOp (C.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((ASDAdjoint.FrobeniusEnd.toEnd _ P).comp C.symm.toContinuousLinearEquiv.toContinuousLinearMap));
  let value := fun (u : ASDWeightedGauge.ContinuousGauge E) (q : M) =>
    (show Y q from (u.map q).toContinuousLinearMap);
  let I : X := ofOp (ContinuousLinearMap.id ℂ V);
  let adj := fun a : X => ofOp (op a).adjoint;
  let trace := ASDAdjoint.FrobeniusEnd.trace V;
  let skew := fun a : X => (1/2 : ℝ) • (a - adj a);
  let removeTrace := fun a : X => a - (((trace a) / 2 : ℂ) • I);
  let twoDet := fun (v w : V) => v 0 * w 1 - v 1 * w 0;
  let SU := fun a : X =>
    (∀ v w : V, inner ℂ (op a v) (op a w) = inner ℂ v w) ∧
    ∀ v w : V, twoDet (op a v) (op a w) = twoDet v w;
  let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let δ := fun (i : Fin 4) (f : Z → X) (z : Z) => fderiv ℝ f z (d i);
  let D := fun (word : List (Fin 4)) (f : Z → X) => word.foldr δ f;
  0 < ν → S.GeometryConditions →
  ∀ (i : ℕ → Chart) (B : ℕ → Set Z) (W : ℕ → Set (Completion.Ambient disk))
    (η : ℕ → Completion.Ambient disk → ℝ),
    (∀ j, IsOpen (B j) ∧ B j ⊆ domain (i j) ∧ IsOpen (W j) ∧ W j = base (i j) '' B j ∧
      ∀ x ∈ domain (i j), base (i j) x ∈ W j ↔ x ∈ B j) →
    LocallyFinite (fun j => tsupport (η j)) →
    (∀ j, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (η j) ∧ HasCompactSupport (η j) ∧
      tsupport (η j) ⊆ W j ∧ (∀ q, 0 ≤ η j q) ∧
      ∀ s, ContDiffOn ℝ ∞ (η j ∘ Φ s) (U s) ∧
        ∀ k : ℤ, Set.EqOn ((η j ∘ Φ s) ∘ ASDAdjoint.deckCoordinates ν k) (η j ∘ Φ s) (U s)) →
    (∀ q, ∑ᶠ j, η j q = (1 : ℝ)) →
    (∀ s z, z ∈ U s → ∃ J : Finset ℕ, ∀ᶠ y in 𝓝 z, ∀ j ∉ J, η j (Φ s y) = 0) →
    ∀ (f : ℕ → ℕ → Z → X),
      (∀ j n, ContDiff ℝ ∞ (f j n) ∧ HasCompactSupport (f j n) ∧
        tsupport (f j n) ⊆ B j ∧ deck (i j) (f j n)) →
    ∃ (T : ℕ → ℕ → ∀ q : M, Y q) (TL : Completion.Surface disk → ℕ → ℕ → Z → X),
      (∀ j n,
        let F := base (i j) '' tsupport (f j n);
        IsCompact F ∧ F ⊆ W j ∧ ASDWeightedGauge.SmoothEndSection E H (T j n) ∧
        (∀ q : M, q.val ∉ F → T j n q = 0) ∧
        ∀ x ∈ B j, ∀ (q : M) (h : q.val = base (i j) x),
          read (i j) x q h (T j n q) = f j n x ∧
          ∀ P : Y q, ‖f j n x - read (i j) x q h P‖ = ‖T j n q - P‖) ∧
      (∀ s j n, ContDiffOn ℝ ∞ (TL s j n) (U s) ∧
        (∀ z : ASDAdjoint.OffAxisSource (G := G) ν (S.atlas.charts s).chart,
          TL s j n z.val = liftRead s z (T j n (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z))) ∧
        ∀ (k : ℤ) (z : Z), z ∈ U s → ∀ v : V,
          op (TL s j n (ASDAdjoint.deckCoordinates ν k z)) v =
            ASDAdjoint.deckUnitaryAction ν (S.atlas.charts s).ell k
              (op (TL s j n z) (ASDAdjoint.deckUnitaryAction ν (S.atlas.charts s).ell (-k) v))) ∧
      ∀ (u : ASDWeightedGauge.ContinuousGauge E)
        (select : ℕ → ℕ → ℕ) (ε : ℕ → ℝ),
        (∀ n, 0 ≤ ε n ∧ ε n ≤ (1/4 : ℝ)) → Tendsto ε atTop (nhds 0) →
        (∀ j n q, η j q.val ≠ 0 → ‖T j (select j n) q - value u q‖ ≤ ε n) →
      let raw := fun (n : ℕ) (q : M) => ∑ᶠ j, η j q.val • T j (select j n) q;
      let rawL := fun (s : Completion.Surface disk) (n : ℕ) (z : Z) =>
        ∑ᶠ j, η j (Φ s z) • TL s j (select j n) z;
      ∃ (P : X →L[ℝ] X) (R : X → X)
        (v : ℕ → ASDConfiguration.SmoothGauge E) (uL : Completion.Surface disk → Z → X),
        (∀ a, P a = ((trace a).re / 2) • I + removeTrace (skew a)) ∧
        (∀ a, R a = (‖P a‖)⁻¹ • P a) ∧
        (∀ n, ASDWeightedGauge.SmoothEndSection E H (raw n) ∧ ASDWeightedGauge.OrbifoldSmoothGauge E S.atlas (v n)) ∧
        (∀ n q, ‖raw n q - value u q‖ ≤ ε n) ∧
        (∀ n (a q : M) (h : q ∈ (endFrame a).baseSet),
          let e := (endFrame a).continuousLinearEquivAt ℝ q h;
          let r := R (e (raw n q));
          e (value (ASDWeightedGauge.ContinuousGauge.ofSmooth E (v n)) q) = r ∧
          ((v n).map q).symm.toContinuousLinearMap =
            (ASDAdjoint.FrobeniusEnd.toEnd _ (e.symm r)).adjoint) ∧
        (∀ s, ContinuousOn (uL s) (U s) ∧ (∀ z ∈ U s, SU (uL s z)) ∧
          (∀ z : ASDAdjoint.OffAxisSource (G := G) ν (S.atlas.charts s).chart,
            uL s z.val = liftRead s z (value u (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z))) ∧
          TendstoUniformlyOn (rawL s) (uL s) atTop (U s)) ∧
        ∀ s n,
          ContDiffOn ℝ ∞ (rawL s n) (U s) ∧ ContDiffOn ℝ ∞ (R ∘ rawL s n) (U s) ∧
          (∀ z ∈ U s, ‖rawL s n z - uL s z‖ ≤ ε n ∧ (3/4 : ℝ) ≤ ‖P (rawL s n z)‖) ∧
          (∀ word z, z ∈ U s → D word (rawL s n) z =
            ∑ᶠ j, D word (fun y => η j (Φ s y) • TL s j (select j n) y) z) ∧
          ∀ z : ASDAdjoint.OffAxisSource (G := G) ν (S.atlas.charts s).chart,
            R (rawL s n z.val) =
              liftRead s z (value (ASDWeightedGauge.ContinuousGauge.ofSmooth E (v n))
                (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z))


open private project retract project_formula project_contracts actual_su2_is_fixed
  retract_smooth OriginalSU2 determinantPair conjugation op_ofOp
  from KnotHolonomy.ProofExecution20261113.OriginalASDEndFrobeniusHasItsSmoothEquivariantSU2Retraction
open private model_retraction_commutes compare_unitary_frames deck_action_has_unitary_frame
  from KnotHolonomy.ProofExecution20261113.OriginalASDEndRetractionGivesItsActualSmoothGauge
open private weighted_finite_support weighted_bound lifted_weighted_sum wordDeriv directionDeriv direction
  from KnotHolonomy.ProofExecution20261113.OriginalASDActualLocallyFiniteEndPatchIsOneSmoothGauge
open private frameEnd frameEnd_value frameEnd_norm unitary_frobenius_norm
  from KnotHolonomy.ProofExecution20261113.OriginalASDNativeWeakEndTensorsHaveTheirFullAxisCoverLp
open private actual_su_in_unitary_frame
  from KnotHolonomy.ProofExecution20261113.OriginalASDSmallGaugeHasItsActualNativeAdjointLogarithm

set_option Elab.async false
set_option maxHeartbeats 1200000

private abbrev ModelEnd := ASDWeightedGauge.EndModel
private abbrev modelOp := ASDAdjoint.FrobeniusEnd.toEnd SU2Model

private theorem smooth_support_pullback {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {e : A → B} (he : Continuous e) (f : B → ℝ) :
    tsupport (f ∘ e) ⊆ e ⁻¹' tsupport f := by
  apply closure_minimal _ ((isClosed_tsupport f).preimage he)
  intro x hx
  exact subset_tsupport f hx

private theorem closed_value_on_dense {Z F : Type*} [TopologicalSpace Z] [TopologicalSpace F]
    {U O : Set Z} (hOU : O ⊆ U) (hDense : U ⊆ closure O)
    {f : Z → F} (hf : ContinuousOn f U) {C : Set F} (hC : IsClosed C)
    (hOff : MapsTo f O C) : MapsTo f U C := by
  intro z hz
  have : NeBot (𝓝[O] z) := mem_closure_iff_nhdsWithin_neBot.mp (hDense hz)
  apply hC.mem_of_tendsto ((hf z hz).mono hOU)
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact hOff hy

private theorem limit_from_dense_bounds {Z F : Type*} [TopologicalSpace Z]
    [NormedAddCommGroup F] [CompleteSpace F] {U O : Set Z}
    (hOU : O ⊆ U) (hDense : U ⊆ closure O)
    (f : ℕ → Z → F) (hCont : ∀ n, ContinuousOn (f n) U) (g : O → F)
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hBounds : ∀ n (x : O), ‖f n x.val - g x‖ ≤ ε n) :
    ∃ u : Z → F, ContinuousOn u U ∧ TendstoUniformlyOn f u atTop U ∧
      (∀ x : O, u x.val = g x) ∧ ∀ n z, z ∈ U → ‖f n z - u z‖ ≤ ε n := by
  classical
  have hPair (n m : ℕ) : MapsTo (fun z => dist (f n z) (f m z)) U (Iic (ε n + ε m)) := by
    have hDist : ContinuousOn (fun z => dist (f n z) (f m z)) U := by
      simpa only [dist_eq_norm, Pi.sub_apply] using ((hCont n).sub (hCont m)).norm
    apply closed_value_on_dense hOU hDense hDist isClosed_Iic
    intro z hz
    exact (dist_triangle (f n z) (g ⟨z,hz⟩) (f m z)).trans
      (add_le_add (by simpa only [dist_eq_norm] using hBounds n ⟨z,hz⟩)
        (by rw [dist_comm, dist_eq_norm]; exact hBounds m ⟨z,hz⟩))
  have hCauchy : UniformCauchySeqOn f atTop U := by
    apply Metric.uniformCauchySeqOn_iff.mpr
    intro r hr
    obtain ⟨N,hN⟩ := eventually_atTop.mp
      (hε.eventually (Iio_mem_nhds (half_pos hr)))
    refine ⟨N, fun n hn m hm z hz => ?_⟩
    have hBound : dist (f n z) (f m z) ≤ ε n + ε m := hPair n m hz
    apply hBound.trans_lt
    have hn' : ε n < r/2 := hN n hn
    have hm' : ε m < r/2 := hN m hm
    linarith
  have hPoint (z : Z) : ∃ a : F, z ∈ U → Tendsto (fun n => f n z) atTop (𝓝 a) := by
    by_cases hz : z ∈ U
    · obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete (hCauchy.cauchySeq hz)
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h => (hz h).elim⟩
  choose u hu using hPoint
  have hUnif := hCauchy.tendstoUniformlyOn_of_tendsto hu
  refine ⟨u, hUnif.continuousOn (Eventually.of_forall hCont).frequently, hUnif, ?_, ?_⟩
  · intro z
    have hdist : dist (u z.val) (g z) ≤ (0 : ℝ) :=
      le_of_tendsto_of_tendsto ((hu z.val (hOU z.property)).dist tendsto_const_nhds) hε
        (Eventually.of_forall fun n => by simpa only [dist_eq_norm] using hBounds n z)
    exact dist_eq_zero.mp (le_antisymm hdist dist_nonneg)
  · intro n z hz
    have hdist : dist (f n z) (u z) ≤ ε n + 0 :=
      le_of_tendsto_of_tendsto (tendsto_const_nhds.dist (hu z hz))
        (tendsto_const_nhds.add hε) (Eventually.of_forall fun m => hPair n m hz)
    simpa only [dist_eq_norm, add_zero] using hdist

private theorem dense_error_where_nonzero {Z F : Type*} [TopologicalSpace Z]
    [NormedAddCommGroup F] {U O : Set Z} (hOU : O ⊆ U) (hDense : U ⊆ closure O)
    {a : Z → ℝ} (ha : ContinuousOn a U) {f g : Z → F}
    (hf : ContinuousOn f U) (hg : ContinuousOn g U) {ε : ℝ}
    (hoff : ∀ z ∈ O, a z ≠ 0 → ‖f z - g z‖ ≤ ε)
    (z : Z) (hz : z ∈ U) (hn : a z ≠ 0) :
    ‖f z - g z‖ ≤ ε := by
  have : NeBot (𝓝[O] z) := mem_closure_iff_nhdsWithin_neBot.mp (hDense hz)
  have hOpen : IsOpen ({(0 : ℝ)}ᶜ : Set ℝ) := isClosed_singleton.isOpen_compl
  have hne : ∀ᶠ x in 𝓝[O] z, a x ≠ 0 :=
    ((ha z hz).mono hOU).eventually (hOpen.mem_nhds hn)
  have hCont : ContinuousOn (fun x => ‖f x - g x‖) U := (hf.sub hg).norm
  apply le_of_tendsto ((hCont z hz).mono hOU)
  filter_upwards [self_mem_nhdsWithin, hne] with x hx hxne
  exact hoff x hx hxne

private theorem model_su_closed : IsClosed {a : ModelEnd | OriginalSU2 a} := by
  have hEval (v : SU2Model) : Continuous (fun a : ModelEnd => modelOp a v) :=
    (continuous_eval_const v).comp (ASDAdjoint.FrobeniusEnd.operatorEquiv SU2Model).continuous
  have hDet (v w : SU2Model) :
      Continuous (fun a : ModelEnd => determinantPair (modelOp a v) (modelOp a w)) := by
    have hCoord (r : SU2Model) (i : Fin 2) : Continuous (fun a : ModelEnd => modelOp a r i) :=
      (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin 2 => ℂ) i).continuous.comp (hEval r)
    exact ((hCoord v 0).mul (hCoord w 1)).sub ((hCoord v 1).mul (hCoord w 0))
  have hEq : {a : ModelEnd | OriginalSU2 a} =
      (⋂ v : SU2Model, ⋂ w : SU2Model,
        {a | inner ℂ (modelOp a v) (modelOp a w) = inner ℂ v w}) ∩
      (⋂ v : SU2Model, ⋂ w : SU2Model,
        {a | determinantPair (modelOp a v) (modelOp a w) = determinantPair v w}) := by
    ext a
    simp only [OriginalSU2, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
  rw [hEq]
  exact (isClosed_iInter fun v => isClosed_iInter fun w =>
    isClosed_eq ((hEval v).inner (hEval w)) continuous_const).inter
    (isClosed_iInter fun v => isClosed_iInter fun w =>
      isClosed_eq (hDet v w) continuous_const)

private theorem projected_norm_lower {a b : ModelEnd} (hb : OriginalSU2 b)
    (hNear : ‖a - b‖ ≤ (1/4 : ℝ)) :
    (3/4 : ℝ) ≤ ‖project a‖ := by
  have hFixed : project b = b := (actual_su2_is_fixed b hb).2
  have hB : ‖b‖ = 1 := unitary_frobenius_norm b hb.1
  have hDiff : ‖project a - project b‖ ≤ (1/4 : ℝ) := by
    rw [← map_sub]
    exact (project_contracts (a-b)).trans hNear
  have hTri := norm_sub_norm_le (project b) (project a)
  rw [hFixed, hB, norm_sub_rev] at hTri
  rw [hFixed] at hDiff
  linarith


set_option linter.style.haveILetI false in
set_option maxHeartbeats 2300000 in
theorem the_same_original_cutoff_partition_gives_a_single_orbifold_smooth_gauge_sequence :
    expectedType.{u} := by
  classical
  intro K disk ν omega S G M E H V X Y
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
  intro Z Chart origin regular ordCoord domain base endFrame ofOp read op deck U Φ liftRead value
    I adj trace skew removeTrace twoDet SU d δ D hν hGeo i B W η hChart hLoc hEta hOne hLiftLoc f hf
  let C := S.atlas.charts
  let O (s : Completion.Surface disk) : Set Z := ASDAdjoint.OffAxisSource (G := G) ν (C s).chart
  let pc (s : Completion.Surface disk) (z : O s) := ASDAdjoint.coverPoint ν (C s).chart z
  have hFrame (s : Completion.Surface disk) (z : O s) (a : Y (pc s z)) :
      frameEnd ((C s).unitaryFrame z) a = liftRead s z a :=
    frameEnd_value ((C s).unitaryFrame z) a
  have hLiftOp (s : Completion.Surface disk) (z : O s) (p : Y (pc s z)) :
      op (liftRead s z p) = ((C s).unitaryFrame z).conjStarAlgEquiv
        (ASDAdjoint.FrobeniusEnd.toEnd (E.Fiber (pc s z)) p) := by
    rw [← hFrame s z p]
    rfl
  have hDescend (j n : ℕ) :=
    OriginalASDCompactEndChartValuesDescendToTheSameGlobalSection.the_same_compact_end_values_descend_and_extend_over_every_actual_cover
      S hν hGeo (i j) (B j) (W j) (hChart j).1 (hChart j).2.1 (hChart j).2.2.1
      (hChart j).2.2.2.1 (hChart j).2.2.2.2 (f j n) (hf j n).1
      (hf j n).2.1 (hf j n).2.2.1 (hf j n).2.2.2
  choose T hK hKW hTSmooth hZero hRead hLiftExists using hDescend
  have hAllLift (s : Completion.Surface disk) (j n : ℕ) := hLiftExists j n s
  choose TL hTLSmooth hTLZero hTLOp hTLDeck using hAllLift
  have hTLRead (s : Completion.Surface disk) (j n : ℕ) (z : O s) :
      TL s j n z.val = liftRead s z (T j n (pc s z)) := by
    apply (ASDAdjoint.FrobeniusEnd.operatorEquiv V).injective
    change op (TL s j n z.val) = op (liftRead s z (T j n (pc s z)))
    rw [hLiftOp s z]
    apply ContinuousLinearMap.ext
    intro v
    exact hTLOp s j n z v
  refine ⟨T, TL, ?_, ?_, ?_⟩
  · intro j n
    refine ⟨hK j n,hKW j n,hTSmooth j n,hZero j n,?_⟩
    intro x hx q h
    obtain ⟨hval,hdist⟩ := hRead j n x hx q h
    refine ⟨hval, fun p => ?_⟩
    rw [← hval]
    exact hdist p
  · intro s j n
    exact ⟨hTLSmooth s j n,hTLRead s j n,hTLDeck s j n⟩

  intro u select ε hε hεLim hError raw rawL
  let inc : M → Completion.Ambient disk := Subtype.val
  let ηM (j : ℕ) (q : M) := η j (inc q)
  let WM (j : ℕ) : Set M := inc ⁻¹' W j
  let ηL (s : Completion.Surface disk) (j : ℕ) (z : Z) := η j (Φ s z)
  let selT (n j : ℕ) (q : M) := T j (select j n) q
  let selL (s : Completion.Surface disk) (n j : ℕ) (z : Z) := TL s j (select j n) z
  have hInc : Continuous inc := continuous_subtype_val
  have hIncSmooth : ContMDiff (𝓡 4) (𝓡 4) ∞ inc :=
    contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen)
  have hSuppM (j : ℕ) : tsupport (ηM j) ⊆ inc ⁻¹' tsupport (η j) :=
    smooth_support_pullback hInc (η j)
  have hLocM : LocallyFinite (fun j => tsupport (ηM j)) :=
    (hLoc.preimage_continuous hInc).subset hSuppM
  have hDataM (n j : ℕ) :
      IsOpen (WM j) ∧ tsupport (ηM j) ⊆ WM j ∧ ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (ηM j) ∧
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,X)) ∞
        (fun q => (⟨q,selT n j q⟩ : TotalSpace X Y)) (WM j) := by
    have hSmooth : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,X)) ∞
        (fun q => (⟨q,selT n j q⟩ : TotalSpace X Y)) := hTSmooth j (select j n)
    exact ⟨(hChart j).2.2.1.preimage hInc,
      (hSuppM j).trans (preimage_mono (hEta j).2.2.1),
      (hEta j).1.comp hIncSmooth, hSmooth.contMDiffOn⟩
  have hNonM (j : ℕ) (q : M) : 0 ≤ ηM j q := (hEta j).2.2.2.1 (inc q)
  have hOneM (q : M) : ∑ᶠ j, ηM j q = 1 := hOne (inc q)
  have hRawError (n : ℕ) (q : M) : ‖raw n q - value u q‖ ≤ ε n :=
    weighted_bound (fun j => ηM j q) (fun j => selT n j q) (value u q) (ε n)
      (fun j => hNonM j q) (hOneM q) (fun j hj => hError j n q hj)
  have hOrdFrame (a q : M) (h : q ∈ (endFrame a).baseSet) (p : Y q) :
      (endFrame a).continuousLinearEquivAt ℝ q h p = frameEnd (H.unitaryFrame a q h) p := by
    apply (ASDAdjoint.FrobeniusEnd.operatorEquiv V).injective
    change op ((endFrame a).continuousLinearEquivAt ℝ q h p) =
      (H.unitaryFrame a q h).conjStarAlgEquiv (ASDAdjoint.FrobeniusEnd.toEnd (E.Fiber q) p)
    exact H.frame_conjugation a q h p
  have hErrorM (n j : ℕ) (a q : M) (h : q ∈ (endFrame a).baseSet) (hη : ηM j q ≠ 0) :
      ‖(endFrame a).continuousLinearEquivAt ℝ q h (selT n j q) -
        (endFrame a).continuousLinearEquivAt ℝ q h (value u q)‖ ≤ ε n := by
    rw [hOrdFrame a q h, hOrdFrame a q h, ← map_sub, frameEnd_norm]
    exact hError j n q hη


  have hOpenU (s : Completion.Surface disk) : IsOpen (U s) := (C s).uniformizing_open
  have hOsub (s : Completion.Surface disk) : O s ⊆ U s := fun _ hz => hz.1
  have hDense (s : Completion.Surface disk) : U s ⊆ closure (O s) := by
    obtain ⟨_,hClosure,_,_,_,_,_,_,_,_⟩ :=
      OriginalASDNormalCoverHasItsActualSmoothMetricDensity.the_same_original_normal_cover_metric_extends_with_its_positive_physical_density
        S hGeo s
    change closure (O s) = closure (U s) at hClosure
    rw [hClosure]
    exact subset_closure
  have hDataL (s : Completion.Surface disk) (n j : ℕ) :
      ContDiffOn ℝ ∞ (ηL s j) (U s) ∧ ContDiffOn ℝ ∞ (selL s n j) (U s) :=
    ⟨((hEta j).2.2.2.2 s).1,hTLSmooth s j (select j n)⟩
  have hRawLSmooth (s : Completion.Surface disk) (n : ℕ) :
      ContDiffOn ℝ ∞ (rawL s n) (U s) :=
    (lifted_weighted_sum (U s) (hOpenU s) (ηL s) (selL s n) (hLiftLoc s) (hDataL s n)).1
  have hEtaLC (s : Completion.Surface disk) (j : ℕ) : ContinuousOn (ηL s j) (U s) :=
    ((hEta j).2.2.2.2 s).1.continuousOn
  have hWeightRead (s : Completion.Surface disk) (n j : ℕ) (z : O s) :
      ηL s j z.val • selL s n j z.val = liftRead s z (ηM j (pc s z) • selT n j (pc s z)) := by
    have h := hTLRead s j (select j n) z
    change ηM j (pc s z) • selL s n j z.val =
      liftRead s z (ηM j (pc s z) • selT n j (pc s z))
    rw [show selL s n j z.val = liftRead s z (selT n j (pc s z)) from h,
      ← hFrame s z, ← hFrame s z, map_smul]
  have hRawLRead (s : Completion.Surface disk) (n : ℕ) (z : O s) :
      rawL s n z.val = liftRead s z (raw n (pc s z)) := by
    let q := pc s z
    let F := frameEnd ((C s).unitaryFrame z)
    have hFinite := weighted_finite_support ηM hLocM q (fun j => selT n j q)
    calc
      rawL s n z.val = ∑ᶠ j, F (ηM j q • selT n j q) := by
        change (∑ᶠ j, ηL s j z.val • selL s n j z.val) = ∑ᶠ j, F (ηM j q • selT n j q)
        apply finsum_congr
        intro j
        exact (hWeightRead s n j z).trans (hFrame s z (ηM j q • selT n j q)).symm
      _ = F (raw n q) := (F.toAddMonoidHom.map_finsum hFinite).symm
      _ = liftRead s z (raw n q) := hFrame s z (raw n q)
  let offValue (s : Completion.Surface disk) (z : O s) := liftRead s z (value u (pc s z))
  have hOffError (s : Completion.Surface disk) (n : ℕ) (z : O s) :
      ‖rawL s n z.val - offValue s z‖ ≤ ε n := by
    change ‖rawL s n z.val - liftRead s z (value u (pc s z))‖ ≤ ε n
    rw [hRawLRead s n z, ← hFrame s z, ← hFrame s z, ← map_sub, frameEnd_norm]
    exact hRawError n (pc s z)
  letI : CompleteSpace X := FiniteDimensional.complete ℝ X
  have hLimit (s : Completion.Surface disk) :=
    limit_from_dense_bounds (hOsub s) (hDense s) (rawL s)
      (fun n => (hRawLSmooth s n).continuousOn) (offValue s) ε hεLim (hOffError s)
  choose uL huL hUnif hLimitRead hRawLError using hLimit
  have hOffSU (s : Completion.Surface disk) (z : O s) : SU (offValue s z) := by
    let q := pc s z
    let e := (C s).unitaryFrame z
    have hGauge := actual_su_in_unitary_frame e (E.bundle.determinant q.val)
      (E.bundle.determinant_nonzero q.val) (u.map q) (u.hermitian q) (u.determinant q)
    have hEval (v : V) : op (offValue s z) v = e (u.map q (e.symm v)) := by
      exact congrArg (fun A : V →L[ℂ] V => A v) (hLiftOp s z (value u q))
    refine ⟨?_,?_⟩
    · intro v w
      change inner ℂ (op (offValue s z) v) (op (offValue s z) w) = inner ℂ v w
      rw [hEval v,hEval w]
      exact hGauge.1 v w
    · intro v w
      change determinantPair (op (offValue s z) v) (op (offValue s z) w) = determinantPair v w
      rw [hEval v,hEval w]
      exact hGauge.2 v w
  have hSU (s : Completion.Surface disk) (z : Z) (hz : z ∈ U s) : SU (uL s z) := by
    change uL s z ∈ {a : ModelEnd | OriginalSU2 a}
    apply closed_value_on_dense (hOsub s) (hDense s) (huL s) model_su_closed ?_ hz
    intro x hx
    rw [show uL s x = offValue s ⟨x,hx⟩ from hLimitRead s ⟨x,hx⟩]
    exact hOffSU s ⟨x,hx⟩
  have hEachLError (n : ℕ) (s : Completion.Surface disk) (j : ℕ)
      (z : Z) (hz : z ∈ U s) (hη : ηL s j z ≠ 0) :
      ‖selL s n j z - uL s z‖ ≤ ε n := by
    apply dense_error_where_nonzero (hOsub s) (hDense s) (hEtaLC s j)
      (hDataL s n j).2.continuousOn (huL s) ?_ z hz hη
    intro x hx hxη
    let x₀ : O s := ⟨x,hx⟩
    change ‖selL s n j x₀.val - uL s x₀.val‖ ≤ ε n
    rw [show selL s n j x₀.val = liftRead s x₀ (selT n j (pc s x₀)) from
      hTLRead s j (select j n) x₀, hLimitRead s x₀]
    change ‖liftRead s x₀ (selT n j (pc s x₀)) - liftRead s x₀ (value u (pc s x₀))‖ ≤ ε n
    rw [← hFrame s x₀, ← hFrame s x₀, ← map_sub, frameEnd_norm]
    exact hError j n (pc s x₀) hxη


  have hOffPatch (n : ℕ) (s : Completion.Surface disk) (j : ℕ) (z : O s) (v : V) :
      op (ηL s j z.val • selL s n j z.val) v =
        (C s).unitaryFrame z
          (ASDAdjoint.FrobeniusEnd.toEnd (E.Fiber (pc s z))
            (ηM j (pc s z) • selT n j (pc s z)) (((C s).unitaryFrame z).symm v)) := by
    rw [hWeightRead s n j z]
    exact congrArg (fun A : V →L[ℂ] V => A v)
      (hLiftOp s z (ηM j (pc s z) • selT n j (pc s z)))
  have hDeckPatch (n : ℕ) (s : Completion.Surface disk) (j : ℕ)
      (k : ℤ) (z : Z) (hz : z ∈ U s) (v : V) :
      op (ηL s j (ASDAdjoint.deckCoordinates ν k z) •
        selL s n j (ASDAdjoint.deckCoordinates ν k z)) v =
        ASDAdjoint.deckUnitaryAction ν (C s).ell k
          (op (ηL s j z • selL s n j z) (ASDAdjoint.deckUnitaryAction ν (C s).ell (-k) v)) := by
    let w := ASDAdjoint.deckUnitaryAction ν (C s).ell (-k) v
    let z' := ASDAdjoint.deckCoordinates ν k z
    have hEtaDeck : ηL s j z' = ηL s j z := ((hEta j).2.2.2.2 s).2 k hz
    have hScale (a : ℝ) (T : X) (x : V) : op (a • T) x = a • op T x := rfl
    obtain ⟨e,he,_⟩ := deck_action_has_unitary_frame ν (C s).ell k
    calc
      _ = ηL s j z • ASDAdjoint.deckUnitaryAction ν (C s).ell k (op (selL s n j z) w) := by
        change op (ηL s j z' • selL s n j z') v = _
        rw [hScale,hEtaDeck]
        exact congrArg (fun y : V => ηL s j z • y) (hTLDeck s j (select j n) k z hz v)
      _ = _ := by
        change ηL s j z • ASDAdjoint.deckUnitaryAction ν (C s).ell k (op (selL s n j z) w) =
          ASDAdjoint.deckUnitaryAction ν (C s).ell k (op (ηL s j z • selL s n j z) w)
        rw [hScale,← he (op (selL s n j z) w),← he (ηL s j z • op (selL s n j z) w)]
        exact (e.toContinuousLinearEquiv.toContinuousLinearMap.map_smul_of_tower
          (ηL s j z) (op (selL s n j z) w)).symm

  obtain ⟨P,R,proj,ret,hP,hR,hRetRead,hPatch⟩ :=
    OriginalASDActualLocallyFiniteEndPatchIsOneSmoothGauge.the_same_actual_locally_finite_end_patch_gives_one_smooth_orbifold_gauge
      S
  have hPCanon : P = project :=
    ContinuousLinearMap.ext (fun a => (hP a).trans (project_formula a).symm)
  have hRCanon : R = retract := by
    funext a
    simpa only [hPCanon,retract] using hR a
  have hGlobal (n : ℕ) :=
    hPatch ηM WM (selT n) hLocM (hDataM n) hNonM hOneM u (fun _ => ε n)
      (fun _ => ⟨(hε n).1,(hε n).2.trans_lt (by norm_num)⟩) (hErrorM n)
      ηL (fun s => selL s n) uL hLiftLoc (fun s j => hDataL s n j)
      (fun s j z => (hEta j).2.2.2.1 (Φ s z)) (fun s z _ => hOne (Φ s z)) hSU
      (fun s j z hz hn => (hEachLError n s j z hz hn).trans (hε n).2)
      (hOffPatch n) (hDeckPatch n)
  have hGauge (n : ℕ) := (hGlobal n).2.2.2.2
  choose v hOrb hForward hInverse using hGauge
  have hStored (n : ℕ) (q : M) :
      value (ASDWeightedGauge.ContinuousGauge.ofSmooth E (v n)) q = ret q (raw n q) :=
    hForward n q
  have hCoverRet (s : Completion.Surface disk) (z : O s) (a : Y (pc s z)) :
      liftRead s z (ret (pc s z) a) = R (liftRead s z a) := by
    let q := pc s z
    let hq : q ∈ (endFrame q).baseSet := mem_baseSet_trivializationAt X Y q
    let e := H.unitaryFrame q q hq
    let F := (C s).unitaryFrame z
    let L := (endFrame q).continuousLinearEquivAt ℝ q hq
    let move := e.symm.trans F
    have hChange (t : Y q) :
        liftRead s z t = conjugation move.toContinuousLinearEquiv (L t) :=
      compare_unitary_frames e F (ASDAdjoint.FrobeniusEnd.toEnd (E.Fiber q) t)
        (L t) (liftRead s z t) (H.frame_conjugation q q hq t) (hLiftOp s z t)
    calc
      _ = conjugation move.toContinuousLinearEquiv (L (ret q a)) := hChange (ret q a)
      _ = conjugation move.toContinuousLinearEquiv (R (L a)) :=
        congrArg (conjugation move.toContinuousLinearEquiv) ((hRetRead q q hq a).2)
      _ = R (conjugation move.toContinuousLinearEquiv (L a)) := by
        rw [hRCanon]
        exact (model_retraction_commutes move (L a)).2.symm
      _ = _ := congrArg R (hChange a).symm
  have hProjBound (s : Completion.Surface disk) (n : ℕ) (z : Z) (hz : z ∈ U s) :
      (3/4 : ℝ) ≤ ‖P (rawL s n z)‖ := by
    rw [hPCanon]
    exact projected_norm_lower (hSU s z hz) ((hRawLError s n z hz).trans (hε n).2)
  have hRetSmooth (s : Completion.Surface disk) (n : ℕ) :
      ContDiffOn ℝ ∞ (R ∘ rawL s n) (U s) := by
    rw [hRCanon]
    apply retract_smooth.comp (hRawLSmooth s n)
    intro z hz
    change project (rawL s n z) ≠ 0
    rw [← hPCanon]
    exact norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 3/4).trans_le (hProjBound s n z hz))
  have hDirection (i : Fin 4) : d i = direction i := by
    apply PiLp.ext
    intro j
    by_cases h : j = i <;> simp [d, direction, h]
  have hDerivWord (word : List (Fin 4)) (f : Z → X) : D word f = wordDeriv word f := by
    induction word with
    | nil => rfl
    | cons i word ih =>
        change δ i (D word f) = directionDeriv i (wordDeriv word f)
        rw [ih]
        funext z
        change fderiv ℝ (wordDeriv word f) z (d i) =
          fderiv ℝ (wordDeriv word f) z (direction i)
        rw [hDirection i]
  refine ⟨P,R,v,uL,hP,hR,fun n => ⟨(hGlobal n).1,hOrb n⟩,hRawError,?_,?_,?_⟩
  · intro n a q h L r
    have hV := (hRetRead a q h (raw n q)).2
    refine ⟨?_,?_⟩
    · change L (value (ASDWeightedGauge.ContinuousGauge.ofSmooth E (v n)) q) = R (L (raw n q))
      rw [hStored n q]
      exact hV
    · have hPin : L.symm r = ret q (raw n q) := by
        change L.symm (R (L (raw n q))) = ret q (raw n q)
        rw [← hV, L.symm_apply_apply]
      rw [hPin]
      exact hInverse n q
  · intro s
    exact ⟨huL s,hSU s,hLimitRead s,hUnif s⟩
  · intro s n
    refine ⟨hRawLSmooth s n,hRetSmooth s n,fun z hz => ⟨hRawLError s n z hz,hProjBound s n z hz⟩,
      ?_,?_⟩
    · intro word z hz
      simp only [hDerivWord]
      exact (hGlobal n).2.2.2.1 s word z hz
    · intro z
      rw [hRawLRead s n z, hStored n (pc s z)]
      exact (hCoverRet s z (raw n (pc s z))).symm

end KnotHolonomy.ProofExecution20261113.OriginalASDOnePartitionGivesTheSameSmoothNormalizedGauges
