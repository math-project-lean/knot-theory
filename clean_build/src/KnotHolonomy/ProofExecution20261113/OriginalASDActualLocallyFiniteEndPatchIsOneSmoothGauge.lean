import KnotHolonomy.ProofExecution20261113.OriginalASDEndRetractionGivesItsActualSmoothGauge
import KnotHolonomy.ProofExecution20261113.OriginalASDEndFrobeniusHasItsSmoothEquivariantSU2Retraction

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
namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualLocallyFiniteEndPatchIsOneSmoothGauge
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
  let op := ASDAdjoint.FrobeniusEnd.toEnd V;
  let ofOp := (ASDAdjoint.FrobeniusEnd.operatorEquiv V).symm;
  let I : X := ofOp (ContinuousLinearMap.id ℂ V);
  let adj := fun a : X => ofOp (op a).adjoint;
  let trace := ASDAdjoint.FrobeniusEnd.trace V;
  let skew := fun a : X => (1/2 : ℝ) • (a - adj a);
  let removeTrace := fun a : X => a - (((trace a) / 2 : ℂ) • I);
  let conj := fun (U : V ≃ₗᵢ[ℂ] V) (a : X) =>
    ofOp (U.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((op a).comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap));
  let frame := fun (a : M) => trivializationAt X Y a;
  let read := fun (a q : M) (hq : q ∈ (frame a).baseSet) => (frame a).continuousLinearEquivAt ℝ q hq;
  let twoDet := fun (v w : V) => v 0 * w 1 - v 1 * w 0;
  let SU := fun a : X =>
    (∀ v w : V, inner ℂ (op a v) (op a w) = inner ℂ v w) ∧
    ∀ v w : V, twoDet (op a v) (op a w) = twoDet v w;
  let d := fun j : Fin 4 => EuclideanSpace.single j (1 : ℝ);
  let δ := fun (j : Fin 4) (v : Model 4 → X) z => fderiv ℝ v z (d j);
  let δword := fun (word : List (Fin 4)) (v : Model 4 → X) => word.foldr δ v;
  ∃ (P : X →L[ℝ] X) (R : X → X) (proj : ∀ q, Y q → Y q) (ret : ∀ q, Y q → Y q),
    (∀ a, P a = ((trace a).re / 2) • I + removeTrace (skew a)) ∧
    (∀ a, R a = (‖P a‖)⁻¹ • P a) ∧
    (∀ (a q : M) (h : q ∈ (frame a).baseSet) (t : Y q),
      read a q h (proj q t) = P (read a q h t) ∧
      read a q h (ret q t) = R (read a q h t)) ∧
    ∀ (η : ℕ → M → ℝ) (U : ℕ → Set M) (T : ℕ → ∀ q, Y q),
      LocallyFinite (fun i => tsupport (η i)) →
      (∀ i, IsOpen (U i) ∧ tsupport (η i) ⊆ U i ∧
        ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (η i) ∧
        ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, X)) ∞
          (fun q => (⟨q, T i q⟩ : TotalSpace X Y)) (U i)) →
      (∀ i q, 0 ≤ η i q) → (∀ q, ∑ᶠ i, η i q = (1 : ℝ)) →
      ∀ (u : ASDWeightedGauge.ContinuousGauge E) (ε : M → ℝ),
        (∀ q, 0 ≤ ε q ∧ ε q < (1/2 : ℝ)) →
        (∀ i (a q : M) (hq : q ∈ (frame a).baseSet), η i q ≠ 0 →
          ‖read a q hq (T i q) - read a q hq (show Y q from (u.map q).toContinuousLinearMap)‖ ≤ ε q) →
        let chart := fun s : Completion.Surface disk => S.atlas.charts s;
        let liftU := fun s : Completion.Surface disk => ASDGeometry.uniformizingSource G ν (chart s).chart;
        ∀ (ηL : Completion.Surface disk → ℕ → Model 4 → ℝ)
          (TL : Completion.Surface disk → ℕ → Model 4 → X)
          (uL : Completion.Surface disk → Model 4 → X),
          (∀ s z, z ∈ liftU s → ∃ J₀ : Finset ℕ, ∀ᶠ y in 𝓝 z, ∀ i ∉ J₀, ηL s i y = 0) →
          (∀ s i, ContDiffOn ℝ ∞ (ηL s i) (liftU s) ∧ ContDiffOn ℝ ∞ (TL s i) (liftU s)) →
          (∀ s i z, 0 ≤ ηL s i z) → (∀ s z, z ∈ liftU s → ∑ᶠ i, ηL s i z = (1 : ℝ)) →
          (∀ s z, z ∈ liftU s → SU (uL s z)) →
          (∀ s i z, z ∈ liftU s → ηL s i z ≠ 0 → ‖TL s i z - uL s z‖ ≤ (1/4 : ℝ)) →
          (∀ s i (z : ASDAdjoint.OffAxisSource (G := G) ν (chart s).chart) (v : V),
            op (ηL s i z.val • TL s i z.val) v =
              let q := ASDAdjoint.coverPoint ν (chart s).chart z;
              (chart s).unitaryFrame z
                (ASDAdjoint.FrobeniusEnd.toEnd (E.Fiber q) (η i q • T i q) (((chart s).unitaryFrame z).symm v))) →
          (∀ s i (k : ℤ) (z : Model 4), z ∈ liftU s → ∀ v : V,
            op (ηL s i (ASDAdjoint.deckCoordinates ν k z) •
              TL s i (ASDAdjoint.deckCoordinates ν k z)) v =
              ASDAdjoint.deckUnitaryAction ν (chart s).ell k
                (op (ηL s i z • TL s i z) (ASDAdjoint.deckUnitaryAction ν (chart s).ell (-k) v))) →
          let assembled := fun q : M => ∑ᶠ i, η i q • T i q;
          let lifted := fun (s : Completion.Surface disk) (z : Model 4) => ∑ᶠ i, ηL s i z • TL s i z;
          ASDWeightedGauge.SmoothEndSection E H assembled ∧
          (∀ (a q : M) (hq : q ∈ (frame a).baseSet),
            ‖read a q hq (assembled q) -
              read a q hq (show Y q from (u.map q).toContinuousLinearMap)‖ ≤ ε q) ∧
          (∀ s, ContDiffOn ℝ ∞ (lifted s) (liftU s)) ∧
          (∀ s word z, z ∈ liftU s → δword word (lifted s) z =
            ∑ᶠ i, δword word (fun v => ηL s i v • TL s i v) z) ∧
          ∃ v : ASDConfiguration.SmoothGauge E,
            ASDWeightedGauge.OrbifoldSmoothGauge E S.atlas v ∧
            (∀ q, (v.map q).toContinuousLinearMap = ASDAdjoint.FrobeniusEnd.toEnd (E.Fiber q) (ret q (assembled q))) ∧
            (∀ q, (v.map q).symm.toContinuousLinearMap =
              (ASDAdjoint.FrobeniusEnd.toEnd (E.Fiber q) (ret q (assembled q))).adjoint)


private abbrev ModelEnd := ASDWeightedGauge.EndModel
private abbrev ModelSU := SU2Model

open private alternating_pair_in_unitary_frame deck_action_has_unitary_frame from
  KnotHolonomy.ProofExecution20261113.OriginalASDEndRetractionGivesItsActualSmoothGauge

open private determinantPair from
  KnotHolonomy.ProofExecution20261113.OriginalASDEndFrobeniusHasItsSmoothEquivariantSU2Retraction

private theorem weighted_finite_support {A : Type*} [TopologicalSpace A]
    {W : Type*} [AddCommMonoid W] [Module ℝ W]
    (η : ℕ → A → ℝ) (hη : LocallyFinite (fun i => tsupport (η i))) (x : A)
    (T : ℕ → W) : (Function.support (fun i => η i x • T i)).Finite := by
  apply (hη.point_finite x).subset
  intro i hi
  apply subset_tsupport (η i)
  intro hzero
  exact hi (by simp only [hzero,zero_smul])

private theorem lifted_weighted_finite_support (η : ℕ → Model 4 → ℝ)
    (T : ℕ → Model 4 → ModelEnd) (z : Model 4)
    (h : ∃ t : Finset ℕ, ∀ᶠ y in 𝓝 z, ∀ i ∉ t, η i y = 0) :
    (Function.support (fun i => η i z • T i z)).Finite := by
  classical
  obtain ⟨t,ht⟩ := h
  apply t.finite_toSet.subset
  intro i hi
  by_contra hn
  exact hi (by simp [ht.self_of_nhds i hn])

private theorem weighted_bound {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (η : ℕ → ℝ) (F : ℕ → W) (center : W) (r : ℝ)
    (hη : ∀ i, 0 ≤ η i) (hone : ∑ᶠ i, η i = 1)
    (hF : ∀ i, η i ≠ 0 → ‖F i - center‖ ≤ r) :
    ‖(∑ᶠ i, η i • F i) - center‖ ≤ r := by
  have hb : (∑ᶠ i, η i • F i) ∈ Metric.closedBall center r :=
    (convex_closedBall center r).finsum_mem hη hone
      (fun i hi => by simpa only [Metric.mem_closedBall,dist_eq_norm] using hF i hi)
  simpa only [Metric.mem_closedBall,dist_eq_norm] using hb

private abbrev direction (j : Fin 4) : Model 4 := EuclideanSpace.single j (1 : ℝ)

private def directionDeriv (j : Fin 4) (f : Model 4 → ModelEnd) : Model 4 → ModelEnd :=
  fun z => fderiv ℝ f z (direction j)

private def wordDeriv (word : List (Fin 4)) (f : Model 4 → ModelEnd) : Model 4 → ModelEnd :=
  word.foldr directionDeriv f

private theorem wordDeriv_eventuallyEq {z : Model 4} {f g : Model 4 → ModelEnd}
    (word : List (Fin 4)) (h : f =ᶠ[𝓝 z] g) :
    wordDeriv word f =ᶠ[𝓝 z] wordDeriv word g := by
  induction word with
  | nil => exact h
  | cons j word ih =>
    exact (ih.fderiv (𝕜 := ℝ)).mono (fun y hy =>
      congrArg (fun L : Model 4 →L[ℝ] ModelEnd => L (direction j)) hy)

private theorem wordDeriv_zero (word : List (Fin 4)) :
    wordDeriv word (fun _ => 0) = fun _ => 0 := by
  induction word with
  | nil => rfl
  | cons j word ih =>
    change directionDeriv j (wordDeriv word (fun _ => 0)) = _
    rw [ih]
    funext z
    simp [directionDeriv]

private theorem wordDeriv_smoothAt (word : List (Fin 4)) {f : Model 4 → ModelEnd} {z : Model 4}
    (hf : ContDiffAt ℝ ∞ f z) : ContDiffAt ℝ ∞ (wordDeriv word f) z := by
  induction word with
  | nil => exact hf
  | cons j word ih =>
    change ContDiffAt ℝ ∞ (fun y => fderiv ℝ (wordDeriv word f) y (direction j)) z
    exact (ih.fderiv_right (by simp)).clm_apply contDiffAt_const

private theorem wordDeriv_sum_on (word : List (Fin 4)) (t : Finset ℕ)
    (F : ℕ → Model 4 → ModelEnd) {D : Set (Model 4)} (hD : IsOpen D)
    (hF : ∀ i, ContDiffOn ℝ ∞ (F i) D) :
    ∀ z ∈ D, wordDeriv word (fun y => ∑ i ∈ t, F i y) z =
      ∑ i ∈ t, wordDeriv word (F i) z := by
  induction word with
  | nil => intro z hz; rfl
  | cons j word ih =>
    intro z hz
    have hg : wordDeriv word (fun y => ∑ i ∈ t, F i y) =ᶠ[𝓝 z]
        (fun y => ∑ i ∈ t, wordDeriv word (F i) y) := by
      filter_upwards [hD.mem_nhds hz] with y hy
      exact ih y hy
    change fderiv ℝ (wordDeriv word (fun y => ∑ i ∈ t, F i y)) z (direction j) =
      ∑ i ∈ t, fderiv ℝ (wordDeriv word (F i)) z (direction j)
    rw [hg.fderiv_eq, fderiv_fun_sum (fun i _ =>
      (wordDeriv_smoothAt word ((hF i).contDiffAt (hD.mem_nhds hz))).differentiableAt (by simp))]
    exact map_sum (ContinuousLinearMap.apply ℝ ModelEnd (direction j)) _ _

private theorem lifted_weighted_sum (D : Set (Model 4)) (hD : IsOpen D)
    (η : ℕ → Model 4 → ℝ) (T : ℕ → Model 4 → ModelEnd)
    (hη : ∀ z ∈ D, ∃ t : Finset ℕ, ∀ᶠ y in 𝓝 z, ∀ i ∉ t, η i y = 0)
    (hT : ∀ i, ContDiffOn ℝ ∞ (η i) D ∧ ContDiffOn ℝ ∞ (T i) D) :
    ContDiffOn ℝ ∞ (fun z => ∑ᶠ i, η i z • T i z) D ∧
      ∀ word z, z ∈ D → wordDeriv word (fun y => ∑ᶠ i, η i y • T i y) z =
        ∑ᶠ i, wordDeriv word (fun y => η i y • T i y) z := by
  classical
  let F (i : ℕ) (z : Model 4) := η i z • T i z
  have hF (i : ℕ) : ContDiffOn ℝ ∞ (F i) D := (hT i).1.smul (hT i).2
  have hg (z : Model 4) (hz : z ∈ D) : ∃ t : Finset ℕ,
      (∀ᶠ y in 𝓝 z, ∀ i ∉ t, F i y = 0) ∧
      (fun y => ∑ᶠ i, F i y) =ᶠ[𝓝 z] (fun y => ∑ i ∈ t, F i y) := by
    obtain ⟨t,ht⟩ := hη z hz
    have hzero : ∀ᶠ y in 𝓝 z, ∀ i ∉ t, F i y = 0 := by
      filter_upwards [ht] with y hy i hi
      simp [F,hy i hi]
    refine ⟨t,hzero,?_⟩
    filter_upwards [hzero] with y hy
    exact finsum_eq_sum_of_support_subset _ (fun i hi => by
      by_contra hn
      exact hi (hy i hn))
  refine ⟨?_,?_⟩
  · intro z hz
    obtain ⟨t,_,ht⟩ := hg z hz
    have hs := ContDiffAt.sum (s := t) (fun i _ => (hF i).contDiffAt (hD.mem_nhds hz))
    exact (hs.congr_of_eventuallyEq ht).contDiffWithinAt
  · intro word z hz
    obtain ⟨t,hzero,ht⟩ := hg z hz
    change wordDeriv word (fun y => ∑ᶠ i, F i y) z =
      ∑ᶠ i, wordDeriv word (F i) z
    rw [(wordDeriv_eventuallyEq word ht).self_of_nhds, wordDeriv_sum_on word t F hD hF z hz]
    symm
    refine finsum_eq_sum_of_support_subset _ (fun i hi => ?_)
    by_contra hn
    have h0 : F i =ᶠ[𝓝 z] (fun _ => 0) := by
      filter_upwards [hzero] with y hy
      exact hy i hn
    exact hi ((wordDeriv_eventuallyEq word h0).self_of_nhds.trans (congrFun (wordDeriv_zero word) z))

private theorem determinant_pair_preserved {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] (e : W ≃ₗᵢ[ℂ] ModelSU)
    (D : W [⋀^Fin 2]→L[ℂ] ℂ) (hD : D ≠ 0) (A : W → W)
    (hA : ∀ v w : W, D ![A v,A w] = D ![v,w]) (v w : ModelSU) :
    determinantPair (e (A (e.symm v))) (e (A (e.symm w))) = determinantPair v w := by
  obtain ⟨c,hc⟩ := alternating_pair_in_unitary_frame e D.toAlternatingMap
  have hc₀ : c ≠ 0 := by
    intro hz
    apply hD
    apply ContinuousAlternatingMap.ext
    intro x
    have hx : ![x 0,x 1] = x := by
      funext i
      fin_cases i <;> rfl
    change D.toAlternatingMap x = 0
    rw [← hx,hc,hz,zero_mul]
  apply mul_left_cancel₀ hc₀
  calc
    _ = D.toAlternatingMap ![A (e.symm v),A (e.symm w)] := (hc _ _).symm
    _ = D.toAlternatingMap ![e.symm v,e.symm w] := hA _ _
    _ = c * determinantPair v w := by
      simpa only [e.apply_symm_apply] using hc (e.symm v) (e.symm w)

private def evalEnd {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] [CompleteSpace W] (v : W) :
    ASDAdjoint.FrobeniusEnd W →+ W :=
  ((ContinuousLinearMap.apply ℂ W v).comp
    (ASDAdjoint.FrobeniusEnd.operatorEquiv W).toContinuousLinearMap).toAddMonoidHom

set_option linter.style.haveILetI false in
theorem the_same_actual_locally_finite_end_patch_gives_one_smooth_orbifold_gauge :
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
  intro op ofOp I adj trace skew removeTrace conj frame read twoDet SU d δ δword
  obtain ⟨P,R,proj,ret,hP,hR,_,_,hRead,hNormalize⟩ :=
    OriginalASDEndRetractionGivesItsActualSmoothGauge.the_same_end_frobenius_retraction_descends_to_the_original_smooth_gauge S
  obtain ⟨P₀,_,hP₀,_,_,_,_,_,_,_,_,hNear,_⟩ :=
    OriginalASDEndFrobeniusHasItsSmoothEquivariantSU2Retraction.the_original_end_frobenius_model_has_its_literal_smooth_equivariant_su2_retraction
  have hSame : P = P₀ := ContinuousLinearMap.ext (fun a => (hP a).trans (hP₀ a).symm)
  have nonzero_near (a b : X) (hb : SU b) (hc : ‖a - b‖ < (1 / 2 : ℝ)) : P a ≠ 0 := by
    rw [hSame]
    have hpos : (1 / 2 : ℝ) < ‖P₀ a‖ := hNear a b hb hc
    exact norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans hpos)
  refine ⟨P,R,proj,ret,hP,hR,hRead,?_⟩
  intro η U T hη hT hnon hone u ε hε hClose chart liftU ηL TL uL hηL hTL
    hnonL honeL hSU hCloseL hOff hDeck assembled lifted
  have hWeighted (i : ℕ) : ASDWeightedGauge.SmoothEndSection E H
      (fun q => η i q • T i q) :=
    ((hT i).2.2.1.contMDiffOn (s := U i)).smul_section_of_tsupport
      (hT i).1 (hT i).2.1 (hT i).2.2.2
  have hLoc : LocallyFinite (fun i => {q : M | η i q • T i q ≠ 0}) :=
    hη.subset (fun i q hq => subset_tsupport (η i) (fun hz => hq (by simp [hz])))
  have hAssembled : ASDWeightedGauge.SmoothEndSection E H assembled :=
    ContMDiff.finsum_section_of_locallyFinite hLoc hWeighted
  have hCloseAssembled (a q : M) (hq : q ∈ (frame a).baseSet) :
      ‖read a q hq (assembled q) -
        read a q hq (show Y q from (u.map q).toContinuousLinearMap)‖ ≤ ε q := by
    have hfinite := weighted_finite_support η hη q (fun i => T i q)
    let L : Y q →L[ℝ] X := (read a q hq).toContinuousLinearMap
    change ‖L (∑ᶠ i, η i q • T i q) -
        read a q hq (show Y q from (u.map q).toContinuousLinearMap)‖ ≤ ε q
    have hMap : L (∑ᶠ i, η i q • T i q) = ∑ᶠ i, L (η i q • T i q) :=
      L.toAddMonoidHom.map_finsum hfinite
    rw [hMap]
    simp only [map_smul]
    exact weighted_bound (fun i => η i q) (fun i => read a q hq (T i q))
      _ _ (fun i => hnon i q) (hone q) (fun i hi => hClose i a q hq hi)
  have hLiftOpen (s : Completion.Surface disk) : IsOpen (liftU s) :=
    (chart s).uniformizing_open
  have hs (s : Completion.Surface disk) :=
    lifted_weighted_sum (liftU s) (hLiftOpen s) (ηL s) (TL s) (hηL s) (hTL s)
  have hSmoothL (s : Completion.Surface disk) : ContDiffOn ℝ ∞ (lifted s) (liftU s) := (hs s).1
  have hDerivL (s : Completion.Surface disk) (word : List (Fin 4)) (z : Model 4)
      (hz : z ∈ liftU s) :
      δword word (lifted s) z = ∑ᶠ i, δword word (fun v => ηL s i v • TL s i v) z :=
    (hs s).2 word z hz
  refine ⟨hAssembled,hCloseAssembled,hSmoothL,hDerivL,?_⟩
  have isSU (a q : M) (hq : q ∈ (frame a).baseSet) :
      SU (read a q hq (show Y q from (u.map q).toContinuousLinearMap)) := by
    let e := H.unitaryFrame a q hq
    let A : X := read a q hq (show Y q from (u.map q).toContinuousLinearMap)
    have hFrame (v : V) : op A v = e (u.map q (e.symm v)) := by
      have h := H.frame_conjugation a q hq (show Y q from (u.map q).toContinuousLinearMap)
      exact congrArg (fun F : V →L[ℂ] V => F v) h
    change SU A
    refine ⟨?_,?_⟩
    · intro v w
      rw [hFrame,hFrame,e.inner_map_map]
      change E.Hermitian q (u.map q (e.symm v)) (u.map q (e.symm w)) = _
      rw [u.hermitian]
      exact (e.symm.inner_map_map _ _)
    · intro v w
      rw [hFrame v,hFrame w]
      exact determinant_pair_preserved e (E.bundle.determinant q.val)
        (E.bundle.determinant_nonzero q.val) (fun y => u.map q y) (u.determinant q) v w
  have hAssembledNZ (q : M) : proj q (assembled q) ≠ 0 := by
    let hq : q ∈ (frame q).baseSet := mem_baseSet_trivializationAt X Y q
    have hp := nonzero_near _ _ (isSU q q hq) ((hCloseAssembled q q hq).trans_lt (hε q).2)
    intro hz
    apply hp
    rw [← (hRead q q hq (assembled q)).1,hz,map_zero]
  obtain ⟨v,hv,hvInv,hOrb⟩ := hNormalize assembled hAssembled hAssembledNZ
  refine ⟨v,hOrb ?_,hv,hvInv⟩
  intro s
  let C := chart s
  refine ⟨lifted s,hSmoothL s,?_,?_,?_⟩
  · intro z v
    let q := ASDAdjoint.coverPoint ν C.chart z
    let e := C.unitaryFrame z
    let L : X →+ V := evalEnd v
    let N : Y q →+ V :=
      e.toContinuousLinearEquiv.toContinuousLinearMap.toAddMonoidHom.comp (evalEnd (e.symm v))
    have hFiniteL := lifted_weighted_finite_support (ηL s) (TL s) z.val (hηL s z.val z.property.1)
    have hFinite := weighted_finite_support η hη q (fun i => T i q)
    change L (∑ᶠ i, ηL s i z.val • TL s i z.val) = N (∑ᶠ i, η i q • T i q)
    rw [L.map_finsum hFiniteL,N.map_finsum hFinite]
    exact finsum_congr (fun i => hOff s i z v)
  · intro z hz
    apply nonzero_near (lifted s z) (uL s z) (hSU s z hz)
    have hb := weighted_bound (fun i => ηL s i z) (fun i => TL s i z)
      (uL s z) (1 / 4) (fun i => hnonL s i z) (honeL s z hz)
      (fun i hi => hCloseL s i z hz hi)
    exact hb.trans_lt (by norm_num)
  · intro k z hz v
    obtain ⟨e,he,_⟩ := deck_action_has_unitary_frame ν C.ell k
    let w := ASDAdjoint.deckUnitaryAction ν C.ell (-k) v
    let z' := ASDAdjoint.deckCoordinates ν k z
    let L : X →+ V := evalEnd v
    let N : X →+ V :=
      e.toContinuousLinearEquiv.toContinuousLinearMap.toAddMonoidHom.comp (evalEnd w)
    have hz' : z' ∈ liftU s := C.deck_source k z hz
    have hFinite' := lifted_weighted_finite_support (ηL s) (TL s) z' (hηL s z' hz')
    have hFinite := lifted_weighted_finite_support (ηL s) (TL s) z (hηL s z hz)
    rw [← he]
    change L (∑ᶠ i, ηL s i z' • TL s i z') = N (∑ᶠ i, ηL s i z • TL s i z)
    rw [L.map_finsum hFinite',N.map_finsum hFinite]
    exact finsum_congr (fun i => (hDeck s i k z hz v).trans (he _).symm)

end KnotHolonomy.ProofExecution20261113.OriginalASDActualLocallyFiniteEndPatchIsOneSmoothGauge
