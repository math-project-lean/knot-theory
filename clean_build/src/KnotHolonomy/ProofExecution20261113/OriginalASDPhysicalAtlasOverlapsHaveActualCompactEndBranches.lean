import KnotHolonomy.ProofExecution20261113.OriginalASDAmbientHasOneCountableOrbifoldPartition
import KnotHolonomy.ProofExecution20261113.OriginalASDOrbifoldOverlapCarriesItsActualFullEndTransition
import KnotHolonomy.ProofExecution20261113.OriginalASDEndOffAxisChartsGiveTheirActualTensorRecoding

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
namespace KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalAtlasOverlapsHaveActualCompactEndBranches
universe u

private abbrev Z := Model 4
private abbrev X := ASDWeightedGauge.EndModel
private abbrev V := SU2Model
private abbrev EndIso := X ≃ₗᵢ[ℂ] X
private abbrev isoCLM (L : EndIso) : X →L[ℝ] X :=
  L.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ

open private ordinaryChart from
  KnotHolonomy.ProofExecution20261113.OriginalASDEndOffAxisChartsGiveTheirActualTensorRecoding
open private conjugation conjugation_value from
  KnotHolonomy.ProofExecution20261113.OriginalASDEndFrobeniusHasItsSmoothEquivariantSU2Retraction
open private model_norm_commutes compare_unitary_frames from
  KnotHolonomy.ProofExecution20261113.OriginalASDEndRetractionGivesItsActualSmoothGauge

private abbrev modelOp := ASDAdjoint.FrobeniusEnd.operatorEquiv V

private def frameChange (U : V ≃ₗᵢ[ℂ] V) : EndIso where
  toLinearEquiv :=
    modelOp.toLinearEquiv.trans
      (U.conjStarAlgEquiv.toAlgEquiv.toLinearEquiv.trans modelOp.symm.toLinearEquiv)
  norm_map' T := by
    have h : modelOp.symm (U.conjStarAlgEquiv (modelOp T)) =
        conjugation U.toContinuousLinearEquiv T := by
      rw [conjugation_value, U.conjStarAlgEquiv_apply]
      rfl
    change ‖modelOp.symm (U.conjStarAlgEquiv (modelOp T))‖ = ‖T‖
    rw [h]
    exact model_norm_commutes U T

private theorem frameChange_value {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (e f : F ≃ₗᵢ[ℂ] V)
    (T : F →L[ℂ] F) (a b : X)
    (ha : modelOp a = e.conjStarAlgEquiv T)
    (hb : modelOp b = f.conjStarAlgEquiv T) :
    frameChange (e.symm.trans f) a = b := by
  rw [compare_unitary_frames e f T a b ha hb, conjugation_value]
  change modelOp.symm ((e.symm.trans f).conjStarAlgEquiv (modelOp a)) = _
  rw [(e.symm.trans f).conjStarAlgEquiv_apply]
  rfl

private theorem transport_eq_mp {M : Type*} (Y : M → Type*) {p q : M} (h : p = q) (T : Y p) :
    Eq.mp (congrArg Y h) T = (h ▸ T) := by
  subst q
  rfl

private theorem iso_inverse_smooth {Q : Set Z} {D : Z → EndIso}
    (hD : ContDiffOn ℝ ∞ (fun z => isoCLM (D z)) Q) :
    ContDiffOn ℝ ∞ (fun z => isoCLM (D z).symm) Q := by
  let adj : (X →L[ℝ] X) →L[ℝ] (X →L[ℝ] X) := ContinuousLinearMap.adjoint.toContinuousLinearMap
  refine (adj.contDiff.comp_contDiffOn hD).congr (fun z _ => ?_)
  let U : X ≃ₗᵢ[ℝ] X :=
    { toLinearEquiv := (D z).toLinearEquiv.restrictScalars ℝ, norm_map' := (D z).norm_map }
  exact (U.adjoint_eq_symm).symm

private def affine (b : Z) (L : Z ≃L[ℝ] Z) : OpenPartialHomeomorph Z Z :=
  (L.toHomeomorph.trans (Homeomorph.addLeft b)).toOpenPartialHomeomorph

private theorem affine_smooth (b : Z) (L : Z ≃L[ℝ] Z) :
    ContDiff ℝ ∞ (affine b L : Z → Z) ∧ ContDiff ℝ ∞ ((affine b L).symm : Z → Z) := by
  constructor
  · change ContDiff ℝ ∞ (fun z => b + L z)
    exact contDiff_const.add L.contDiff
  · change ContDiff ℝ ∞ (fun z => L.symm (-b + z))
    exact L.symm.contDiff.comp (contDiff_const.add contDiff_id)

private theorem smooth_trans {f g : OpenPartialHomeomorph Z Z}
    (hf : ContDiffOn ℝ ∞ (f : Z → Z) f.source) (hg : ContDiffOn ℝ ∞ (g : Z → Z) g.source) :
    ContDiffOn ℝ ∞ ((f.trans g : OpenPartialHomeomorph Z Z) : Z → Z) (f.trans g).source := by
  rw [OpenPartialHomeomorph.trans_source]
  exact hg.comp (hf.mono inter_subset_left) (fun _ hx => hx.2)

private theorem smooth_trans_inverse {f g : OpenPartialHomeomorph Z Z}
    (hf : ContDiffOn ℝ ∞ (f.symm : Z → Z) f.target)
    (hg : ContDiffOn ℝ ∞ (g.symm : Z → Z) g.target) :
    ContDiffOn ℝ ∞ ((f.trans g).symm : Z → Z) (f.trans g).target := by
  rw [OpenPartialHomeomorph.trans_target]
  exact hf.comp (hg.mono inter_subset_left) (fun _ hx => hx.2)

private theorem native_change_smooth {M : Type*} [TopologicalSpace M] [ChartedSpace Z M]
    [IsManifold (𝓡 4) ∞ M] (a c : M) :
    ContDiffOn ℝ ∞ (((ordinaryChart a).symm.trans (ordinaryChart c) :
      OpenPartialHomeomorph Z Z) : Z → Z)
      ((ordinaryChart a).symm.trans (ordinaryChart c)).source := by
  intro x hx
  have h := hx
  rw [OpenPartialHomeomorph.trans_source] at h
  have h₁ : x ∈ (extChartAt (𝓡 4) a).target := h.1
  have h₂ : (extChartAt (𝓡 4) a).symm x ∈ (extChartAt (𝓡 4) c).source := h.2
  have hInv := (contMDiffOn_extChartAt_symm (I := 𝓡 4) (n := ∞) a).contMDiffAt
    ((isOpen_extChartAt_target a).mem_nhds h₁)
  have hFor : ContMDiffAt (𝓡 4) 𝓘(ℝ,Z) ∞ (extChartAt (𝓡 4) c)
      ((extChartAt (𝓡 4) a).symm x) := contMDiffAt_extChartAt' (by
    rw [← extChartAt_source (𝓡 4) c]
    exact h₂)
  exact (hFor.comp x hInv).contDiffAt.contDiffWithinAt

private theorem source_limit {f : OpenPartialHomeomorph Z Z} {Q U : Set Z}
    (hQ : IsOpen Q) (hU : IsOpen U) {y : Z} (hy : y ∈ f.source) (hyQ : y ∈ Q) (hyU : f y ∈ U) :
    ∃ e : OpenPartialHomeomorph Z Z,
      y ∈ e.source ∧ (e : Z → Z) = f ∧ (e.symm : Z → Z) = f.symm ∧
      e.source ⊆ f.source ∧ e.source ⊆ Q ∧ e.target ⊆ f.target ∧ e.target ⊆ U := by
  let W := Q ∩ (f.source ∩ f ⁻¹' U)
  have hW : IsOpen W := hQ.inter (f.isOpen_inter_preimage hU)
  let e := f.restr W
  have hSrc : e.source = f.source ∩ W := f.restr_source' W hW
  refine ⟨e, ?_, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · rw [hSrc]; exact ⟨hy,hyQ,hy,hyU⟩
  · rw [hSrc]; exact inter_subset_left
  · rw [hSrc]; exact inter_subset_right.trans inter_subset_left
  · intro x hx
    have ht : e.symm x ∈ e.source := e.map_target hx
    rw [hSrc] at ht
    have h := f.map_source ht.1
    change e (e.symm x) ∈ f.target at h
    rwa [e.right_inv hx] at h
  · intro x hx
    have ht : e.symm x ∈ e.source := e.map_target hx
    rw [hSrc] at ht
    have h : e (e.symm x) ∈ U := ht.2.2.2
    rwa [e.right_inv hx] at h

private theorem finite_bump_partition {K Q : Set Z} (hK : IsCompact K)
    (W : K → Set Z) (hW : ∀ k, IsOpen (W k)) (hSelf : ∀ k : K, k.val ∈ W k)
    (hSub : ∀ k, W k ⊆ Q) :
    ∃ (N : ℕ) (c : Fin N → K) (χ : Fin N → Z → ℝ) (O : Set Z),
      IsOpen O ∧ K ⊆ O ∧ O ⊆ Q ∧
      (∀ i, ContDiff ℝ ∞ (χ i) ∧ HasCompactSupport (χ i) ∧ tsupport (χ i) ⊆ W (c i) ∧
        ∀ x, 0 ≤ χ i x ∧ χ i x ≤ 1) ∧
      (∀ x, ∑ i, χ i x ≤ 1) ∧ ∀ x ∈ O, ∑ i, χ i x = 1 := by
  classical
  have each (k : K) : ∃ b : ContDiffBump k.val, Metric.closedBall k.val b.rOut ⊆ W k := by
    obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp (hW k) k.val (hSelf k)
    let b : ContDiffBump k.val := ⟨r / 4, r / 2, by positivity, by linarith⟩
    refine ⟨b, fun x hx => hBall ?_⟩
    exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx).trans_lt (by dsimp [b]; linarith))
  choose b hb using each
  let B (k : K) : Set Z := Metric.ball k.val (b k).rIn
  have hCov : K ⊆ ⋃ k, B k := fun x hx =>
    Set.mem_iUnion.mpr ⟨⟨x,hx⟩, Metric.mem_ball_self (b ⟨x,hx⟩).rIn_pos⟩
  obtain ⟨J, hJ⟩ := hK.elim_finite_subcover B (fun _ => Metric.isOpen_ball) hCov
  let N := J.card
  let en : Fin N ≃ J := (Fintype.equivFinOfCardEq (Fintype.card_coe J)).symm
  let c : Fin N → K := fun i => (en i).val
  let O := ⋃ i, B (c i)
  have hO : IsOpen O := isOpen_iUnion fun _ => Metric.isOpen_ball
  have hKO : K ⊆ O := by
    intro x hx
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hJ hx)
    obtain ⟨hkJ,hxB⟩ := Set.mem_iUnion.mp hk
    exact Set.mem_iUnion.mpr ⟨en.symm ⟨k,hkJ⟩, by simpa [c] using hxB⟩
  have hOQ : O ⊆ Q := by
    intro x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    apply hSub (c i) (hb (c i) _)
    exact Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hi).le.trans (b (c i)).rIn_lt_rOut.le)
  let cover : BumpCovering (Fin N) Z O :=
    { toFun := fun i => ⟨b (c i), (b (c i)).continuous⟩
      locallyFinite' := locallyFinite_of_finite _
      nonneg' := fun i x => (b (c i)).nonneg
      le_one' := fun i x => (b (c i)).le_one
      eventuallyEq_one' := by
        intro x hx
        obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
        refine ⟨i, ?_⟩
        filter_upwards [Metric.isOpen_ball.mem_nhds hi] with y hy
        exact (b (c i)).one_of_mem_closedBall (Metric.ball_subset_closedBall hy) }
  let P := cover.toSmoothPartitionOfUnity (I := 𝓘(ℝ,Z)) (fun i => (b (c i)).contDiff.contMDiff)
  have hW' : cover.IsSubordinate (fun i => W (c i)) := by
    intro i
    change tsupport (b (c i) : Z → ℝ) ⊆ W (c i)
    rw [(b (c i)).tsupport_eq]
    exact hb (c i)
  have hPW := hW'.toSmoothPartitionOfUnity (I := 𝓘(ℝ,Z)) (fun i => (b (c i)).contDiff.contMDiff)
  refine ⟨N, c, fun i => P i, O, hO, hKO, hOQ, ?_, ?_, ?_⟩
  · intro i
    have hSupp : tsupport (P i : Z → ℝ) ⊆ tsupport (b (c i) : Z → ℝ) :=
      closure_mono (cover.support_toPartitionOfUnity_subset i)
    exact ⟨(P i).contMDiff.contDiff,
      ((b (c i)).hasCompactSupport).of_isClosed_subset (isClosed_tsupport _) hSupp,
      hPW i, fun x => ⟨P.nonneg i x, P.le_one i x⟩⟩
  · intro x
    simpa only [finsum_eq_sum_of_fintype] using P.sum_le_one x
  · intro x hx
    simpa only [finsum_eq_sum_of_fintype] using P.sum_eq_one hx



theorem each_actual_compact_atlas_overlap_has_finitely_many_end_transport_branches :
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
  let toRealMap := fun L : X ≃ₗᵢ[ℂ] X => L.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ;
  let Branch := fun (i j : Chart) (U Q : Set Z) (φ : OpenPartialHomeomorph Z Z)
      (A : Z → X ≃ₗᵢ[ℂ] X) =>
    φ.source ⊆ Q ∧ φ.target ⊆ U ∧
    ContDiffOn ℝ ∞ (fun y : Z => φ y) φ.source ∧
    ContDiffOn ℝ ∞ (fun x : Z => φ.symm x) φ.target ∧
    ContDiffOn ℝ ∞ (fun y => toRealMap (A y)) φ.source ∧
    ∀ y ∈ φ.source, ∃ h : base i (φ y) = base j y,
      ∀ (q : M) (hq : q.val = base j y) (T : Y q),
        A y (read i (φ y) q (hq.trans h.symm) T) = read j y q hq T;
  ν ≠ 0 →
  (∀ w : Chart, IsOpen (domain w) ∧ ContinuousOn (base w) (domain w)) ∧
  ∀ (i j : Chart) (U Q : Set Z), IsOpen U → IsOpen Q → U ⊆ domain i → Q ⊆ domain j →
    (∀ x ∈ U, ∀ y ∈ Q, base i x = base j y →
      ∃ (φ : OpenPartialHomeomorph Z Z) (A : Z → X ≃ₗᵢ[ℂ] X),
        y ∈ φ.source ∧ φ y = x ∧ Branch i j U Q φ A) ∧
    ∀ (K₀ : Set Z), IsCompact K₀ → K₀ ⊆ Q →
      (∀ y ∈ K₀, base j y ∈ base i '' U) →
    ∃ (N : ℕ) (φ : Fin N → OpenPartialHomeomorph Z Z)
      (A : Fin N → Z → X ≃ₗᵢ[ℂ] X) (χ : Fin N → Z → ℝ) (O : Set Z),
      IsOpen O ∧ K₀ ⊆ O ∧ O ⊆ Q ∧
      (∀ n, Branch i j U Q (φ n) (A n) ∧
        ContDiff ℝ ∞ (χ n) ∧ HasCompactSupport (χ n) ∧
        tsupport (χ n) ⊆ (φ n).source ∧
        (∀ y, 0 ≤ χ n y ∧ χ n y ≤ 1)) ∧
      (∀ y, ∑ n : Fin N, χ n y ≤ 1) ∧
      (∀ y ∈ O, ∑ n : Fin N, χ n y = 1) ∧
      ∀ (T : ∀ q : M, Y q) (f : Z → X),
        (∀ x ∈ U, ∀ (q : M) (hq : q.val = base i x), f x = read i x q hq (T q)) →
        ∀ y ∈ O, ∀ (q : M) (hq : q.val = base j y),
          (∑ n : Fin N, Set.indicator (φ n).source
            (fun v => χ n v • A n v (f (φ n v))) y) = read j y q hq (T q) := by
  classical
  intro K disk ν omega S G M E H _V _X Y
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := H.fiberBundle
  let _ := H.vectorBundle
  let _ := H.smoothBundle
  let _ : ∀ q : M, NormedAddCommGroup (E.Fiber q) := ASDSectors.FramedSU2Bundle.normedFiber E
  let _ : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) := ASDSectors.FramedSU2Bundle.hermitianFiber E
  let _ : ∀ q : M, NormedSpace ℝ (E.Fiber q) := ASDSectors.FramedSU2Bundle.realNormedFiber E
  let _ : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) := ASDSectors.FramedSU2Bundle.scalarTower E
  let _ : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) := ASDAdjoint.fiberFiniteDimensional E
  let _ : ∀ q : M, CompleteSpace (E.Fiber q) := ASDAdjoint.fiberCompleteSpace E
  intro _Z Chart origin regular ordCoord domain base endFrame ofOp read toRealMap Branch hν
  let dom (q : M) := CovariantWeakSobolev.chartDomain (n := 4) X (V := Y) q
  let num := ASDWeightedGauge.endCoefficientDimension
  let b := ASDWeightedGauge.endCoefficientBasis
  have hDom (q : M) : IsOpen (dom q) := EndTensorChartWeakGreen.chartDomain_isOpen E H q
  have hOrdSmooth (a : M × (Z ≃L[ℝ] Z)) : ContDiff ℝ ∞ (ordCoord a) :=
    contDiff_const.add a.2.contDiff
  let nativeRead (c q : M) (T : Y q) : X :=
    if h : q ∈ (endFrame c).baseSet then (endFrame c).continuousLinearEquivAt ℝ q h T else 0
  have native_value (c q : M) (hq : q ∈ (endFrame c).baseSet) (T : Y q) :
      modelOp (nativeRead c q T) = (H.unitaryFrame c q hq).conjStarAlgEquiv
        (ASDAdjoint.FrobeniusEnd.toEnd (E.Fiber q) T) := by
    dsimp only [nativeRead]
    rw [dite_eq_left hq, LinearIsometryEquiv.conjStarAlgEquiv_apply]
    exact H.frame_conjugation c q hq T
  let axisRead (s : Completion.Surface disk)
      (z : ASDAdjoint.OffAxisSource (G := G) ν (S.atlas.charts s).chart)
      (T : Y (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)) : X :=
    let F := (S.atlas.charts s).unitaryFrame z
    modelOp.symm (F.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((ASDAdjoint.FrobeniusEnd.toEnd _ T).comp F.symm.toContinuousLinearEquiv.toContinuousLinearMap))
  have axis_value (s : Completion.Surface disk)
      (z : ASDAdjoint.OffAxisSource (G := G) ν (S.atlas.charts s).chart)
      (T : Y (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)) :
      modelOp (axisRead s z T) = ((S.atlas.charts s).unitaryFrame z).conjStarAlgEquiv
        (ASDAdjoint.FrobeniusEnd.toEnd _ T) := by
    dsimp only [axisRead]
    rw [modelOp.apply_symm_apply, LinearIsometryEquiv.conjStarAlgEquiv_apply]
  have read_axis (s : Completion.Surface disk) (z : Z)
      (hz : origin s + z ∈ ASDAdjoint.OffAxisSource (G := G) ν (S.atlas.charts s).chart)
      (T : Y (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart ⟨origin s + z,hz⟩)) :
      read (Sum.inr s) z (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart ⟨origin s + z,hz⟩) rfl T =
        axisRead s ⟨origin s + z,hz⟩ T := by
    change (dite _ _ _) = _
    rw [dite_eq_left hz]
    rfl
  have hDomains : ∀ w : Chart, IsOpen (domain w) ∧ ContinuousOn (base w) (domain w) := by
    intro w
    cases w with
    | inl a =>
      refine ⟨(hDom a.1).preimage (hOrdSmooth a).continuous, ?_⟩
      exact continuous_subtype_val.comp_continuousOn
        ((continuousOn_extChartAt_symm (I := 𝓡 4) a.1).comp (hOrdSmooth a).continuous.continuousOn
          (fun _ hz => hz.1))
    | inr s =>
      let C := (S.atlas.charts s)
      let shift := fun z : Z => origin s + z
      have hs : Continuous shift := continuous_const.add continuous_id
      refine ⟨C.uniformizing_open.preimage hs, ?_⟩
      exact (C.chart.chart.continuousOn.comp (ASDGeometry.normalUniformizingCoordinates_continuous ν).continuousOn
        (fun _ hz => hz)).comp hs.continuousOn (fun _ hz => hz)
  let Patch := fun (w : Chart) (U : Set Z) (c : M) (e : OpenPartialHomeomorph Z Z) (D : Z → EndIso) =>
    e.source ⊆ U ∧ e.target ⊆ dom c ∧
    ContDiffOn ℝ ∞ (fun z : Z => e z) e.source ∧
    ContDiffOn ℝ ∞ (fun z : Z => e.symm z) e.target ∧
    ContDiffOn ℝ ∞ (fun z => isoCLM (D z)) e.source ∧
    ∀ z ∈ e.source, ∃ hbase : ((ordinaryChart c).symm (e z)).val = base w z,
      ∀ (q : M) (hq : q.val = base w z) (T : Y q),
        D z (nativeRead c q T) = read w z q hq T

  have regularPatch (a : M × (Z ≃L[ℝ] Z)) (U : Set Z) (hU : IsOpen U)
      (hUD : U ⊆ domain (.inl a)) (z₀ : Z) (hz₀ : z₀ ∈ U) (c : M)
      (hc : c.val = base (.inl a) z₀) :
      ∃ (e : OpenPartialHomeomorph Z Z) (D : Z → EndIso),
        z₀ ∈ e.source ∧ e z₀ = ordinaryChart c c ∧ Patch (.inl a) U c e D := by
    let F := affine (regular a a.1) a.2
    let J := (ordinaryChart a.1).symm.trans (ordinaryChart c)
    let e₀ := F.trans J
    let q (z : Z) := (regular a).symm (ordCoord a z)
    have hq₀ : q z₀ = c := Subtype.ext hc.symm
    have hcSrc : c ∈ (ordinaryChart c).source := mem_extChartAt_source c
    have h₀ : z₀ ∈ e₀.source := by
      rw [OpenPartialHomeomorph.trans_source]
      refine ⟨mem_univ _, ?_⟩
      change F z₀ ∈ J.source
      rw [OpenPartialHomeomorph.trans_source]
      exact ⟨(hUD hz₀).1, show q z₀ ∈ (ordinaryChart c).source from hq₀.symm ▸ hcSrc⟩
    have hHit : e₀ z₀ = ordinaryChart c c := congrArg (ordinaryChart c : M → Z) hq₀
    have hIn : e₀ z₀ ∈ dom c := by
      rw [hHit]
      refine ⟨(ordinaryChart c).map_source hcSrc, ?_⟩
      change (ordinaryChart c).symm (ordinaryChart c c) ∈ (endFrame c).baseSet
      rw [(ordinaryChart c).left_inv hcSrc]
      exact mem_baseSet_trivializationAt X Y c
    obtain ⟨e,he,heVal,heInv,hs,hU',ht,hT⟩ :=
      source_limit hU (hDom c) h₀ hz₀ hIn
    have hSmooth : ContDiffOn ℝ ∞ (e : Z → Z) e.source := by
      rw [heVal]
      exact (smooth_trans (affine_smooth _ _).1.contDiffOn (native_change_smooth a.1 c)).mono hs
    have hSmoothInv : ContDiffOn ℝ ∞ (e.symm : Z → Z) e.target := by
      rw [heInv]
      have hJ : ContDiffOn ℝ ∞ (J.symm : Z → Z) J.target := native_change_smooth c a.1
      exact (smooth_trans_inverse (f := F) (g := J) (affine_smooth _ _).2.contDiffOn hJ).mono ht
    have hBase (z : Z) (hz : z ∈ e.source) : (ordinaryChart c).symm (e z) = q z := by
      have h := hs hz
      rw [OpenPartialHomeomorph.trans_source] at h
      have hJ : F z ∈ J.source := h.2
      rw [OpenPartialHomeomorph.trans_source] at hJ
      rw [show e z = e₀ z from congrFun heVal z]
      exact (ordinaryChart c).left_inv hJ.2
    have hFrame (z : Z) (hz : z ∈ e.source) :
        q z ∈ (endFrame c).baseSet ∩ (endFrame a.1).baseSet := by
      exact ⟨(hBase z hz) ▸ (hT (e.map_source hz)).2, (hUD (hU' hz)).2⟩
    let D (z : Z) : EndIso := if h : q z ∈ (endFrame c).baseSet ∩ (endFrame a.1).baseSet then
      frameChange ((H.unitaryFrame c (q z) h.1).symm.trans (H.unitaryFrame a.1 (q z) h.2))
      else LinearIsometryEquiv.refl ℂ X
    have hRead (z : Z) (hz : z ∈ e.source) (T : Y (q z)) :
        D z (nativeRead c (q z) T) = nativeRead a.1 (q z) T := by
      dsimp only [D]
      rw [dite_eq_left (hFrame z hz)]
      exact frameChange_value _ _ _ _ _ (native_value c (q z) (hFrame z hz).1 T)
        (native_value a.1 (q z) (hFrame z hz).2 T)
    have hqSmooth : ContMDiffOn 𝓘(ℝ,Z) (𝓡 4) ∞ q e.source :=
      (contMDiffOn_extChartAt_symm (I := 𝓡 4) a.1).comp
        (hOrdSmooth a).contDiffOn.contMDiffOn (fun _ hz => (hUD (hU' hz)).1)
    have hD : ContDiffOn ℝ ∞ (fun z => isoCLM (D z)) e.source := by
      apply ((contMDiffOn_coordChangeL (IB := 𝓡 4) (n := ∞) (endFrame c) (endFrame a.1)).comp
        hqSmooth hFrame).contDiffOn.congr
      intro z hz
      apply ContinuousLinearMap.ext
      intro v
      let Tc := (endFrame c).continuousLinearEquivAt ℝ (q z) (hFrame z hz).1
      let Ta := (endFrame a.1).continuousLinearEquivAt ℝ (q z) (hFrame z hz).2
      have hEval := hRead z hz (Tc.symm v)
      change D z (nativeRead c (q z) (Tc.symm v)) = nativeRead a.1 (q z) (Tc.symm v) at hEval
      dsimp only [nativeRead] at hEval
      rw [dite_eq_left (hFrame z hz).1, dite_eq_left (hFrame z hz).2] at hEval
      change D z (Tc (Tc.symm v)) = Ta (Tc.symm v) at hEval
      rw [Tc.apply_symm_apply] at hEval
      change D z v = (endFrame c).coordChangeL ℝ (endFrame a.1) (q z) v
      rw [Trivialization.coe_coordChangeL (R := ℝ) _ _ (hFrame z hz)]
      exact hEval
    refine ⟨e, D, he, (congrFun heVal z₀).trans hHit, hU', hT, hSmooth, hSmoothInv, hD, ?_⟩
    intro z hz
    refine ⟨congrArg Subtype.val (hBase z hz), ?_⟩
    intro p hp T
    have hqp : p = q z := Subtype.ext hp
    subst p
    exact hRead z hz T


  have axisPatch (s : Completion.Surface disk) (U : Set Z) (hU : IsOpen U)
      (hUD : U ⊆ domain (.inr s)) (z₀ : Z) (hz₀ : z₀ ∈ U) (c : M)
      (hc : c.val = base (.inr s) z₀) :
      ∃ (e : OpenPartialHomeomorph Z Z) (D : Z → EndIso),
        z₀ ∈ e.source ∧ e z₀ = ordinaryChart c c ∧ Patch (.inr s) U c e D := by
    let C := S.atlas.charts s
    let Off := ASDAdjoint.OffAxisSource (G := G) ν C.chart
    have h₀ : origin s + z₀ ∈ Off := by
      refine ⟨hUD hz₀, ?_⟩
      change base (.inr s) z₀ ∉ Set.range (Completion.surfaceMap disk)
      rw [← hc]
      exact c.property
    let z₁ : Off := ⟨origin s + z₀,h₀⟩
    let q₀ := ASDAdjoint.coverPoint ν C.chart z₁
    have hq₀ : q₀ = c := Subtype.ext hc.symm
    obtain ⟨g, hgOff, hg₁, hgDom, hgSm, hgInv, hgVal, hgTan, hgRec⟩ :=
      OriginalASDEndOffAxisChartsGiveTheirActualTensorRecoding.each_actual_end_cover_point_has_the_same_ordinary_coordinate_and_tensor_read S hν s z₁
    have hgBase (z : Z) (hz : z ∈ g.source) :
        (ordinaryChart q₀).symm (g z) = ASDAdjoint.coverPoint ν C.chart ⟨z,hgOff hz⟩ :=
      (hgTan z hz 0).choose
    obtain ⟨R, hR, hEval⟩ := hgRec 0 (fun i => Fin.elim0 i)
    let F := affine (origin s) (ContinuousLinearEquiv.refl ℝ Z)
    let e₀ := F.trans g
    have he₀ : z₀ ∈ e₀.source := by
      rw [OpenPartialHomeomorph.trans_source]
      exact ⟨mem_univ _,hg₁⟩
    obtain ⟨e, he, heVal, heInv, heSub, heU, heTar, _⟩ :=
      source_limit hU isOpen_univ he₀ hz₀ (mem_univ _)
    have hG (z : Z) (hz : z ∈ e.source) : origin s + z ∈ g.source := by
      have h := heSub hz
      rw [OpenPartialHomeomorph.trans_source] at h
      exact h.2
    have hZ (z : Z) (hz : z ∈ e.source) : origin s + z ∈ Off := hgOff (hG z hz)
    have hTarget : e.target ⊆ dom q₀ := fun y hy => hgDom ((heTar hy).1)
    have hBase (z : Z) (hz : z ∈ e.source) :
        (ordinaryChart q₀).symm (e z) = ASDAdjoint.coverPoint ν C.chart ⟨origin s + z,hZ z hz⟩ := by
      rw [show e z = g (origin s + z) from congrFun heVal z]
      exact hgBase _ (hG z hz)
    have hPoint (z : Z) (hz : z ∈ e.source) :
        ASDAdjoint.coverPoint ν C.chart ⟨origin s + z,hZ z hz⟩ ∈ (endFrame q₀).baseSet :=
      (hBase z hz) ▸ (hTarget (e.map_source hz)).2
    let D (z : Z) : EndIso := if hz : z ∈ e.source then
      frameChange ((H.unitaryFrame q₀ _ (hPoint z hz)).symm.trans
        (C.unitaryFrame ⟨origin s + z,hZ z hz⟩))
      else LinearIsometryEquiv.refl ℂ X
    have hRead (z : Z) (hz : z ∈ e.source)
        (T : Y (ASDAdjoint.coverPoint ν C.chart ⟨origin s + z,hZ z hz⟩)) :
        D z (nativeRead q₀ _ T) = axisRead s ⟨origin s + z,hZ z hz⟩ T := by
      dsimp only [D]
      rw [dite_eq_left hz]
      exact frameChange_value _ _ _ _ _ (native_value q₀ _ (hPoint z hz) T) (axis_value s _ T)
    let pack : X →ₗ[ℝ] EuclideanSpace ℝ ((Fin 0 → Fin 4) × Fin num) :=
      { toFun := fun v => WithLp.toLp 2 (fun γ => b.repr v γ.2)
        map_add' := by
          intro x y
          apply PiLp.ext
          intro γ
          exact congrArg (fun v : Fin num →₀ ℝ => v γ.2) (map_add b.repr x y)
        map_smul' := by
          intro r x
          apply PiLp.ext
          intro γ
          exact congrArg (fun v : Fin num →₀ ℝ => v γ.2) (map_smul b.repr r x) }
    let P := pack.toContinuousLinearMap
    have hD : ContDiffOn ℝ ∞ (fun z => isoCLM (D z)) e.source := by
      have hR' : ContDiffOn ℝ ∞ (fun z => R (origin s + z)) e.source :=
        hR.comp (contDiff_const.add contDiff_id).contDiffOn hG
      apply (hR'.clm_comp contDiffOn_const).congr
      intro z hz
      apply ContinuousLinearMap.ext
      intro v
      let t := endFrame q₀
      let x := origin s + z
      let Q := ASDAdjoint.coverPoint ν C.chart ⟨x,hZ z hz⟩
      let T (p : M) : Y p := t.symmL ℝ p v
      let a : CovariantSobolev.Tensor (n := 4) (V := Y) 0 := fun p =>
        ContinuousMultilinearMap.constOfIsEmpty ℝ
          (fun _ : Fin 0 => TangentSpace (𝓡 4) p) (T p)
      have hQ : (extChartAt (𝓡 4) q₀).symm (g x) = Q := hgBase x (hG z hz)
      have hTv : nativeRead q₀ Q (T Q) = v := by
        dsimp only [nativeRead]
        rw [dite_eq_left (hPoint z hz)]
        change (t.continuousLinearEquivAt ℝ Q (hPoint z hz)) (t.symmL ℝ Q v) = v
        rw [← Trivialization.symm_continuousLinearEquivAt_eq t (hPoint z hz)]
        exact (t.continuousLinearEquivAt ℝ Q (hPoint z hz)).apply_symm_apply v
      have hCoeffs : P v = WithLp.toLp 2 (fun γ =>
          CovariantWeakSobolev.tensorCoefficient X b a q₀ γ.1 γ.2 (g x)) := by
        apply PiLp.ext
        intro γ
        change b.repr v γ.2 =
          b.repr ((t ⟨(extChartAt (𝓡 4) q₀).symm (g x),
            T ((extChartAt (𝓡 4) q₀).symm (g x))⟩).2) γ.2
        have hVal : (t ⟨Q,T Q⟩).2 = v := by
          calc
            _ = nativeRead q₀ Q (T Q) := by
              dsimp only [nativeRead]
              rw [dite_eq_left (hPoint z hz)]
              rfl
            _ = _ := hTv
        rw [hQ, hVal]
      have hTransport := hEval a x (hG z hz)
      change R x (WithLp.toLp 2 (fun γ =>
          CovariantWeakSobolev.tensorCoefficient X b a q₀ γ.1 γ.2 (g x))) =
          axisRead s ⟨x,hZ z hz⟩ (T Q) at hTransport
      rw [← hCoeffs] at hTransport
      have hAct := hRead z hz (T Q)
      rw [hTv] at hAct
      exact hAct.trans hTransport.symm
    have hHit : e z₀ = ordinaryChart q₀ q₀ :=
      (congrFun heVal z₀).trans (hgVal z₁.val hg₁)
    have hSmooth : ContDiffOn ℝ ∞ (e : Z → Z) e.source := by
      rw [heVal]
      exact (smooth_trans (affine_smooth _ _).1.contDiffOn hgSm).mono heSub
    have hSmoothInv : ContDiffOn ℝ ∞ (e.symm : Z → Z) e.target := by
      rw [heInv]
      exact (smooth_trans_inverse (affine_smooth _ _).2.contDiffOn hgInv).mono heTar
    have hPatch : Patch (.inr s) U q₀ e D := by
      refine ⟨heU, hTarget, hSmooth, hSmoothInv, hD, ?_⟩
      intro z hz
      refine ⟨congrArg Subtype.val (hBase z hz), ?_⟩
      intro q hq T
      have hSame : q = ASDAdjoint.coverPoint ν C.chart ⟨origin s + z,hZ z hz⟩ := Subtype.ext hq
      subst q
      exact (hRead z hz T).trans (read_axis s z (hZ z hz) T).symm
    rw [← hq₀]
    exact ⟨e,D,he,hHit,hPatch⟩

  have nativePatch (w : Chart) (U : Set Z) (hU : IsOpen U) (hUD : U ⊆ domain w)
      (z : Z) (hz : z ∈ U) (c : M) (hc : c.val = base w z) :
      ∃ (e : OpenPartialHomeomorph Z Z) (D : Z → EndIso),
        z ∈ e.source ∧ e z = ordinaryChart c c ∧ Patch w U c e D := by
    cases w with
    | inl a => exact regularPatch a U hU hUD z hz c hc
    | inr s => exact axisPatch s U hU hUD z hz c hc

  have offBranch (i j : Chart) (U Q : Set Z) (hU : IsOpen U) (hQ : IsOpen Q)
      (hUD : U ⊆ domain i) (hQD : Q ⊆ domain j) (x : Z) (hx : x ∈ U) (y : Z) (hy : y ∈ Q)
      (c : M) (hci : c.val = base i x) (hcj : c.val = base j y) :
      ∃ (φ : OpenPartialHomeomorph Z Z) (A : Z → EndIso), y ∈ φ.source ∧ φ y = x ∧ Branch i j U Q φ A := by
    obtain ⟨ei,Di,hxi,hEi,hPi⟩ := nativePatch i U hU hUD x hx c hci
    obtain ⟨ej,Dj,hyj,hEj,hPj⟩ := nativePatch j Q hQ hQD y hy c hcj
    obtain ⟨hSi,_,hFi,hIi,hDi,hRi⟩ := hPi
    obtain ⟨hSj,_,hFj,hIj,hDj,hRj⟩ := hPj
    let φ := ej.trans ei.symm
    have hSrc (z : Z) (hz : z ∈ φ.source) : z ∈ ej.source ∧ ej z ∈ ei.target := by
      rwa [OpenPartialHomeomorph.trans_source] at hz
    have hTi : ei x ∈ ei.target := ei.map_source hxi
    have hSy : y ∈ φ.source := by
      rw [OpenPartialHomeomorph.trans_source]
      exact ⟨hyj, show ej y ∈ ei.target by rwa [hEj, ← hEi]⟩
    have hVal : φ y = x := by
      change ei.symm (ej y) = x
      rw [hEj, ← hEi, ei.left_inv hxi]
    have hTarget : φ.target ⊆ ei.source := fun _ hz => hz.1
    have hMaps (z : Z) (hz : z ∈ φ.source) : φ z ∈ ei.source :=
      hTarget (φ.map_source hz)
    have hSame (z : Z) (hz : z ∈ φ.source) : ei (φ z) = ej z := ei.right_inv (hSrc z hz).2
    let A (z : Z) := (Di (φ z)).symm.trans (Dj z)
    have hF := smooth_trans hFj hIi
    have hI := smooth_trans_inverse (f := ej) (g := ei.symm) hIj hFi
    have hA : ContDiffOn ℝ ∞ (fun z => isoCLM (A z)) φ.source :=
      (hDj.mono (fun z hz => (hSrc z hz).1)).clm_comp ((iso_inverse_smooth hDi).comp hF hMaps)
    refine ⟨φ,A,hSy,hVal,fun z hz => hSj (hSrc z hz).1, hTarget.trans hSi,hF,hI,hA,?_⟩
    intro z hz
    obtain ⟨h₁, h₁R⟩ := hRi (φ z) (hMaps z hz)
    obtain ⟨h₂, h₂R⟩ := hRj z (hSrc z hz).1
    rw [hSame z hz] at h₁
    refine ⟨h₁.symm.trans h₂, ?_⟩
    intro q hq T
    change Dj z ((Di (φ z)).symm (read i (φ z) q _ T)) = read j z q hq T
    rw [← h₁R q (hq.trans (h₁.symm.trans h₂).symm) T, LinearIsometryEquiv.symm_apply_apply]
    exact h₂R q hq T


  obtain ⟨Lift, _, _, overlapEnd⟩ :=
    OriginalASDOrbifoldOverlapCarriesItsActualFullEndTransition.the_same_original_orbifold_adjoint_overlap_extends_to_its_actual_end_fibers S
  have axisBranch (s t : Completion.Surface disk) (U Q : Set Z) (hU : IsOpen U) (hQ : IsOpen Q)
      (hUD : U ⊆ domain (.inr s)) (hQD : Q ⊆ domain (.inr t))
      (x : Z) (hx : x ∈ U) (y : Z) (hy : y ∈ Q)
      (hxy : base (.inr s) x = base (.inr t) y) :
      ∃ (φ : OpenPartialHomeomorph Z Z) (A : Z → EndIso),
        y ∈ φ.source ∧ φ y = x ∧ Branch (.inr s) (.inr t) U Q φ A := by
    let Ct := S.atlas.charts t
    let Cs := S.atlas.charts s
    obtain ⟨F,hFy,hFx⟩ := S.atlas.overlap t s (origin t + y) (origin s + x)
      (hQD hy) (hUD hx) hxy.symm
    let j := affine (origin t) (ContinuousLinearEquiv.refl ℝ Z)
    let i := affine (origin s) (ContinuousLinearEquiv.refl ℝ Z)
    let g := (j.trans F.change).trans i.symm
    have hGy : y ∈ g.source := by
      rw [OpenPartialHomeomorph.trans_source]
      refine ⟨?_, mem_univ _⟩
      rw [OpenPartialHomeomorph.trans_source]
      exact ⟨mem_univ _, hFy⟩
    have hGx : g y = x := by
      change i.symm (F.change (origin t + y)) = x
      rw [hFx]
      exact i.left_inv (mem_univ _)
    obtain ⟨φ,hφ,hVal,hInv,hS,hSQ,hT,hTU⟩ := source_limit hQ hU hGy hy (hGx.symm ▸ hx)
    have hF (z : Z) (hz : z ∈ φ.source) : origin t + z ∈ F.change.source := by
      have h := hS hz
      rw [OpenPartialHomeomorph.trans_source] at h
      have h' := h.1
      rw [OpenPartialHomeomorph.trans_source] at h'
      exact h'.2
    have hCoordinate (z : Z) : origin s + φ z = F.change (origin t + z) := by
      rw [show φ z = g z from congrFun hVal z]
      exact i.right_inv (mem_univ _)
    have hForward : ContDiffOn ℝ ∞ (φ : Z → Z) φ.source := by
      rw [hVal]
      exact (smooth_trans (smooth_trans (affine_smooth _ _).1.contDiffOn F.smooth)
        (affine_smooth _ _).2.contDiffOn).mono hS
    have hInverse : ContDiffOn ℝ ∞ (φ.symm : Z → Z) φ.target := by
      rw [hInv]
      have hj := smooth_trans_inverse (f := j) (g := F.change)
        (affine_smooth _ _).2.contDiffOn F.smooth_inverse
      exact (smooth_trans_inverse (f := j.trans F.change) (g := i.symm) hj
        (affine_smooth _ _).1.contDiffOn).mono hT
    let A (z : Z) := (Lift (F.linear (origin t + z))).symm
    obtain ⟨_, hN, hRead, _, _, _⟩ := overlapEnd t s F
    have hA : ContDiffOn ℝ ∞ (fun z => isoCLM (A z)) φ.source :=
      hN.comp (contDiff_const.add contDiff_id).contDiffOn hF
    refine ⟨φ,A,hφ,(congrFun hVal y).trans hGx,hSQ,hTU,hForward,hInverse,hA,?_⟩
    intro z hz
    have hb : base (.inr s) (φ z) = base (.inr t) z := by
      change ASDGeometry.uniformizingMap G ν Cs.chart (origin s + φ z) =
        ASDGeometry.uniformizingMap G ν Ct.chart (origin t + z)
      rw [hCoordinate z]
      exact F.base_agreement _ (hF z hz)
    refine ⟨hb,?_⟩
    intro q hq T
    have hzt : origin t + z ∈ ASDAdjoint.OffAxisSource (G := G) ν Ct.chart := by
      refine ⟨F.source_subset (hF z hz), ?_⟩
      change base (.inr t) z ∉ Set.range (Completion.surfaceMap disk)
      rw [← hq]
      exact q.property
    have hzs : origin s + φ z ∈ ASDAdjoint.OffAxisSource (G := G) ν Cs.chart := by
      refine ⟨(hCoordinate z).symm ▸ F.target_subset (F.change.map_source (hF z hz)), ?_⟩
      change base (.inr s) (φ z) ∉ Set.range (Completion.surfaceMap disk)
      rw [hb, ← hq]
      exact q.property
    let zt : ASDAdjoint.OffAxisSource (G := G) ν Ct.chart := ⟨origin t + z,hzt⟩
    let zs : ASDAdjoint.OffAxisSource (G := G) ν Cs.chart := ⟨origin s + φ z,hzs⟩
    have htq : q = ASDAdjoint.coverPoint ν Ct.chart zt := Subtype.ext hq
    have hsbase : ASDAdjoint.coverPoint ν Cs.chart zs = ASDAdjoint.coverPoint ν Ct.chart zt :=
      Subtype.ext hb
    subst q
    have hSrcRead :
        read (.inr s) (φ z) (ASDAdjoint.coverPoint ν Ct.chart zt)
          hb.symm T = axisRead s zs (hsbase.symm ▸ T) := by
      change (dite _ _ _) = _
      rw [dite_eq_left hzs]
      change axisRead s zs (Eq.mp (congrArg Y hsbase.symm) T) = _
      rw [transport_eq_mp]
    have hStep := hRead zt zs (hF z hz) (hCoordinate z) hsbase T
    change (Lift (F.linear (origin t + z))) (axisRead t zt T) =
      axisRead s zs (hsbase.symm ▸ T) at hStep
    rw [hSrcRead, read_axis t z hzt T]
    change (Lift (F.linear (origin t + z))).symm (axisRead s zs (hsbase.symm ▸ T)) =
      axisRead t zt T
    rw [← hStep, LinearIsometryEquiv.symm_apply_apply]

  have hEach (i j : Chart) (U Q : Set Z) (hU : IsOpen U) (hQ : IsOpen Q)
      (hUD : U ⊆ domain i) (hQD : Q ⊆ domain j) :
      ∀ x ∈ U, ∀ y ∈ Q, base i x = base j y →
      ∃ (φ : OpenPartialHomeomorph Z Z) (A : Z → EndIso),
        y ∈ φ.source ∧ φ y = x ∧ Branch i j U Q φ A := by
    intro x hx y hy hxy
    cases i with
    | inl a =>
      let c := (regular a).symm (ordCoord a x)
      exact offBranch (.inl a) j U Q hU hQ hUD hQD x hx y hy c rfl hxy
    | inr s =>
      cases j with
      | inl a =>
        let c := (regular a).symm (ordCoord a y)
        exact offBranch (.inr s) (.inl a) U Q hU hQ hUD hQD x hx y hy c hxy.symm rfl
      | inr t =>
        exact axisBranch s t U Q hU hQ hUD hQD x hx y hy hxy
  refine ⟨hDomains,?_⟩
  intro i j U Q hU hQ hUD hQD
  refine ⟨hEach i j U Q hU hQ hUD hQD,?_⟩
  intro K₀ hK hKQ hKU
  have branches (z : K₀) : ∃ (φ : OpenPartialHomeomorph Z Z) (A : Z → EndIso),
      z.val ∈ φ.source ∧ Branch i j U Q φ A := by
    obtain ⟨x,hx,hxy⟩ := hKU z.val z.property
    obtain ⟨φ,A,hz,_,hB⟩ := hEach i j U Q hU hQ hUD hQD x hx z.val (hKQ z.property) hxy
    exact ⟨φ,A,hz,hB⟩
  choose φ A hφ hA using branches
  obtain ⟨N, c, χ, O, hO, hKO, hOQ, hχ, hLe, hSum⟩ :=
    finite_bump_partition hK (fun z => (φ z).source) (fun z => (φ z).open_source) hφ
      (fun z => (hA z).1)
  refine ⟨N, fun n => φ (c n), fun n => A (c n), χ, O, hO, hKO, hOQ,
    fun n => ⟨hA (c n), hχ n⟩, hLe, hSum, ?_⟩
  intro T f hf y hy q hq
  have hTerm (n : Fin N) :
      Set.indicator (φ (c n)).source (fun z => χ n z • A (c n) z (f (φ (c n) z))) y =
      χ n y • read j y q hq (T q) := by
    by_cases hn : y ∈ (φ (c n)).source
    · rw [Set.indicator_of_mem hn]
      obtain ⟨h,hr⟩ := (hA (c n)).2.2.2.2.2 y hn
      have hx : φ (c n) y ∈ U := (hA (c n)).2.1 ((φ (c n)).map_source hn)
      rw [hf _ hx q (hq.trans h.symm), hr q hq (T q)]
    · rw [Set.indicator_of_notMem hn]
      have hχ0 : χ n y = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hn ((hχ n).2.2.1 h))
      rw [hχ0, zero_smul]
  calc
    _ = ∑ n, χ n y • read j y q hq (T q) :=
      Finset.sum_congr rfl (fun n _ => hTerm n)
    _ = (∑ n, χ n y) • read j y q hq (T q) := by rw [Finset.sum_smul]
    _ = _ := by rw [hSum y hy, one_smul]



end KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalAtlasOverlapsHaveActualCompactEndBranches
