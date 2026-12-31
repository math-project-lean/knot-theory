import KnotHolonomy.ProofExecution20261113.OriginalAmbientCutoffTestOfBoundedSmoothScalarHasActualCoreApproximants
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 8000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDCompletedComplementPreservesNativeCoreConnectedness

universe u

open _root_.Topology

private def recordBoundary (stage : String) : IO Unit := do
  let err ← IO.getStderr
  err.putStrLn s!"B1086:{stage}:NOT_PASS"
  err.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"

private theorem preconnected_ambient_attachment
    {X : Type*} [TopologicalSpace X] (A : Set X) [PreconnectedSpace X] :
    PreconnectedSpace (Completion.Attach X A) := by
  let C := range (Completion.core A)
  let L (a : A) := range fun t : Completion.EndTime => Completion.endMap A (a,t)
  let : PreconnectedSpace Completion.EndTime :=
    isPreconnected_iff_preconnectedSpace.mp (isPreconnected_Ici (a := (0 : ℝ)))
  have hC : IsPreconnected C := isPreconnected_range (Completion.core_continuous A)
  have hL (a : A) : IsPreconnected (L a) :=
    isPreconnected_range ((Completion.endMap_continuous A).comp
      (continuous_const.prodMk continuous_id))
  have hSeam (a : A) : (C ∩ L a).Nonempty :=
    ⟨Completion.core A a.val, ⟨a.val,rfl⟩,
      ⟨Completion.endTimeZero, (Completion.core_eq_end_zero A a).symm⟩⟩
  refine ⟨?_⟩
  rcases isEmpty_or_nonempty X with hEmpty | hNonempty
  · have hNone (x : Completion.Attach X A) : False :=
      Quotient.inductionOn x fun piece =>
        match piece with
        | .inl a => hEmpty.false a
        | .inr a => hEmpty.false a.1.val
    have hUniv : (univ : Set (Completion.Attach X A)) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun x _ => hNone x
    rw [hUniv]
    exact isPreconnected_empty
  · obtain ⟨x₀⟩ := hNonempty
    apply isPreconnected_of_forall (Completion.core A x₀)
    intro x _
    refine Quotient.inductionOn x ?_
    intro piece
    cases piece with
    | inl y =>
      exact ⟨C, subset_univ _, ⟨x₀,rfl⟩, ⟨y,rfl⟩, hC⟩
    | inr y =>
      exact ⟨C ∪ L y.1, subset_univ _, Or.inl ⟨x₀,rfl⟩, Or.inr ⟨y.2,rfl⟩,
        hC.union' (hSeam y.1) (hL y.1)⟩

private theorem preconnected_punctured_normal_ball {r : ℝ} (hr : 0 < r) :
    IsPreconnected (Metric.ball (0 : Model 2) r \ {0}) := by
  let e := OpenPartialHomeomorph.univBall (0 : Model 2) r
  have hSource : e.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have hTarget : e.target = Metric.ball (0 : Model 2) r :=
    OpenPartialHomeomorph.univBall_target _ hr
  have hZero : e 0 = 0 := OpenPartialHomeomorph.univBall_apply_zero _ _
  have hSrc (x : Model 2) : x ∈ e.source := hSource.symm ▸ mem_univ x
  have hRank : 1 < Module.rank ℝ (Model 2) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have hPath : IsPathConnected ({(0 : Model 2)}ᶜ : Set (Model 2)) :=
    isPathConnected_compl_singleton_of_one_lt_rank hRank 0
  have hP := hPath.isConnected.isPreconnected
  have hImage : e '' ({(0 : Model 2)}ᶜ : Set (Model 2)) = Metric.ball (0 : Model 2) r \ {0} := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      refine ⟨hTarget ▸ e.map_source (hSrc x), ?_⟩
      intro h
      apply hx
      exact mem_singleton_iff.mpr
        (e.injOn (hSrc x) (hSrc 0) ((mem_singleton_iff.mp h).trans hZero.symm))
    · intro hy
      have hy' : y ∈ e.target := hTarget.symm ▸ hy.1
      refine ⟨e.symm y, ?_, e.right_inv hy'⟩
      intro h
      apply hy.2
      have hz : e.symm y = 0 := mem_singleton_iff.mp h
      exact mem_singleton_iff.mpr ((e.right_inv hy').symm.trans (by rw [hz,hZero]))
  rw [← hImage]
  exact hP.image e ((OpenPartialHomeomorph.continuous_univBall _ _).continuousOn)

private def split_tangent_normal : Model 4 ≃ₜ Model 2 × Model 2 :=
  (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 2) (m := 2)).toHomeomorph

private theorem split_normal_eq_zero (x : Model 4) :
    (split_tangent_normal x).2 = 0 ↔ x 2 = 0 ∧ x 3 = 0 := by
  constructor
  · intro h
    exact ⟨congrArg (fun v : Model 2 => v 0) h, congrArg (fun v : Model 2 => v 1) h⟩
  · intro h
    apply PiLp.ext
    intro i
    fin_cases i
    · exact h.1
    · exact h.2

private theorem adapted_chart_punctured_neighborhood
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (C : ASDGeometry.AdaptedNormalChart G) (q : Completion.Ambient disk)
    (hq : q ∈ C.chart.target) (hqZ : q ∈ range (Completion.surfaceMap disk)) :
    ∃ U : Set (Completion.Ambient disk), IsOpen U ∧ q ∈ U ∧
      IsPreconnected (U \ range (Completion.surfaceMap disk)) ∧
      U ⊆ closure (U \ range (Completion.surfaceMap disk)) := by
  let c := C.chart
  let e := split_tangent_normal
  let z := c.symm q
  let Z := range (Completion.surfaceMap disk)
  have hz : z ∈ c.source := c.map_target hq
  have hcz : c z = q := c.right_inv hq
  have hN : (e z).2 = 0 := (split_normal_eq_zero z).mpr
    ((C.surface_iff z hz).mp (hcz.symm ▸ hqZ))
  have ho : IsOpen (e '' c.source) := e.isOpenMap _ c.open_source
  have hez : e z ∈ e '' c.source := ⟨z,hz,rfl⟩
  obtain ⟨r,hr,hrSub⟩ := Metric.isOpen_iff.mp ho (e z) hez
  let Bτ := Metric.ball (e z).1 r
  let Bν := Metric.ball (0 : Model 2) r
  let B := Bτ ×ˢ Bν
  let D := Bτ ×ˢ (Bν \ {0})
  have hDB : D ⊆ B := fun w hw => ⟨hw.1, hw.2.1⟩
  have hB : B ⊆ e '' c.source := by
    change Metric.ball (e z).1 r ×ˢ Metric.ball (0 : Model 2) r ⊆ _
    rw [← hN, ball_prod_same, Prod.eta]
    exact hrSub
  have hS : e.symm '' B ⊆ c.source := by
    rintro y ⟨w,hw,rfl⟩
    obtain ⟨v,hv,he⟩ := hB hw
    rw [← he,e.symm_apply_apply]
    exact hv
  have hS' : e.symm '' D ⊆ c.source := (image_mono hDB).trans hS
  let U := c '' (e.symm '' B)
  have hU : IsOpen U := c.isOpen_image_of_subset_source
    (e.symm.isOpenMap _ (Metric.isOpen_ball.prod Metric.isOpen_ball)) hS
  have hqU : q ∈ U := by
    refine ⟨z, ⟨e z, ⟨Metric.mem_ball_self hr, ?_⟩, e.symm_apply_apply z⟩, hcz⟩
    rw [hN]
    exact Metric.mem_ball_self hr
  have hAxis (w : Model 2 × Model 2) (hw : w ∈ B) :
      c (e.symm w) ∈ Z ↔ w.2 = 0 := by
    have hs : e.symm w ∈ c.source := hS ⟨w,hw,rfl⟩
    rw [C.surface_iff (e.symm w) hs, ← split_normal_eq_zero, e.apply_symm_apply]
  have hDelete : U \ Z = c '' (e.symm '' D) := by
    ext y
    constructor
    · rintro ⟨⟨_,⟨w,hw,rfl⟩,rfl⟩,hy⟩
      have hw0 : w.2 ≠ 0 := fun h => hy ((hAxis w hw).mpr h)
      exact ⟨_, ⟨w, ⟨hw.1, hw.2, fun h => hw0 (mem_singleton_iff.mp h)⟩, rfl⟩, rfl⟩
    · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩
      exact ⟨⟨_, ⟨w,hDB hw,rfl⟩,rfl⟩, fun hz =>
        hw.2.2 (mem_singleton_iff.mpr ((hAxis w (hDB hw)).mp hz))⟩
  have hDPre : IsPreconnected D :=
    (convex_ball (e z).1 r).isPreconnected.prod (preconnected_punctured_normal_ball hr)
  have hNormalDense : Bν ⊆ closure (Bν \ {0}) := by
    have hd : Dense ({(0 : Model 2)}ᶜ : Set (Model 2)) := dense_compl_singleton 0
    simpa only [sdiff_eq,inter_comm] using hd.open_subset_closure_inter
      (Metric.isOpen_ball : IsOpen Bν)
  have hBD : B ⊆ closure D := by
    intro w hw
    change w ∈ closure (Bτ ×ˢ (Bν \ {0}))
    rw [closure_prod_eq]
    exact ⟨subset_closure hw.1,hNormalDense hw.2⟩
  refine ⟨U,hU,hqU,?_⟩
  rw [hDelete]
  refine ⟨(hDPre.image _ e.symm.continuous.continuousOn).image _
    (c.continuousOn.mono hS'), ?_⟩
  rintro _ ⟨y,⟨w,hw,rfl⟩,rfl⟩
  have hY := mem_closure_image e.symm.continuous.continuousAt (hBD hw)
  exact mem_closure_image
    (c.continuousOn.continuousAt (c.open_source.mem_nhds (hS ⟨w,hw,rfl⟩))) hY

run_cmd recordBoundary "ACTUAL_COMPLETION_AND_LOCAL_CHARTS_DONE"

private theorem preconnected_open_axis_deletion
    {M : Type*} [TopologicalSpace M] [PreconnectedSpace M] (Z : Set M)
    (hLocal : ∀ q ∈ Z, ∃ U : Set M, IsOpen U ∧ q ∈ U ∧ IsPreconnected (U \ Z) ∧
      U ⊆ closure (U \ Z)) : Dense Zᶜ ∧ IsPreconnected Zᶜ := by
  classical
  have hDense : Dense Zᶜ := by
    intro q
    by_cases hq : q ∈ Z
    · obtain ⟨U,_,hqU,_,hClos⟩ := hLocal q hq
      exact closure_mono (fun _ hy => hy.2) (hClos hqU)
    · exact subset_closure hq
  refine ⟨hDense, isPreconnected_closed_iff.mpr ?_⟩
  intro F H hF hH hCover hFne hHne
  let L := Zᶜ ∩ F
  let R := Zᶜ ∩ H
  have hUnion : Zᶜ ⊆ L ∪ R := by
    intro x hx
    exact (hCover hx).imp (fun h => ⟨hx,h⟩) (fun h => ⟨hx,h⟩)
  have hClosureCover : (univ : Set M) ⊆ closure L ∪ closure R := by
    rw [← closure_union, ← hDense.closure_eq]
    exact closure_mono hUnion
  obtain ⟨q,_,hqL,hqR⟩ := isPreconnected_closed_iff.mp isPreconnected_univ
    (closure L) (closure R) isClosed_closure isClosed_closure hClosureCover
    (hFne.mono (fun _ hx => ⟨mem_univ _,subset_closure hx⟩))
    (hHne.mono (fun _ hx => ⟨mem_univ _,subset_closure hx⟩))
  by_cases hqZ : q ∈ Z
  · obtain ⟨U,hU,hqU,hD,_⟩ := hLocal q hqZ
    obtain ⟨x,hx,hxU⟩ := (closure_inter_open_nonempty_iff hU).mp ⟨q,hqL,hqU⟩
    obtain ⟨y,hy,hyU⟩ := (closure_inter_open_nonempty_iff hU).mp ⟨q,hqR,hqU⟩
    exact (isPreconnected_closed_iff.mp hD F H hF hH (fun _ h => hCover h.2)
      ⟨x,⟨hxU,hx.1⟩,hx.2⟩ ⟨y,⟨hyU,hy.1⟩,hy.2⟩).mono
      (fun _ h => ⟨h.1.2,h.2⟩)
  · exact ⟨q,hqZ,closure_minimal inter_subset_right hF hqL,
      closure_minimal inter_subset_right hH hqR⟩

theorem same_native_completion_and_deleted_axis_are_preconnected_from_the_actual_core :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let M := Completion.Ambient disk;
  let Z := Set.range (Completion.surfaceMap disk);
  let P := ASDGeometry.Complement G;
  PreconnectedSpace (GlobalBlowup disk) →
    PreconnectedSpace M ∧ DenseRange (fun q : P => (q.val : M)) ∧
      (∀ q ∈ Z, ∃ U : Set M, IsOpen U ∧ q ∈ U ∧ IsPreconnected (U \ Z) ∧ U ⊆ closure (U \ Z)) ∧
      PreconnectedSpace P := by
  intro K disk ν omega S G M Z P hCore
  let : PreconnectedSpace (GlobalBlowup disk) := hCore
  let hM : PreconnectedSpace M := preconnected_ambient_attachment (Completion.AmbientBoundary disk)
  have hLoc : ∀ q ∈ Z, ∃ U : Set M, IsOpen U ∧ q ∈ U ∧ IsPreconnected (U \ Z) ∧
      U ⊆ closure (U \ Z) := by
    intro q hq
    obtain ⟨s,rfl⟩ := hq
    exact adapted_chart_punctured_neighborhood (S.atlas.charts s).chart
      (Completion.surfaceMap disk s) (S.atlas.covers_surface s) ⟨s,rfl⟩
  obtain ⟨hDense,hPre⟩ := preconnected_open_axis_deletion Z hLoc
  have hRange : range (fun q : P => (q.val : M)) = Zᶜ := by
    ext x
    constructor
    · rintro ⟨q,rfl⟩
      exact q.property
    · intro hx
      exact ⟨⟨x,hx⟩,rfl⟩
  refine ⟨hM, ?_, hLoc, ?_⟩
  · change Dense (range (fun q : P => (q.val : M)))
    rw [hRange]
    exact hDense
  · exact isPreconnected_iff_preconnectedSpace.mp hPre

run_cmd recordBoundary "ORIGINAL_PRECONNECTED_COMPLEMENT_DONE"

end KnotHolonomy.ProofExecution20261113.OriginalASDCompletedComplementPreservesNativeCoreConnectedness
