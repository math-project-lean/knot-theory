import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmNativeDescent
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmCoverMetric

noncomputable section
open Filter Set Manifold KnotHolonomy.Unknotting.KnotType KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.ProofContracts20261013.ModuliFourGeometry Bundle KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped ContDiff Manifold _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 16000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDScalarFullAxisCutoffsDescendAcrossTheActualAtlas

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1148:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_df81078e98ec_B1148_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private theorem glue_smooth_reads
    (U regular : Set (Model 4)) (hreg : regular ⊆ U)
    (hdense : U ⊆ closure regular) (raw : Model 4 → ASDAdjoint.AdjointModel)
    (hlocal : ∀ x : U, ∃ W : Set (Model 4), ∃ g : Model 4 → ASDAdjoint.AdjointModel,
      IsOpen W ∧ x.val ∈ W ∧ W ⊆ U ∧ ContDiffOn ℝ ∞ g W ∧
        EqOn g raw (W ∩ regular)) :
    ∃ f : Model 4 → ASDAdjoint.AdjointModel, ContDiffOn ℝ ∞ f U ∧ EqOn f raw regular := by
  classical
  choose W g hWo hxW hWU hg hread using hlocal
  let f : Model 4 → ASDAdjoint.AdjointModel := fun y => if hy : y ∈ U then g ⟨y, hy⟩ y else 0
  have agree (x y : U) : EqOn (g x) (g y) (W x ∩ W y) := by
    apply Set.EqOn.of_subset_closure (s := regular ∩ (W x ∩ W y))
    · intro p hp
      exact (hread x ⟨hp.2.1, hp.1⟩).trans (hread y ⟨hp.2.2, hp.1⟩).symm
    · exact (hg x).continuousOn.mono inter_subset_left
    · exact (hg y).continuousOn.mono inter_subset_right
    · exact inter_subset_right
    · intro p hp
      exact (hWo x |>.inter (hWo y)).closure_inter ⟨hdense (hWU x hp.1), hp⟩
  refine ⟨f, ?_, ?_⟩
  · intro x hx
    let X : U := ⟨x, hx⟩
    apply ContDiffAt.contDiffWithinAt
    apply ((hg X x (hxW X)).contDiffAt ((hWo X).mem_nhds (hxW X))).congr_of_eventuallyEq
    filter_upwards [(hWo X).mem_nhds (hxW X)] with y hy
    have hyU := hWU X hy
    let Y : U := ⟨y, hyU⟩
    exact (dite_eq_left hyU).trans (agree Y X ⟨hxW Y, hy⟩)
  · intro x hx
    let X : U := ⟨x, hreg hx⟩
    exact (dite_eq_left (hreg hx)).trans (hread X ⟨hxW X, hx⟩)

run_cmd recordBoundary "SMOOTH_GERM_GLUE_CHECKED"

set_option linter.style.haveILetI false in
theorem the_same_full_axis_equivariant_scalar_cutoff_descends_and_is_smooth_in_the_actual_atlas :
∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  let C := S.atlas.charts s;
  let U := ASDGeometry.uniformizingSource G ν C.chart;
  let phi := ASDGeometry.uniformizingMap G ν C.chart;
  ∀ (θ : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Model 4) ASDAdjoint.AdjointModel),
    ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ U →
    (∀ (j : ℤ) (z : Model 4) (v : Fin 0 → Model 4),
      θ (ASDAdjoint.deckCoordinates ν j z)
        (fun o => fderiv ℝ (ASDAdjoint.deckCoordinates ν j) z (v o)) =
      C.isotropy j (θ z v)) →
    let T := actualOriginalCoverTensorDescend S hGeom s 0 θ;
    let A := phi '' tsupport θ;
    IsCompact A ∧
    (∀ q : P, q.val ∉ A → T q = 0) ∧
    CovariantSobolev.SmoothTensor (n := 4) (V := ASDAdjoint.Fiber S.bundle)
      ASDAdjoint.AdjointModel T ∧
    ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 0 T ∧
    ∀ (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart) (v : Fin 0 → Model 4),
      C.fiberIsometry z (T (ASDAdjoint.coverPoint ν C.chart z)
        (fun i => ASDAdjoint.coverTangent ν C.chart z (v i))) = θ z.val v

:= by
  classical
  intro K d ν omega S hGeom s
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let C := S.atlas.charts s
  let U := ASDGeometry.uniformizingSource G ν C.chart
  let phi := ASDGeometry.uniformizingMap G ν C.chart
  dsimp only
  intro θ hθ hComp hSupp hDeck
  let T := actualOriginalCoverTensorDescend S hGeom s 0 θ
  let A := phi '' tsupport θ
  have hA : IsCompact A :=
    hComp.image_of_continuousOn (fun x hx =>
      (actual_original_uniformizing_map_continuousAt G ν C.chart x (hSupp hx)).continuousWithinAt)
  have hZero : ∀ q : P, q.val ∉ A → T q = 0 := by
    intro q hq
    by_cases hImage : ∃ w : ASDAdjoint.OffAxisSource (G := G) ν C.chart,
        ASDAdjoint.coverPoint ν C.chart w = q
    · obtain ⟨w, rfl⟩ := hImage
      have hw : w.val ∉ tsupport θ := fun hx => hq ⟨w, hx, rfl⟩
      have hwθ : θ w.val = 0 := image_eq_zero_of_notMem_tsupport hw
      change actualOriginalCoverTensorDescend S hGeom s 0 θ (ASDAdjoint.coverPoint ν C.chart w) = 0
      rw [actual_original_cover_tensor_descend_at_cover S hGeom s 0 θ hDeck w, hwθ]
      apply ContinuousMultilinearMap.ext
      intro v
      change (C.fiberIsometry w).symm (0 : ASDAdjoint.AdjointModel) = 0
      exact (C.fiberIsometry w).symm.map_zero
    · exact actual_original_cover_tensor_descend_zero_off_image S hGeom s 0 θ q hImage
  have hRead := actual_original_descended_tensor_cover_read S hGeom s 0 θ hDeck
  refine ⟨hA, hZero, ?_, ?_, hRead⟩
  · change CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T
    dsimp only [CovariantSobolev.SmoothTensor]
    intro a index z hz
    let q : P := (extChartAt (𝓡 4) a).symm z
    by_cases hImage : ∃ w : ASDAdjoint.OffAxisSource (G := G) ν C.chart,
        ASDAdjoint.coverPoint ν C.chart w = q
    · exact (actual_original_descended_tensor_native_coordinate_contDiffAt S hGeom s 0 θ
        hθ.contDiffOn hDeck a z index hz.1 hz.2 hImage).contDiffWithinAt
    · have hqA : q.val ∉ A := by
        rintro ⟨w, hw, hValue⟩
        have hOff : w ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart := by
          refine ⟨hSupp hw, ?_⟩
          change phi w ∉ _
          rw [hValue]
          exact q.property
        exact hImage ⟨⟨w, hOff⟩, Subtype.ext hValue⟩
      let e := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) a
      have hInverse : ContMDiffAt 𝓘(ℝ,Model 4) (𝓡 4) ∞ (extChartAt (𝓡 4) a).symm z :=
        ((contMDiffOn_extChartAt_symm a) z hz.1).contMDiffAt
          ((isOpen_extChartAt_target (I := 𝓡 4) a).mem_nhds hz.1)
      have hNoA : ∀ᶠ x : Model 4 in 𝓝 z, ((extChartAt (𝓡 4) a).symm x).val ∉ A :=
        (continuous_subtype_val.continuousAt.comp hInverse.continuousAt).tendsto
          (hA.isClosed.isOpen_compl.mem_nhds hqA)
      have hJevent : ∀ᶠ x : Model 4 in 𝓝 z, (extChartAt (𝓡 4) a).symm x ∈ e.baseSet :=
        hInverse.continuousAt.tendsto (e.open_baseSet.mem_nhds hz.2)
      have hzeroSmooth : ContDiffAt ℝ ∞ (fun x : Model 4 =>
          (e (⟨(extChartAt (𝓡 4) a).symm x, T ((extChartAt (𝓡 4) a).symm x)
            (fun j => chartFrame a x (index j))⟩ :
            TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle))).2) z := by
        apply contDiffAt_const.congr_of_eventuallyEq
        filter_upwards [hNoA, hJevent] with x hxA hxJ
        rw [hZero ((extChartAt (𝓡 4) a).symm x) hxA]
        change (e (⟨(extChartAt (𝓡 4) a).symm x,
          (0 : ASDAdjoint.Fiber S.bundle ((extChartAt (𝓡 4) a).symm x))⟩ :
          TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle))).2 = 0
        rw [← e.continuousLinearMapAt_apply_of_mem (R := ℝ) hxJ]
        exact (e.continuousLinearMapAt ℝ _).map_zero
      exact hzeroSmooth.contDiffWithinAt
  · intro t
    let D := S.atlas.charts t
    let V := ASDGeometry.uniformizingSource G ν D.chart
    let regular := ASDAdjoint.OffAxisSource (G := G) ν D.chart
    let psi := ASDGeometry.uniformizingMap G ν D.chart
    let rawTensor := actualOriginalNativeTensorRawCoverRead S.bundle D 0 T
    let raw : Model 4 → ASDAdjoint.AdjointModel := fun x => rawTensor x 0
    let eval0 := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => Model 4)
      ASDAdjoint.AdjointModel (0 : Fin 0 → Model 4)
    have hθeval : ContDiff ℝ ∞ (fun x => θ x 0) := by
      change ContDiff ℝ ∞ (eval0 ∘ θ)
      exact eval0.contDiff.comp hθ
    have hV : IsOpen V := D.uniformizing_open
    have hreg : regular ⊆ V := fun _ hx => hx.1
    have hdense : V ⊆ closure regular := actual_full_source_subset_closure_off_axis ν D.chart
    have raw_value (x : regular) :
        raw x.val = D.fiberIsometry x (T (ASDAdjoint.coverPoint ν D.chart x) 0) := by
      change rawTensor x.val 0 = _
      rw [actual_original_native_tensor_raw_cover_read_apply S.bundle D 0 T x]
      congr 2
      exact Subsingleton.elim _ _
    have hlocal (x : V) : ∃ W : Set (Model 4), ∃ g : Model 4 → ASDAdjoint.AdjointModel,
        IsOpen W ∧ x.val ∈ W ∧ W ⊆ V ∧ ContDiffOn ℝ ∞ g W ∧
          EqOn g raw (W ∩ regular) := by
      by_cases hbaseA : psi x.val ∈ A
      · obtain ⟨w, hw, hbase⟩ := hbaseA
        obtain ⟨F, hxF, _⟩ := S.atlas.overlap t s x.val w x.property (hSupp hw) hbase.symm
        let g : Model 4 → ASDAdjoint.AdjointModel := fun y => (F.linear y).symm (θ (F.change y) 0)
        have hg : ContDiffOn ℝ ∞ g F.change.source :=
          F.linear_inverse_smooth.clm_apply (hθeval.comp_contDiffOn F.smooth)
        refine ⟨F.change.source, g, F.change.open_source, hxF, F.source_subset, hg, ?_⟩
        intro y hy
        let Y : regular := ⟨y, hy.2⟩
        have hyImage := F.base_agreement y hy.1
        let Z : ASDAdjoint.OffAxisSource (G := G) ν C.chart :=
          ⟨F.change y, F.target_subset (F.change.map_source hy.1), hyImage ▸ Y.property.2⟩
        have hq : ASDAdjoint.coverPoint ν C.chart Z = ASDAdjoint.coverPoint ν D.chart Y :=
          Subtype.ext hyImage
        have htransport : (hq.symm ▸ T (ASDAdjoint.coverPoint ν D.chart Y) 0) =
            T (ASDAdjoint.coverPoint ν C.chart Z) 0 := by
          exact (actual_original_native_tensor_field_eval_transport S.bundle 0 T _ _ hq.symm
            (0 : Fin 0 → Model 4)).symm
        have htrans := F.actual_transition Y Z hy.1 rfl hq (T (ASDAdjoint.coverPoint ν D.chart Y) 0)
        rw [htransport] at htrans
        have hr := hRead Z (0 : Fin 0 → Model 4)
        have hv : (fun i : Fin 0 => ASDAdjoint.coverTangent ν C.chart Z ((0 : Fin 0 → Model 4) i)) = 0 :=
          Subsingleton.elim _ _
        rw [hv] at hr
        change (F.linear y).symm (θ Z.val 0) = raw Y.val
        rw [raw_value Y, ← hr, ← htrans]
        exact (F.linear y).symm_apply_apply _
      · let W : Set (Model 4) := V ∩ psi ⁻¹' Aᶜ
        have hPsi : ContinuousOn psi V := fun y hy =>
          (actual_original_uniformizing_map_continuousAt G ν D.chart y hy).continuousWithinAt
        have hW : IsOpen W := hPsi.isOpen_inter_preimage hV hA.isClosed.isOpen_compl
        refine ⟨W, fun _ => 0, hW, ⟨x.property, hbaseA⟩, inter_subset_left, contDiffOn_const, ?_⟩
        intro y hy
        let Y : regular := ⟨y, hy.2⟩
        have hyA : (ASDAdjoint.coverPoint ν D.chart Y).val ∉ A := hy.1.2
        change 0 = raw Y.val
        rw [raw_value Y, hZero _ hyA]
        exact ((D.fiberIsometry Y).map_zero).symm
    obtain ⟨f, hf, hfRead⟩ := glue_smooth_reads V regular hreg hdense raw hlocal
    let uncurry := ContinuousMultilinearMap.uncurry0 ℝ (Model 4) (G' := ASDAdjoint.AdjointModel)
    have hUncurry : IsBoundedLinearMap ℝ uncurry := by
      refine ⟨⟨?_, ?_⟩, ⟨1, zero_lt_one, ?_⟩⟩
      · intro a b
        exact ContinuousMultilinearMap.ext (fun _ => rfl)
      · intro c a
        exact ContinuousMultilinearMap.ext (fun _ => rfl)
      · intro a
        change ‖ContinuousMultilinearMap.uncurry0 ℝ (Model 4) a‖ ≤ 1 * ‖a‖
        simp only [ContinuousMultilinearMap.uncurry0_norm, one_mul, le_refl]
    let lift := uncurry ∘ f
    have hLift : ContDiffOn ℝ ∞ lift V := hUncurry.contDiff.comp_contDiffOn hf
    have lift_value (x : Model 4) (v : Fin 0 → Model 4) : lift x v = f x := rfl
    refine ⟨lift, hLift, ?_, ?_⟩
    · intro z v
      rw [lift_value, hfRead z.property, raw_value z]
      congr 2
      exact Subsingleton.elim _ _
    · intro k x hx _v
      rw [lift_value, lift_value]
      let Dk := ASDAdjoint.deckCoordinates ν k
      have hDk : MapsTo Dk V V := D.deck_source k
      have hDkCont : Continuous Dk := continuous_iff_continuousAt.mpr fun y =>
        (actual_original_deck_coordinates_hasFDerivAt ν k y).continuousAt
      have hLeft : ContinuousOn (f ∘ Dk) V := hf.continuousOn.comp hDkCont.continuousOn hDk
      have hRight : ContinuousOn (fun y => D.isotropy k (f y)) V :=
        ((D.isotropy k).continuous.comp_continuousOn hf.continuousOn)
      have heq : EqOn (f ∘ Dk) (fun y => D.isotropy k (f y)) regular := by
        intro y hy
        have hDy := actual_original_deck_preserves_off_axis_source S.bundle D k y hy
        have hv : (fun j : Fin 0 => fderiv ℝ Dk y ((0 : Fin 0 → Model 4) j)) = 0 :=
          Subsingleton.elim _ _
        have hRaw := actual_original_native_tensor_raw_cover_read_deck S.bundle D 0 T k y
          (0 : Fin 0 → Model 4)
        rw [hv] at hRaw
        exact (hfRead hDy).trans (hRaw.trans (congrArg (D.isotropy k) (hfRead hy).symm))
      exact (heq.of_subset_closure hLeft hRight hreg hdense) hx

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDScalarFullAxisCutoffsDescendAcrossTheActualAtlas
