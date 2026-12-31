import KnotHolonomy.ProofExecution20261113.OriginalASDEndHessianCylinderParametrix

noncomputable section
open Set KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development.FlatCorrespondence KnotHolonomy.ProofExecution20261021
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDBoundaryHasItsActualCountableCenteredScalarKernelCover

open Function _root_.Topology
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1126:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  if (← IO.Process.getCurrentDir).fileName == some "s" then
    IO.FS.withFile ".lake/build/log_555c3d82d2aa_B1126_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private theorem actual_coordinates_openEmbedding (K : Representative) (z₀ : Circle) :
    IsOpenEmbedding (kphiNativeChartCenter K z₀) := by
  have hSub := (complementCoordinateOpen K z₀).isOpen.isOpenEmbedding_subtypeVal
  have hChart := (complementCoordinateDiffeomorph K z₀).toHomeomorph.isOpenEmbedding
  exact kphiNativeActualCE.toHomeomorph.isOpenEmbedding.comp (hSub.comp hChart)

private theorem centered_coordinates_openEmbedding
    (K : Representative) (z₀ : Circle) (p : Complement K) :
    IsOpenEmbedding (kphiNativeCenteredCoordinates K z₀ p) := by
  have h := (Homeomorph.addRight (-kphiNativeChartCenter K z₀ p)).isOpenEmbedding.comp
    (actual_coordinates_openEmbedding K z₀)
  change IsOpenEmbedding (fun q : Complement K =>
    kphiNativeChartCenter K z₀ q + -kphiNativeChartCenter K z₀ p) at h
  change IsOpenEmbedding (fun q : Complement K =>
    kphiNativeChartCenter K z₀ q - kphiNativeChartCenter K z₀ p)
  simpa only [sub_eq_add_neg] using h

private theorem centered_coordinates_mem_domain
    (K : Representative) (z₀ : Circle) (p q : Complement K) :
    kphiNativeCenteredCoordinates K z₀ p q ∈ kphiNativeCenteredDomain K z₀ p := by
  change kphiNativeActualCE.symm
    ((kphiNativeActualCE (complementCoordinates K z₀ q) -
      kphiNativeChartCenter K z₀ p) + kphiNativeChartCenter K z₀ p) ∈
    complementCoordinateOpen K z₀
  simpa only [sub_add_cancel, ContinuousLinearEquiv.symm_apply_apply] using
    complementCoordinates_mem K z₀ q

private theorem psi_recovers_point
    (K : Representative) (z₀ : Circle) (p q : Complement K) :
    kphiNativePsi K z₀ p (kphiNativeCenteredCoordinates K z₀ p q) = q := by
  classical
  rw [kphiNativePsi, dite_eq_left (centered_coordinates_mem_domain K z₀ p q)]
  simp only [kphiNativeCenteredCoordinates, sub_add_cancel,
    ContinuousLinearEquiv.symm_apply_apply]
  change (complementCoordinateDiffeomorph K z₀).symm
    ((complementCoordinateDiffeomorph K z₀) q) = q
  exact (complementCoordinateDiffeomorph K z₀).symm_apply_apply q

private theorem coordinates_recover_psi
    (K : Representative) (z₀ : Circle) (p : Complement K)
    (x : NativeWL1R3) (hx : x ∈ kphiNativeCenteredDomain K z₀ p) :
    kphiNativeCenteredCoordinates K z₀ p (kphiNativePsi K z₀ p x) = x := by
  classical
  rw [kphiNativePsi, dite_eq_left hx]
  let y : complementCoordinateOpen K z₀ :=
    ⟨kphiNativeActualCE.symm (x + kphiNativeChartCenter K z₀ p), hx⟩
  have hy : complementCoordinates K z₀
      ((complementCoordinateDiffeomorph K z₀).symm y) = y.val :=
    congrArg Subtype.val ((complementCoordinateDiffeomorph K z₀).apply_symm_apply y)
  change kphiNativeActualCE (complementCoordinates K z₀
    ((complementCoordinateDiffeomorph K z₀).symm y)) -
      kphiNativeChartCenter K z₀ p = x
  rw [hy]
  simp only [y, ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel_right]

private theorem psi_continuous_on_domain (K : Representative) (z₀ : Circle) (p : Complement K) :
    ContinuousOn (kphiNativePsi K z₀ p) (kphiNativeCenteredDomain K z₀ p) := by
  classical
  let U := kphiNativeCenteredDomain K z₀ p
  let f (x : U) : complementCoordinateOpen K z₀ :=
    ⟨kphiNativeActualCE.symm (x.val + kphiNativeChartCenter K z₀ p), x.property⟩
  have hf : Continuous f :=
    (kphiNativeActualCE.symm.continuous.comp (continuous_subtype_val.add continuous_const)).subtype_mk _
  rw [continuousOn_iff_continuous_domRestrict]
  exact ((complementCoordinateDiffeomorph K z₀).toHomeomorph.symm.continuous.comp hf).congr
    (fun x => by
      change (complementCoordinateDiffeomorph K z₀).symm (f x) = kphiNativePsi K z₀ p x.val
      rw [kphiNativePsi, dite_eq_left x.property])

private theorem centered_patch_subset_domain (K : Representative) (z₀ : Circle) (p : Complement K) :
    kphiNativeCenteredPatch K z₀ p ⊆ kphiNativeCenteredDomain K z₀ p := by
  rintro x ⟨q,_,rfl⟩
  exact centered_coordinates_mem_domain K z₀ p q

private theorem exists_closed_ball_in_centered_patch
    (K : Representative) (z₀ : Circle) (p : Complement K) :
    ∃ R : ℝ, 0 < R ∧ Metric.closedBall (0 : NativeWL1R3) R ⊆
      kphiNativeCenteredPatch K z₀ p := by
  have hOpen : IsOpen (kphiNativeCenteredPatch K z₀ p) :=
    (centered_coordinates_openEmbedding K z₀ p).isOpenMap _
      ((complementSimplyConnectedOpenCover K).isOpen_baseSet (kphiNativePatchIndex K p))
  have hCenter : (0 : NativeWL1R3) ∈ kphiNativeCenteredPatch K z₀ p :=
    ⟨p,(complementSimplyConnectedOpenCover K).mem_baseSet_at p,sub_self _⟩
  obtain ⟨ε,hε,hBall⟩ := Metric.isOpen_iff.mp hOpen 0 hCenter
  exact ⟨ε / 2, half_pos hε, fun _ hx => hBall
    (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx).trans_lt (half_lt_self hε)))⟩

run_cmd recordBoundary "ACTUAL_CENTERED_COORDINATES_INVERSE_AND_CLOSED_BALLS"

private theorem convex_preimage_simply_connected {X : Type} [TopologicalSpace X]
    {f : X → NativeWL1R3} (hf : IsEmbedding f) {s : Set NativeWL1R3}
    (hs : Convex ℝ s) (hne : s.Nonempty) (hRange : s ⊆ range f) :
    IsSimplyConnected (f ⁻¹' s) := by
  have hImage : f '' (f ⁻¹' s) = s := image_preimage_eq_of_subset hRange
  apply hf.isSimplyConnected_image.mp
  rw [hImage]
  let : ContractibleSpace s := hs.contractibleSpace hne
  change SimplyConnectedSpace s
  infer_instance

private theorem centered_ball_image
    (K : Representative) (z₀ : Circle) (p : Complement K) {r : ℝ}
    (hPatch : Metric.ball (0 : NativeWL1R3) r ⊆ kphiNativeCenteredPatch K z₀ p) :
    kphiNativeCenteredCoordinates K z₀ p ''
        (kphiNativeCenteredCoordinates K z₀ p ⁻¹' Metric.ball (0 : NativeWL1R3) r) =
      Metric.ball (0 : NativeWL1R3) r :=
  image_preimage_eq_of_subset (hPatch.trans (image_subset_range _ _))

private theorem centered_ball_simply_connected
    (K : Representative) (z₀ : Circle) (p : Complement K) {r : ℝ} (hr : 0 < r)
    (hPatch : Metric.ball (0 : NativeWL1R3) r ⊆ kphiNativeCenteredPatch K z₀ p) :
    IsSimplyConnected (kphiNativeCenteredCoordinates K z₀ p ⁻¹' Metric.ball (0 : NativeWL1R3) r) :=
  convex_preimage_simply_connected (centered_coordinates_openEmbedding K z₀ p).isEmbedding
    (convex_ball _ _) ⟨0,Metric.mem_ball_self hr⟩ (hPatch.trans (image_subset_range _ _))

private theorem closed_ball_pullback_compact
    (K : Representative) (z₀ : Circle) (p : Complement K) {r : ℝ}
    (hPatch : Metric.closedBall (0 : NativeWL1R3) r ⊆ kphiNativeCenteredPatch K z₀ p) :
    IsCompact (kphiNativeCenteredCoordinates K z₀ p ⁻¹' Metric.closedBall (0 : NativeWL1R3) r) := by
  let C := Metric.closedBall (0 : NativeWL1R3) r
  have hDom : C ⊆ kphiNativeCenteredDomain K z₀ p :=
    hPatch.trans (centered_patch_subset_domain K z₀ p)
  have hEq : kphiNativeCenteredCoordinates K z₀ p ⁻¹' C = kphiNativePsi K z₀ p '' C := by
    ext q
    constructor
    · intro hq
      exact ⟨kphiNativeCenteredCoordinates K z₀ p q, hq, psi_recovers_point K z₀ p q⟩
    · rintro ⟨x,hx,rfl⟩
      change kphiNativeCenteredCoordinates K z₀ p (kphiNativePsi K z₀ p x) ∈ C
      rw [coordinates_recover_psi K z₀ p x (hDom hx)]
      exact hx
  rw [hEq]
  exact (isCompact_closedBall _ _).image_of_continuousOn ((psi_continuous_on_domain K z₀ p).mono hDom)

private theorem centered_ball_eq_global_ball_preimage
    (K : Representative) (z₀ : Circle) (p : Complement K) (r : ℝ) :
    (kphiNativeCenteredCoordinates K z₀ p ⁻¹' Metric.ball (0 : NativeWL1R3) r) =
      kphiNativeChartCenter K z₀ ⁻¹' Metric.ball (kphiNativeChartCenter K z₀ p) r := by
  ext q
  change dist (kphiNativeChartCenter K z₀ q - kphiNativeChartCenter K z₀ p) 0 < r ↔
    dist (kphiNativeChartCenter K z₀ q) (kphiNativeChartCenter K z₀ p) < r
  simp only [dist_eq_norm, sub_zero]

private theorem global_ball_in_coordinate_range
    (K : Representative) (z₀ : Circle) (p : Complement K) {r : ℝ}
    (hPatch : Metric.ball (0 : NativeWL1R3) r ⊆ kphiNativeCenteredPatch K z₀ p) :
    Metric.ball (kphiNativeChartCenter K z₀ p) r ⊆ range (kphiNativeChartCenter K z₀) := by
  intro x hx
  have hBall : x - kphiNativeChartCenter K z₀ p ∈ Metric.ball (0 : NativeWL1R3) r := by
    simpa only [Metric.mem_ball, dist_eq_norm, sub_zero] using hx
  obtain ⟨q,_,hq⟩ := hPatch hBall
  change kphiNativeChartCenter K z₀ q - kphiNativeChartCenter K z₀ p =
    x - kphiNativeChartCenter K z₀ p at hq
  exact ⟨q,sub_left_injective hq⟩

run_cmd recordBoundary "ACTUAL_BALL_IMAGES_COMPACTNESS_AND_CONVEXITY"

theorem the_original_boundary_has_the_literal_countable_centered_kernel_cover :
∀ (K : Representative) (z₀ : Circle),
  ∃ (Rgeom : Complement K → ℝ) (S : Set (Complement K))
    (D : SimplyConnectedOpenCover (Complement K) S),
    Task0608KernelClasses.fixedGeometry K z₀ Rgeom S D
:= by

  intro K z₀
  classical
  choose Rgeom hRPos hRPatch using exists_closed_ball_in_centered_patch K z₀
  let U (p : Complement K) : Set (Complement K) :=
    kphiNativeCenteredCoordinates K z₀ p ⁻¹' Metric.ball (0 : NativeWL1R3) (Rgeom p / 2)
  have hBig (p : Complement K) :
      Metric.ball (0 : NativeWL1R3) (Rgeom p) ⊆ kphiNativeCenteredPatch K z₀ p :=
    Metric.ball_subset_closedBall.trans (hRPatch p)
  have hSmall (p : Complement K) :
      Metric.ball (0 : NativeWL1R3) (Rgeom p / 2) ⊆ kphiNativeCenteredPatch K z₀ p :=
    (Metric.ball_subset_ball (half_lt_self (hRPos p)).le).trans (hBig p)
  have hCenter (p : Complement K) : p ∈ U p := by
    change kphiNativeCenteredCoordinates K z₀ p p ∈ Metric.ball (0 : NativeWL1R3) (Rgeom p / 2)
    rw [show kphiNativeCenteredCoordinates K z₀ p p = 0 from sub_self _]
    exact Metric.mem_ball_self (half_pos (hRPos p))
  have hOpen (p : Complement K) : IsOpen (U p) :=
    Metric.isOpen_ball.preimage (centered_coordinates_openEmbedding K z₀ p).continuous
  have hCover : (univ : Set (Complement K)) ⊆ ⋃ p, U p := by
    intro p _
    exact mem_iUnion.mpr ⟨p,hCenter p⟩
  obtain ⟨S,hS,hSubcover⟩ := isLindelof_univ.elim_countable_subcover U hOpen hCover
  have hAt (q : Complement K) : ∃ i : S, q ∈ U i.val := by
    obtain ⟨p,hp,hq⟩ := mem_iUnion₂.mp (hSubcover (mem_univ q))
    exact ⟨⟨p,hp⟩,hq⟩
  choose indexAt hAtMem using hAt
  let D : SimplyConnectedOpenCover (Complement K) S :=
    { baseSet := fun i => U i.val
      isOpen_baseSet := fun i => hOpen i.val
      simplyConnected := fun i => centered_ball_simply_connected K z₀ i.val
        (half_pos (hRPos i.val)) (hSmall i.val)
      indexAt := indexAt
      mem_baseSet_at := hAtMem }
  refine ⟨Rgeom,S,D,?_⟩
  rw [Task0608KernelClasses.fixedGeometry_value_rfl]
  refine ⟨hS,fun p => ⟨hRPos p,hRPatch p⟩,?_,?_,?_⟩
  · intro i
    let p := i.val
    refine ⟨half_pos (hRPos p),half_lt_self (hRPos p),rfl,hCenter p,?_,
      Metric.isOpen_ball.preimage (centered_coordinates_openEmbedding K z₀ p).continuous,
      centered_ball_simply_connected K z₀ p (hRPos p) (hBig p),
      closed_ball_pullback_compact K z₀ p (hRPatch p),?_,
      centered_ball_image K z₀ p (hSmall p),?_,psi_recovers_point K z₀ p⟩
    · exact preimage_mono (Metric.ball_subset_ball (half_lt_self (hRPos p)).le)
    · intro q hq
      change kphiNativeCenteredCoordinates K z₀ p q ∈
        Metric.closedBall (0 : NativeWL1R3) (Rgeom p) at hq
      obtain ⟨q', hq', hEq⟩ := hRPatch p hq
      have hqeq : q' = q := (centered_coordinates_openEmbedding K z₀ p).isEmbedding.injective hEq
      rw [← hqeq]
      exact hq'
    · intro x hx
      have hDom := centered_patch_subset_domain K z₀ p (hRPatch p hx)
      refine ⟨?_,?_⟩
      · obtain ⟨q,hq,hEq⟩ := hRPatch p hx
        rw [← hEq,psi_recovers_point]
        exact hq
      · have hEq := coordinates_recover_psi K z₀ p x hDom
        change kphiNativeChartCenter K z₀ (kphiNativePsi K z₀ p x) -
          kphiNativeChartCenter K z₀ p = x at hEq
        exact sub_eq_iff_eq_add.mp hEq
  · intro i j q
    change kphiNativeChartCenter K z₀ q - kphiNativeChartCenter K z₀ i.val =
      (kphiNativeChartCenter K z₀ q - kphiNativeChartCenter K z₀ j.val) +
        (kphiNativeChartCenter K z₀ j.val - kphiNativeChartCenter K z₀ i.val)
    abel
  · intro t ht hNonempty
    let A (i : S) : Set NativeWL1R3 :=
      Metric.ball (kphiNativeChartCenter K z₀ i.val) (Rgeom i.val / 2)
    let V := ⋂ i ∈ t, A i
    have hBallEq (i : S) : D.baseSet i = kphiNativeChartCenter K z₀ ⁻¹' A i :=
      centered_ball_eq_global_ball_preimage K z₀ i.val (Rgeom i.val / 2)
    have hFib : (⋂ i ∈ t, D.baseSet i) = kphiNativeChartCenter K z₀ ⁻¹' V := by
      ext q
      simp only [V, mem_iInter, hBallEq, mem_preimage]
    have hConvex : Convex ℝ V := convex_iInter fun i => convex_iInter fun _ => convex_ball _ _
    have hVNonempty : V.Nonempty := by
      rw [hFib] at hNonempty
      obtain ⟨q,hq⟩ := hNonempty
      exact ⟨kphiNativeChartCenter K z₀ q,hq⟩
    obtain ⟨i,hi⟩ := ht
    have hRange : V ⊆ range (kphiNativeChartCenter K z₀) := by
      intro x hx
      exact global_ball_in_coordinate_range K z₀ i.val (hSmall i.val) (mem_iInter₂.mp hx i hi)
    rw [hFib]
    exact convex_preimage_simply_connected (actual_coordinates_openEmbedding K z₀).isEmbedding
      hConvex hVNonempty hRange

run_cmd recordBoundary "ACTUAL_COUNTABLE_CENTERED_COVER_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDBoundaryHasItsActualCountableCenteredScalarKernelCover
