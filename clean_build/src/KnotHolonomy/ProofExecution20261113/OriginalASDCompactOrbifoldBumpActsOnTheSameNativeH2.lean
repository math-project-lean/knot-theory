import KnotHolonomy.ProofExecution20261113.OriginalASDCoreJetsAreBoundedOnTheSameCompactPhysicalSlab
import KnotHolonomy.ProofExecution20261113.OriginalASDAtlasChartHasItsActualFiniteDeckAndAxisCenter
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel
import KnotHolonomy.ProofExecution20261113.OriginalASDLocalBodyPlateausGiveTheActualFiniteNativeSquarePartition

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

open KnotHolonomy.ProofExecution20261113

open KnotHolonomy.ProofExecution20261113

namespace KnotHolonomy.ProofExecution20261113.OriginalASDCompactOrbifoldBumpActsOnTheSameNativeH2

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1326:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_71d128e95539_B1326_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"


open _root_.Topology
open PhysicalTangentMetric
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option linter.unusedTactic false

private theorem bound_from_open_neighborhoods
    {M P I : Type*} [TopologicalSpace M] (base : P → M) (F : P → I → ℝ)
    (Q : Set M) (hQ : IsCompact Q)
    (localBound : ∀ x : M, ∃ O : Set M, IsOpen O ∧ x ∈ O ∧
      ∃ C > (0 : ℝ), ∀ p : P, base p ∈ O → ∀ j : I, F p j ≤ C) :
    ∃ C > (0 : ℝ), ∀ p : P, base p ∈ Q → ∀ j : I, F p j ≤ C := by
  classical
  choose O hOpen hCenter C hPos hBound using localBound
  have hCover : Q ⊆ ⋃ x : M, O x := fun x _ => Set.mem_iUnion.mpr ⟨x,hCenter x⟩
  obtain ⟨t, ht⟩ := hQ.elim_finite_subcover O hOpen hCover
  have hSum : 0 ≤ ∑ x ∈ t, C x := Finset.sum_nonneg fun _ _ => (hPos _).le
  refine ⟨1 + ∑ x ∈ t, C x, by positivity, ?_⟩
  intro p hp j
  obtain ⟨x,hx⟩ := Set.mem_iUnion.mp (ht hp)
  obtain ⟨hxt,hxp⟩ := Set.mem_iUnion.mp hx
  have hSingle : C x ≤ ∑ y ∈ t, C y :=
    Finset.single_le_sum (f := C) (fun y _ => (hPos y).le) hxt
  exact (hBound x p hxp j).trans (hSingle.trans (le_add_of_nonneg_left zero_le_one))

private theorem finite_family_compact_bound {V I : Type*} [TopologicalSpace V] [Fintype I]
    (D : Set V) (hD : IsCompact D) (F : I → V → ℝ)
    (hF : ∀ i, ContinuousOn (F i) D) :
    ∃ C > (0 : ℝ), ∀ i x, x ∈ D → F i x ≤ C := by
  classical
  choose c hc using fun i => hD.bddAbove_image (hF i)
  have hSum : 0 ≤ ∑ i, max 0 (c i) := Finset.sum_nonneg fun _ _ => le_max_left _ _
  refine ⟨1 + ∑ i, max 0 (c i), by positivity, ?_⟩
  intro i x hx
  exact (hc i ⟨x,hx,rfl⟩).trans
    ((le_max_right 0 (c i)).trans
      ((Finset.single_le_sum (fun _ _ => le_max_left _ _) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_left zero_le_one)))

private theorem actual_uniformizing_open_image
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (ν : ℕ) (hν : 0 < ν) (C : ASDGeometry.AdaptedNormalChart G)
    (O : Set (Model 4)) (hO : IsOpen O)
    (hOU : O ⊆ ASDGeometry.uniformizingSource G ν C) :
    IsOpen (ASDGeometry.uniformizingMap G ν C '' O) := by
  let B := ASDGeometry.normalUniformizingCoordinates ν
  obtain ⟨_, _, hOpen, _, _⟩ :=
    OriginalASDNormalUniformizerIsTheSameOpenDeckQuotient.the_actual_radius_preserving_normal_uniformizer_is_the_same_open_integer_deck_quotient ν hν
  have hSource : B '' O ⊆ C.chart.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact hOU hz
  have h := C.chart.isOpen_image_of_subset_source (hOpen O hO) hSource
  change IsOpen ((fun z : Model 4 => C.chart (B z)) '' O)
  rw [← Set.image_image]
  exact h

private theorem metric_slot_is_unit {P : Type*} [TopologicalSpace P]
    [ChartedSpace (Model 4) P] [IsManifold (𝓡 4) ∞ P]
    (g : SmoothMetric (n := 4) P) (p : P) (i : Fin 4) :
    g.tensor p (CovariantSobolev.metricFrame g p i) (CovariantSobolev.metricFrame g p i) = 1 := by
  have h : inner ℝ (CFCMetricReadout.originalMetricONB g p i)
      (CFCMetricReadout.originalMetricONB g p i) = 1 := by
    simp
  rw [← (PhysicalTangent.toNative g p).apply_symm_apply (CovariantSobolev.metricFrame g p i),
    ← PhysicalTangent.inner_eq_g, ← congrFun (CFCMetricReadout.originalMetricONB_full_value g p) i]
  exact h

private theorem compact_scalar_jets_in_actual_unit_slots :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    let M := Completion.Ambient disk
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    S.GeometryConditions → 0 < ν →
    ∀ χ : M → ℝ, Continuous χ → HasCompactSupport χ →
    ∀ (hSmooth : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun p : P => χ p.val)),
    (∀ s : Completion.Surface disk, ContDiffOn ℝ ∞
      (χ ∘ ASDGeometry.uniformizingMap G ν (S.atlas.charts s).chart)
      (ASDGeometry.uniformizingSource G ν (S.atlas.charts s).chart)) →
    let g := S.metricData.metric
    let φ := fun p : P => χ p.val
    let d := fun p i => mvfderiv (𝓡 4) φ p (CovariantSobolev.metricFrame g p i)
    let H := fun p i j => originalRealScalarJet g φ hSmooth 2 p
      ![CovariantSobolev.metricFrame g p i,CovariantSobolev.metricFrame g p j]
    (∃ B > (0 : ℝ), ∀ p, ‖φ p‖ ≤ B ∧ (∀ i, ‖d p i‖ ≤ B) ∧
      ∀ i j, ‖H p i j‖ ≤ B) ∧
    ∀ p, p.val ∉ tsupport χ → φ p = 0 ∧ (∀ i, d p i = 0) ∧ ∀ i j, H p i j = 0 := by
  intro K disk ν omega S G P M
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro hGeom hν χ hχ hSupport hSmooth hLift g φ d H
  let Q : Set M := tsupport χ
  change IsCompact Q at hSupport
  have hZero (p : P) (hp : p.val ∉ Q) : φ p = 0 ∧ (∀ i, d p i = 0) ∧ ∀ i j, H p i j = 0 := by
    let U := (Subtype.val : P → M) ⁻¹' Qᶜ
    have hU : IsOpen U := isClosed_closure.isOpen_compl.preimage continuous_subtype_val
    have he : EqOn φ (fun _ : P => (0 : ℝ)) U := by
      intro q hq
      exact notMem_support.mp (fun hc => hq (subset_closure hc))
    have hd : mvfderiv (𝓡 4) φ p = 0 := by
      have hh : φ =ᶠ[𝓝 p] (fun _ => (0 : ℝ)) := (hU.eventually_mem hp).mono fun q hq => he hq
      rw [original_mvfderiv_eq_of_scalar_germ hh,mvfderiv_const]
    refine ⟨he hp, fun i => by simp [d,hd],?_⟩
    intro i j
    obtain ⟨X,hX,hXi⟩ := original_global_smooth_vector_field_with_value p (CovariantSobolev.metricFrame g p i)
    obtain ⟨Y,hY,hYj⟩ := original_global_smooth_vector_field_with_value p (CovariantSobolev.metricFrame g p j)
    change originalRealScalarJet g φ hSmooth 2 p
      ![CovariantSobolev.metricFrame g p i,CovariantSobolev.metricFrame g p j] = 0
    rw [← hXi,← hYj,original_real_second_scalar_jet_eq_native_hessian g φ hSmooth X Y hX hY]
    unfold originalNativeScalarHessian
    rw [original_native_scalar_hessian_eq_of_local_values g φ (fun _ => 0) U hU he p hp X Y]
    simp only [mvfderiv_const,zero_apply,sub_self]
  refine ⟨?_,hZero⟩
  let Fnorm (p : P) (_ : Unit) : ℝ :=
    (∑ i : Fin 4, ‖d p i‖) + ∑ i : Fin 4, ∑ j : Fin 4, ‖H p i j‖
  have sumBound (p : P) (D A : ℝ) (hd : ∀ i, ‖d p i‖ ≤ D)
      (hH : ∀ i j, ‖H p i j‖ ≤ A) : Fnorm p () ≤ 4*D + 16*A := by
    change (∑ i : Fin 4, ‖d p i‖) + (∑ i : Fin 4, ∑ j : Fin 4, ‖H p i j‖) ≤ _
    calc
      _ ≤ (∑ _ : Fin 4, D) + (∑ _ : Fin 4, ∑ _ : Fin 4, A) :=
        add_le_add (Finset.sum_le_sum fun i _ => hd i)
          (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hH i j)
      _ = _ := by simp; ring
  have hAxis (s : Completion.Surface disk) :
      ∃ O : Set M, IsOpen O ∧ Completion.surfaceMap disk s ∈ O ∧
        ∃ B > (0 : ℝ), ∀ p : P, p.val ∈ O → ∀ j : Unit, Fnorm p j ≤ B := by
    let C := S.atlas.charts s
    let U := ASDGeometry.uniformizingSource G ν C.chart
    let coverMap := ASDGeometry.uniformizingMap G ν C.chart
    let θ := χ ∘ coverMap
    let x₀ := C.chart.chart.symm (Completion.surfaceMap disk s)
    have hAxisData :=
      @OriginalASDAtlasChartHasItsActualFiniteDeckAndAxisCenter.same_original_axis_chart_has_its_actual_finite_free_punctured_deck.{u}
        K disk ν omega S s
    have hx₀ : x₀ ∈ U := hAxisData.1
    have hcenter : coverMap x₀ = Completion.surfaceMap disk s := hAxisData.2.2.1
    have hU : IsOpen U := C.uniformizing_open
    obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx₀)
    let B := Metric.ball x₀ (r/2)
    let Bc := Metric.closedBall x₀ (r/2)
    have hBc : IsCompact Bc := isCompact_closedBall _ _
    have hBcU : Bc ⊆ U := (Metric.closedBall_subset_ball (half_lt_self hr)).trans hBall
    have hBBc : B ⊆ Bc := Metric.ball_subset_closedBall
    have hθ : ContDiffOn ℝ ∞ θ U := hLift s
    have hRead (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart) :
        θ z.val = φ (ASDAdjoint.coverPoint ν C.chart z) := rfl
    obtain ⟨gc,hmetric,hAxisH⟩ := same_original_raw_scalar_hessian_full_axis_data S hGeom
      φ hSmooth s θ hθ hRead
    obtain ⟨A,hA,hCoord⟩ := original_full_axis_metric_unit_coordinates_bounded_on_compact gc Bc hBc
    have hdCont : ContinuousOn (fderiv ℝ θ) U :=
      (hθ.fderiv_of_isOpen (m := ∞) hU (by simp)).continuousOn
    letI : NormedAddCommGroup (Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ) := inferInstance
    letI : NormedSpace ℝ (Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ) := inferInstance
    have hHCont : ContinuousOn (originalRealCoverScalarHessian gc θ) U :=
      (original_full_axis_real_scalar_hessian_smooth gc U hU θ hθ).continuousOn
    obtain ⟨cd,hcd⟩ := hBc.bddAbove_image (hdCont.norm.mono hBcU)
    obtain ⟨ch,hch⟩ := hBc.bddAbove_image (hHCont.norm.mono hBcU)
    let D := (1+max cd 0)*A
    let A₂ := (1+max ch 0)*A*A
    have hD : 0 < D := mul_pos (by positivity) hA
    have hA₂ : 0 < A₂ := mul_pos (mul_pos (by positivity) hA) hA
    refine ⟨coverMap '' B,actual_uniformizing_open_image G ν hν C.chart B Metric.isOpen_ball
        (hBBc.trans hBcU),⟨x₀,Metric.mem_ball_self (half_pos hr),hcenter⟩,
      4*D+16*A₂,by positivity,?_⟩
    intro p hp j
    obtain ⟨z,hz,hzp⟩ := hp
    have hzC := hBBc hz
    have hzOff : z ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart := by
      refine ⟨hBcU hzC,?_⟩
      change coverMap z ∉ Set.range (Completion.surfaceMap disk)
      rw [hzp]
      exact p.property
    let w : ASDAdjoint.OffAxisSource (G := G) ν C.chart := ⟨z,hzOff⟩
    have hpw : ASDAdjoint.coverPoint ν C.chart w = p := Subtype.ext hzp
    rw [← hpw]
    let q := ASDAdjoint.coverPoint ν C.chart w
    obtain ⟨e,he,hs,hi,hslot,hhess⟩ := hAxisH w
    let Bp (i : Fin 4) := CovariantSobolev.metricFrame g q i
    have hfield (i : Fin 4) := original_global_smooth_vector_field_with_value q (Bp i)
    choose X hX hValue using hfield
    let u (i : Fin 4) := NormedSpace.fromTangentSpace (𝕜 := ℝ) w.val
      (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) e (X i) w.val)
    have hSlots (i : Fin 4) : ASDAdjoint.coverTangent ν C.chart w (u i) = Bp i :=
      (hslot (X i)).trans (hValue i)
    have hu (i : Fin 4) : ‖u i‖ ≤ A := by
      apply hCoord z hzC
      have hm := hmetric w (u i) (u i)
      rw [hSlots i,metric_slot_is_unit] at hm
      exact hm.symm.le
    have hDiff (i : Fin 4) : ‖d q i‖ ≤ D := by
      have h := original_native_scalar_differential_reads_same_full_axis_lift G
        (Nat.ne_of_gt hGeom.metric.1) C.chart φ hSmooth θ hRead w (u i)
      rw [hSlots i] at h
      change mvfderiv (𝓡 4) φ q (Bp i) = fderiv ℝ θ z (u i) at h
      change ‖mvfderiv (𝓡 4) φ q (Bp i)‖ ≤ D
      rw [h]
      calc
        _ ≤ ‖fderiv ℝ θ z‖ * ‖u i‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ D := mul_le_mul
          ((hcd ⟨z,hzC,rfl⟩).trans (by linarith [le_max_left cd 0]))
          (hu i) (norm_nonneg _) (by positivity)
    have hHess (i j : Fin 4) : ‖H q i j‖ ≤ A₂ := by
      have h := hhess (X i) (X j) (hX i) (hX j)
      have heq := original_real_second_scalar_jet_eq_native_hessian g φ hSmooth
        (X i) (X j) (hX i) (hX j) q
      rw [hValue i,hValue j] at heq
      change H q i j = originalNativeScalarHessian g φ (X i) (X j) q at heq
      change originalNativeScalarHessian g φ (X i) (X j) q =
        originalRealCoverScalarHessian gc θ z (u i) (u j) at h
      rw [heq,h]
      calc
        _ ≤ ‖originalRealCoverScalarHessian gc θ z (u i)‖ * ‖u j‖ :=
          ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖originalRealCoverScalarHessian gc θ z‖ * ‖u i‖) * ‖u j‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ A₂ := by
          dsimp [A₂]
          have hb : ‖originalRealCoverScalarHessian gc θ z‖ ≤ 1+max ch 0 :=
            (hch ⟨z,hzC,rfl⟩).trans ((le_max_left ch 0).trans (by linarith))
          exact mul_le_mul
            (mul_le_mul hb (hu i) (norm_nonneg _) (by positivity))
            (hu j) (norm_nonneg _) (mul_nonneg (by positivity) hA.le)
    exact sumBound q D A₂ hDiff hHess
  run_tac liftM (recordBoundary "FULL_AXIS_SCALAR_DERIVATIVE_BOUNDS")
  letI : LocallyCompactSpace P := ChartedSpace.locallyCompactSpace (Model 4) P
  have hRegular (p₀ : P) :
      ∃ O : Set M, IsOpen O ∧ p₀.val ∈ O ∧
        ∃ B > (0 : ℝ), ∀ p : P, p.val ∈ O → ∀ j : Unit, Fnorm p j ≤ B := by
    obtain ⟨U,hU,hpU,_,hCU⟩ := exists_open_between_and_isCompact_closure
      (isCompact_singleton (x := p₀)) isOpen_univ (subset_univ _)
    obtain ⟨D,hD,hd⟩ := original_smooth_real_tensor_has_metric_unit_compact_bound g
      (originalRealScalarJet g φ hSmooth 1) (original_real_scalar_jet_smooth g φ hSmooth 1) (closure U) hCU
    obtain ⟨A,hA,hH⟩ := original_smooth_real_tensor_has_metric_unit_compact_bound g
      (originalRealScalarJet g φ hSmooth 2) (original_real_scalar_jet_smooth g φ hSmooth 2) (closure U) hCU
    refine ⟨Subtype.val '' U,G.complementOpen.isOpen.isOpenMap_subtype_val U hU,
      ⟨p₀,hpU (mem_singleton _),rfl⟩,4*D+16*A,by positivity,?_⟩
    intro p hp j
    obtain ⟨q,hq,hpq⟩ := hp
    have hpC : p ∈ closure U := subset_closure ((Subtype.ext hpq : q = p) ▸ hq)
    apply sumBound
    · intro i
      exact (congrArg norm (original_real_first_scalar_jet_eq_native_differential
        g φ hSmooth p (CovariantSobolev.metricFrame g p i))).symm.trans_le
        (hd p hpC ![CovariantSobolev.metricFrame g p i] (fun j => by fin_cases j; exact (metric_slot_is_unit g p i).le))
    · intro i j
      exact hH p hpC ![CovariantSobolev.metricFrame g p i,CovariantSobolev.metricFrame g p j]
        (fun k => by fin_cases k <;> exact (metric_slot_is_unit g p _).le)
  have hLocal (x : M) : ∃ O : Set M, IsOpen O ∧ x ∈ O ∧
      ∃ B > (0 : ℝ), ∀ p : P, p.val ∈ O → ∀ j : Unit, Fnorm p j ≤ B := by
    by_cases hx : x ∈ Set.range (Completion.surfaceMap disk)
    · obtain ⟨s,rfl⟩ := hx
      exact hAxis s
    · exact hRegular ⟨x,hx⟩
  obtain ⟨A,hA,hbound⟩ := bound_from_open_neighborhoods (Subtype.val : P → M) Fnorm Q hSupport hLocal
  obtain ⟨C,hC⟩ := hSupport.bddAbove_image hχ.norm.continuousOn
  refine ⟨1+max C 0+A,by positivity,?_⟩
  intro p
  by_cases hp : p.val ∈ Q
  · have hQ := hbound p hp ()
    have hb (i : Fin 4) :
        ‖d p i‖ ≤ ∑ l : Fin 4, ‖d p l‖ :=
      Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    have hc (i j : Fin 4) :
        ‖H p i j‖ ≤ ∑ l : Fin 4, ∑ k : Fin 4, ‖H p l k‖ :=
      (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (Finset.mem_univ i))
    have h₁ : 0 ≤ ∑ i : Fin 4, ‖d p i‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    have h₂ : 0 ≤ ∑ i : Fin 4, ∑ j : Fin 4, ‖H p i j‖ :=
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))
    change (∑ i : Fin 4, ‖d p i‖) + (∑ i : Fin 4, ∑ j : Fin 4, ‖H p i j‖) ≤ A at hQ
    refine ⟨?_,fun i => ?_,fun i j => ?_⟩
    · have h := hC ⟨p.val,hp,rfl⟩
      change ‖φ p‖ ≤ C at h
      linarith [le_max_left C 0,le_max_right C 0]
    · linarith [hb i,le_max_right C 0]
    · linarith [hc i j,le_max_right C 0]
  · obtain ⟨h0,h1,h2⟩ := hZero p hp
    have hpos : 0 ≤ 1+max C 0+A := by positivity
    exact ⟨by simpa [h0] using hpos,fun i => by simpa [h1 i] using hpos,
      fun i j => by simpa [h2 i j] using hpos⟩

run_cmd recordBoundary "ACTUAL_SCALAR_JETS_BOUND_AND_SUPPORT"


private abbrev JetCoordinates (r : ℕ) (j : Fin 3) :=
  CovariantSobolev.JetValue (n := 4) (r := r) 0 j.val

private def combineThree {Z : Fin 3 → Type*} (a : Z 0) (b : Z 1) (c : Z 2) (j : Fin 3) : Z j :=
  Fin.cases a (Fin.cases b (Fin.cases c (fun i => Fin.elim0 i))) j


private def scalarJetFirst (r : ℕ) (χ : ℝ) (d : Fin 4 → ℝ)
    (z : ∀ j, JetCoordinates r j) : JetCoordinates r 1 :=
  WithLp.toLp 2 (fun a => χ * z 1 a + d (a.1 (0 : Fin 1)) * z 0 (Fin.elim0,a.2))

private def scalarJetSecond (r : ℕ) (χ : ℝ) (d : Fin 4 → ℝ) (H : Fin 4 → Fin 4 → ℝ)
    (z : ∀ j, JetCoordinates r j) : JetCoordinates r 2 :=
  WithLp.toLp 2 (fun a => χ * z 2 a +
    d (a.1 (0 : Fin 2)) * z 1 ((fun _ => a.1 (1 : Fin 2)),a.2) +
    d (a.1 (1 : Fin 2)) * z 1 ((fun _ => a.1 (0 : Fin 2)),a.2) +
    H (a.1 (0 : Fin 2)) (a.1 (1 : Fin 2)) * z 0 (Fin.elim0,a.2))

private def scalarJetProduct (r : ℕ) (χ : ℝ) (d : Fin 4 → ℝ) (H : Fin 4 → Fin 4 → ℝ)
    (z : ∀ j, JetCoordinates r j) : ∀ j, JetCoordinates r j :=
  combineThree (χ • z 0) (scalarJetFirst r χ d z) (scalarJetSecond r χ d H z)

private def scalarJetMatrix (r : ℕ) (χ : ℝ) (d : Fin 4 → ℝ) (H : Fin 4 → Fin 4 → ℝ) :
    ((j : Fin 3) → JetCoordinates r j) →ₗ[ℝ] ((j : Fin 3) → JetCoordinates r j) where
  toFun := scalarJetProduct r χ d H
  map_add' := by
    intro x y
    funext j
    fin_cases j
    · change χ • (x 0 + y 0) = χ • x 0 + χ • y 0
      exact smul_add χ (x 0) (y 0)
    · change scalarJetFirst r χ d (x+y) = scalarJetFirst r χ d x + scalarJetFirst r χ d y
      apply PiLp.ext
      intro a
      simp only [scalarJetFirst,WithLp.ofLp_toLp,Pi.add_apply,PiLp.add_apply]
      ring
    · change scalarJetSecond r χ d H (x+y) = scalarJetSecond r χ d H x + scalarJetSecond r χ d H y
      apply PiLp.ext
      intro a
      simp only [scalarJetSecond,WithLp.ofLp_toLp,Pi.add_apply,PiLp.add_apply]
      ring
  map_smul' := by
    intro c x
    funext j
    fin_cases j
    · change χ • (c • x 0) = c • (χ • x 0)
      exact smul_comm χ c (x 0)
    · change scalarJetFirst r χ d (c • x) = c • scalarJetFirst r χ d x
      apply PiLp.ext
      intro a
      simp only [scalarJetFirst,WithLp.ofLp_toLp,Pi.smul_apply,PiLp.smul_apply,smul_eq_mul]
      ring
    · change scalarJetSecond r χ d H (c • x) = c • scalarJetSecond r χ d H x
      apply PiLp.ext
      intro a
      simp only [scalarJetSecond,WithLp.ofLp_toLp,Pi.smul_apply,PiLp.smul_apply,smul_eq_mul]
      ring

private theorem piLp_norm_le_sum {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, NormedAddCommGroup (V i)] (x : PiLp 2 V) :
    ‖x‖ ≤ ∑ i, ‖x i‖ := by
  classical
  have h : (∑ i, PiLp.single 2 i (x i)) = x := by
    apply WithLp.ofLp_injective 2
    rw [WithLp.ofLp_sum]
    funext i
    simp only [PiLp.ofLp_single,Finset.sum_apply]
    rw [Finset.sum_eq_single i]
    · exact Pi.single_eq_same i _
    · intro j _ hj
      exact Pi.single_eq_of_ne hj.symm _
    · simp
  calc
    ‖x‖ = ‖∑ i, PiLp.single 2 i (x i)‖ := congrArg norm h.symm
    _ ≤ ∑ i, ‖x i‖ := by
      simpa only [PiLp.norm_single] using
        (norm_sum_le (s := Finset.univ) (fun i => PiLp.single 2 i (x i)))

private theorem scalarJetMatrix_bound {r : ℕ}
    (χ : ℝ) (d : Fin 4 → ℝ) (H : Fin 4 → Fin 4 → ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hχ : ‖χ‖ ≤ B) (hd : ∀ i, ‖d i‖ ≤ B)
    (hH : ∀ i j, ‖H i j‖ ≤ B)
    (z : ∀ j, JetCoordinates r j) (j : Fin 3) :
    ‖scalarJetMatrix r χ d H z j‖ ≤ (4 * (1+16*(r:ℝ)) * B) * ∑ i, ‖z i‖ := by
  let N := ∑ i : Fin 3, ‖z i‖
  have hN : 0 ≤ N := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hZ (k : Fin 3) : ‖z k‖ ≤ N :=
    Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ k)
  have hProd {c : ℝ} (hc : ‖c‖ ≤ B) (k : Fin 3)
      (a : CovariantSobolev.JetIndex (n := 4) (r := r) 0 k.val) :
      ‖c * z k a‖ ≤ B*N := by
    rw [norm_mul]
    exact mul_le_mul hc ((PiLp.norm_apply_le (p := 2) (z k) a).trans (hZ k))
      (norm_nonneg _) hB
  let idx := fun j : Fin 3 => CovariantSobolev.JetIndex (n := 4) (r := r) 0 j.val
  have hc (j : Fin 3) (a : idx j) : ‖scalarJetMatrix r χ d H z j a‖ ≤ 4*(B*N) := by
    fin_cases j
    · change ‖(χ • z 0) a‖ ≤ _
      rw [PiLp.smul_apply,smul_eq_mul]
      exact (hProd hχ 0 a).trans (by nlinarith [mul_nonneg hB hN])
    · change ‖χ*z 1 a + d (a.1 (0 : Fin 1))*z 0 (Fin.elim0,a.2)‖ ≤ _
      have h0 := hProd (hd (a.1 (0 : Fin 1))) 0 (Fin.elim0,a.2)
      exact (norm_add_le _ _).trans (by linarith [hProd hχ 1 a,h0,mul_nonneg hB hN])
    · change ‖χ*z 2 a + d (a.1 (0 : Fin 2))*z 1 ((fun _ => a.1 (1 : Fin 2)),a.2) +
          d (a.1 (1 : Fin 2))*z 1 ((fun _ => a.1 (0 : Fin 2)),a.2) + H (a.1 (0 : Fin 2)) (a.1 (1 : Fin 2))*z 0 (Fin.elim0,a.2)‖ ≤ _
      let x₀ : ℝ := χ*z 2 a
      let x₁ : ℝ := d (a.1 (0 : Fin 2))*z 1 ((fun _ => a.1 (1 : Fin 2)),a.2)
      let x₂ : ℝ := d (a.1 (1 : Fin 2))*z 1 ((fun _ => a.1 (0 : Fin 2)),a.2)
      let x₃ : ℝ := H (a.1 (0 : Fin 2)) (a.1 (1 : Fin 2))*z 0 (Fin.elim0,a.2)
      change ‖x₀+x₁+x₂+x₃‖ ≤ _
      have h₀ : ‖x₀‖ ≤ B*N := hProd hχ 2 a
      have h₁ : ‖x₁‖ ≤ B*N := hProd (hd (a.1 (0 : Fin 2))) 1 _
      have h₂ : ‖x₂‖ ≤ B*N := hProd (hd (a.1 (1 : Fin 2))) 1 _
      have h₃ : ‖x₃‖ ≤ B*N := hProd (hH (a.1 (0 : Fin 2)) (a.1 (1 : Fin 2))) 0 _
      linarith [norm_add_le x₀ x₁, norm_add_le (x₀+x₁) x₂, norm_add_le (x₀+x₁+x₂) x₃]
  have hCard (j : Fin 3) : ((Fintype.card (idx j) : ℕ) : ℝ) ≤ 1+16*(r:ℝ) := by
    fin_cases j <;> simp [idx,CovariantSobolev.tensorRank,Nat.cast_mul] <;> nlinarith [Nat.cast_nonneg (α := ℝ) r]
  calc
    _ ≤ ∑ a : idx j, ‖scalarJetMatrix r χ d H z j a‖ := piLp_norm_le_sum _
    _ ≤ ∑ _ : idx j, 4*(B*N) := Finset.sum_le_sum fun a _ => hc j a
    _ = (Fintype.card (idx j) : ℝ) * (4*(B*N)) := by simp [nsmul_eq_mul]
    _ ≤ (1+16*(r:ℝ)) * (4*(B*N)) :=
      mul_le_mul_of_nonneg_right (hCard j) (by positivity)
    _ = _ := by dsimp [N]; ring

private theorem scalarJetMatrix_zero_coefficients (r : ℕ)
    (z : ∀ j, JetCoordinates r j) : scalarJetMatrix r 0 0 0 z = 0 := by
  funext j
  fin_cases j
  · change (0 : ℝ) • z 0 = 0
    exact zero_smul ℝ _
  · change scalarJetFirst r 0 0 z = 0
    apply PiLp.ext
    intro a
    simp [scalarJetFirst]
  · change scalarJetSecond r 0 0 0 z = 0
    apply PiLp.ext
    intro a
    simp [scalarJetSecond]

private theorem equal_on_dense_core {A X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {i : A → X} (hi : DenseRange i) {f g : X → Y}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ a, f (i a) = g (i a)) (x : X) :
    f x = g x :=
  closure_minimal (by rintro _ ⟨a,rfl⟩; exact h a) (isClosed_eq hf hg) (hi x)

private theorem extend_core_jet_matrix
    {P A : Type*} [MeasurableSpace P] {Z : Fin 3 → Type*}
    [∀ j, NormedAddCommGroup (Z j)] [∀ j, NormedSpace ℝ (Z j)] [∀ j, CompleteSpace (Z j)]
    (μ : Measure P) (coreJet : A → PiLp 2 (fun j => Lp (Z j) 2 μ))
    (cut : A → A)
    (C₀ X : Submodule ℝ (PiLp 2 (fun j => Lp (Z j) 2 μ)))
    (hC₀ : (C₀ : Set _) = range coreJet)
    (hX : (X : Set _) = closure (range coreJet))
    (Pmat : P → ((j : Fin 3) → Z j) →ₗ[ℝ] ((j : Fin 3) → Z j))
    {B : ℝ} (hB : 0 ≤ B)
    (hBound : ∀ p z j, ‖Pmat p z j‖ ≤ B * ∑ i, ‖z i‖)
    (hFormula : ∀ a, ∀ᵐ p ∂μ, ∀ j, (coreJet (cut a)).ofLp j p =
      Pmat p (fun i => (coreJet a).ofLp i p) j) :
    ∃ L : X →L[ℝ] X, ∀ (a : A) (x : X), x.val = coreJet a → (L x).val = coreJet (cut a) := by
  let Jet := PiLp 2 (fun j => Lp (Z j) 2 μ)
  have hClosed : IsClosed (X : Set Jet) := hX.symm ▸ isClosed_closure
  letI : CompleteSpace X := hClosed.isComplete.completeSpace_coe
  have hInCore (a : A) : coreJet a ∈ C₀ := by change coreJet a ∈ (C₀ : Set Jet); rw [hC₀]; exact mem_range_self a
  have hInClosure (a : A) : coreJet a ∈ X := by
    change coreJet a ∈ (X : Set Jet)
    rw [hX]
    exact subset_closure (mem_range_self a)
  let addCore (a : A) : C₀ := ⟨coreJet a,hInCore a⟩
  let incl : C₀ →L[ℝ] X := C₀.subtypeL.codRestrict X (fun x => by
    have hx := x.property
    change x.val ∈ (C₀ : Set Jet) at hx
    rw [hC₀] at hx
    obtain ⟨a,ha⟩ := hx
    change x.val ∈ X
    rw [← ha]
    exact hInClosure a)
  have hDense : DenseRange incl := by
    intro x
    change x ∈ closure (range incl)
    rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image,mem_preimage,← range_comp]
    have he : range (Subtype.val ∘ incl) = range coreJet := by
      ext y
      constructor
      · rintro ⟨c,rfl⟩
        have hc : c.val ∈ (C₀ : Set Jet) := c.property
        rwa [hC₀] at hc
      · rintro ⟨a,rfl⟩
        exact ⟨addCore a,rfl⟩
    change x.val ∈ closure (range (Subtype.val ∘ incl))
    rw [he,← hX]
    exact x.property
  have hIso : Isometry incl := by
    intro a b
    rfl
  have hCoreChoose (c : C₀) : ∃ a, coreJet a = c.val := by
    have hx : c.val ∈ (C₀ : Set Jet) := c.property
    rwa [hC₀] at hx
  let repr (c : C₀) : A := (hCoreChoose c).choose
  have hRepr (c : C₀) : coreJet (repr c) = c.val := (hCoreChoose c).choose_spec
  let m (c : C₀) : X := ⟨coreJet (cut (repr c)),hInClosure _⟩
  have hM (c : C₀) : ∀ᵐ p ∂μ, ∀ j, (m c).val.ofLp j p =
      Pmat p (fun i => c.val.ofLp i p) j := by
    have h := hFormula (repr c)
    rw [hRepr c] at h
    exact h
  let f : C₀ →ₗ[ℝ] X := {
    toFun := m
    map_add' := by
      intro a b
      apply Subtype.ext
      apply PiLp.ext
      intro j
      apply Lp.ext
      have hin : ∀ᵐ p ∂μ, ∀ k, ((a+b : C₀).val.ofLp k) p =
          (a.val.ofLp k) p + (b.val.ofLp k) p :=
        ae_all_iff.mpr fun k => Lp.coeFn_add _ _
      filter_upwards [hM (a+b),hM a,hM b,hin,Lp.coeFn_add ((m a).val.ofLp j) ((m b).val.ofLp j)]
        with p hab ha hb hi hout
      change (m (a+b)).val.ofLp j p = ((m a).val.ofLp j + (m b).val.ofLp j) p
      rw [hab j]
      have hEq : (fun i => (a+b : C₀).val.ofLp i p) =
          (fun i => a.val.ofLp i p) + (fun i => b.val.ofLp i p) := funext hi
      rw [hEq,map_add,Pi.add_apply,hout,Pi.add_apply,ha j,hb j]
    map_smul' := by
      intro c a
      apply Subtype.ext
      apply PiLp.ext
      intro j
      apply Lp.ext
      have hin : ∀ᵐ p ∂μ, ∀ k, ((c • a : C₀).val.ofLp k) p = c • (a.val.ofLp k) p :=
        ae_all_iff.mpr fun k => Lp.coeFn_smul _ _
      filter_upwards [hM (c • a),hM a,hin,Lp.coeFn_smul c ((m a).val.ofLp j)]
        with p hca ha hi hout
      change (m (c • a)).val.ofLp j p = (c • (m a).val.ofLp j) p
      rw [hca j]
      have hEq : (fun i => (c • a : C₀).val.ofLp i p) = c • (fun i => a.val.ofLp i p) := funext hi
      rw [hEq,map_smul,Pi.smul_apply,hout,Pi.smul_apply,ha j] }
  have hNorm (a : C₀) : ‖f a‖ ≤ (9*B) * ‖a‖ := by
    let nn (i : Fin 3) : Lp ℝ 2 μ :=
      (Lp.memLp (a.val.ofLp i)).norm.toLp (fun p => ‖a.val.ofLp i p‖)
    let ρ : Lp ℝ 2 μ := ∑ i, nn i
    have hρAE : ∀ᵐ p ∂μ, ρ p = ∑ i, ‖a.val.ofLp i p‖ := by
      have hh : ∀ᵐ p ∂μ, ∀ i, nn i p = ‖a.val.ofLp i p‖ :=
        ae_all_iff.mpr fun i => (Lp.memLp (a.val.ofLp i)).norm.coeFn_toLp
      filter_upwards [Lp.coeFn_finsetSum Finset.univ nn,hh] with p hp hnn
      change ρ p = (∑ i, (nn i : P → ℝ)) p at hp
      rw [hp,Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ => hnn i
    have hρ : ‖ρ‖ ≤ 3*‖a‖ := by
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _ : Fin 3, ‖a‖ := Finset.sum_le_sum fun i _ => by
          have hnn : ‖nn i‖ = ‖a.val.ofLp i‖ := by
            rw [Lp.norm_toLp,Lp.norm_def (a.val.ofLp i),
              eLpNorm_norm _ (Lp.aestronglyMeasurable (a.val.ofLp i))]
          rw [hnn]
          exact PiLp.norm_apply_le (p := 2) a.val i
        _ = _ := by simp [nsmul_eq_mul]
    have hL (j : Fin 3) : ‖(m a).val.ofLp j‖ ≤ B * ‖ρ‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [hM a,hρAE] with p hm hp
      rw [hm j,hp,Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
      exact hBound p _ j
    change ‖(m a).val‖ ≤ _
    calc
      _ ≤ ∑ i, ‖(m a).val.ofLp i‖ := piLp_norm_le_sum _
      _ ≤ ∑ _ : Fin 3, B * ‖ρ‖ := Finset.sum_le_sum fun i _ => hL i
      _ = 3*(B*‖ρ‖) := by simp [nsmul_eq_mul]
      _ ≤ 3*(B*(3*‖a‖)) := by gcongr
      _ = _ := by ring
  let fB := f.mkContinuous (9*B) hNorm
  refine ⟨fB.extend incl,fun a x hx => ?_⟩
  have hx' : incl (addCore a) = x := Subtype.ext hx.symm
  rw [← hx',ContinuousLinearMap.extend_eq fB hDense hIso.isUniformInducing]
  change (m (addCore a)).val = coreJet (cut a)
  apply PiLp.ext
  intro j
  apply Lp.ext
  filter_upwards [hM (addCore a),hFormula a] with p hm ha
  exact (hm j).trans (ha j).symm

run_cmd recordBoundary "THREE_LP_SLOTS_AND_CLOSED_CORE_EXTENSION"


theorem the_actual_compact_orbifold_scalar_bump_multiplies_the_same_native_h2_completion :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  let V := Model 4;
  let M := Completion.Ambient disk;
  letI := G.ambientT2;
  letI := G.ambientSecondCountable;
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
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  let Adj := ASDAdjoint.Fiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := ad →L[ℝ] ad;
  let TanMap := V →L[ℝ] V;
  let adjPreferred := fun a q : P =>
    ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad Adj a).symmL ℝ q);
  let tanFixed := fun a q : P =>
    ((trivializationAt V Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt V Tan q).symmL ℝ q);
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap) (adjPreferred a)) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap) (tanFixed a)) →
  0 < ν →
  let μ := S.measure;
  let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2;
  let Native := ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 2;
  let Jet := ASDDomains.JetSpace μ 0 2;
  let coreJet := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2;
  ∀ (χ : M → ℝ), Continuous χ → HasCompactSupport χ →
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun p : P => χ p.val) →
    (∀ s : Completion.Surface disk,
      let C := S.atlas.charts s;
      let U := ASDGeometry.uniformizingSource G ν C.chart;
      let F := ASDGeometry.uniformizingMap G ν C.chart;
      ContDiffOn ℝ ∞ (χ ∘ F) U ∧
      ∀ j : ℤ, Set.EqOn ((χ ∘ F) ∘ ASDAdjoint.deckCoordinates ν j) (χ ∘ F) U) →
  ∀ (X : Submodule ℝ Jet), (X : Set Jet) = Native →
    ∃ Mul : X →L[ℝ] X,
      (∀ (a : Core) (x : X), x.val = coreJet a →
        ∃ b : Core, b.val.val = (fun p : P => χ p.val • a.val.val p) ∧
          (Mul x).val = coreJet b) ∧
      (∀ x : X, (fun p : P => (Mul x).val.ofLp 0 p) =ᵐ[μ]
        fun p => χ p.val • x.val.ofLp 0 p) ∧
      ∀ (x : X) (j : Fin 3),
        (fun p : P => (Mul x).val.ofLp j p) =ᵐ[μ.restrict {p : P | p.val ∉ tsupport χ}]
          fun _ => 0

:= by
  classical
  intro K disk ν omega S G P V M
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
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
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro E J g Aref Dref ad hGeom Adj Tan AdjMap TanMap adjPreferred tanFixed hPreferred hTan hν
    μ Core Native Jet coreJet χ hχ hSupport hSmooth hLift X hX
  let φ : P → ℝ := χ ∘ Subtype.val
  have hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ := hSmooth
  have hφMeas : Measurable φ := hφ.continuous.measurable
  let d := fun p i => mvfderiv (𝓡 4) φ p (CovariantSobolev.metricFrame g p i)
  let H := fun p i j => originalRealScalarJet g φ hφ 2 p
    ![CovariantSobolev.metricFrame g p i,CovariantSobolev.metricFrame g p j]
  obtain ⟨⟨A,hA,hBounds⟩,hSupportJets⟩ :=
    compact_scalar_jets_in_actual_unit_slots S hGeom hν χ hχ hSupport hSmooth (fun s => (hLift s).1)
  have hOrb : ASDDomains.OrbifoldScalar E S.atlas φ := by
    intro s
    let C := S.atlas.charts s
    let F := ASDGeometry.uniformizingMap G ν C.chart
    exact ⟨χ ∘ F,(hLift s).1,fun _ => rfl,(hLift s).2⟩
  let b := ASDDomains.coefficientBasis
  let r := ASDDomains.coefficientDimension
  let Tensor := ASDAdjoint.CovariantTensor E 0
  let slots (T : Tensor) (j : Fin 3) (p : P) : JetCoordinates r j :=
    CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) T j.val p
  let matrix (p : P) := scalarJetMatrix r (φ p) (d p) (H p)
  let crop (T : Tensor) : Tensor := fun p => φ p • T p
  have hSlot (T : Tensor) (hT : CovariantSobolev.SmoothTensor ad T) (p : P) (j : Fin 3) :
      slots (crop T) j p = matrix p (fun i => slots T i p) j := by
    fin_cases j
    · exact original_zero_jet_variable_scalar_mul E J g Aref Dref φ 0 T p
    · have h := actual_scalar_weight_first_jet_coefficient_identity E J g Aref Dref φ hφ T hT p
      apply PiLp.ext
      intro a
      have ha := congrArg (fun z : JetCoordinates r 1 => z a) h
      change slots (crop T) 1 p a = φ p * slots T 1 p a +
        d p (a.1 (0 : Fin 1)) * slots T 0 p (Fin.elim0,a.2)
      exact ha
    · apply PiLp.ext
      intro a
      let e := CovariantSobolev.metricFrame g p
      let x := e (a.1 (0 : Fin 2))
      let y := e (a.1 (1 : Fin 2))
      let coeff : Adj p →ₗ[ℝ] ℝ :=
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin r => ℝ) a.2).toLinearMap.comp
          (CFCMetricReadout.originalFiberIsometry (V := Adj) ad p b).toLinearMap
      let jet := CovariantSobolev.jetAt (V := Adj) (p := 0) ad g Dref.val
      have hTwo (W : Tensor) : slots W 2 p a = coeff (jet W 2 p ![x,y]) := by
        have heq : (fun j : Fin 2 => e (a.1 j)) = ![x,y] := by
          funext j
          fin_cases j <;> rfl
        change 1 * coeff (jet W 2 p (fun j => e (a.1 j))) = _
        exact (one_mul _).trans (congrArg (fun v : Fin 2 → Tan p => coeff (jet W 2 p v)) heq)
      have hOne (W : Tensor) (i : Fin 4) :
          slots W 1 p ((fun _ => i),a.2) = coeff (jet W 1 p ![e i]) := by
        have heq : (fun _ : Fin 1 => e i) = ![e i] := by
          funext j
          fin_cases j
          rfl
        change 1 * coeff (jet W 1 p (fun _ => e i)) = _
        exact (one_mul _).trans (congrArg (fun v : Fin 1 → Tan p => coeff (jet W 1 p v)) heq)
      have hZero : slots T 0 p (Fin.elim0,a.2) = coeff (T p 0) :=
        original_scalar_zero_jet_coefficient E J g Aref Dref T p (Fin.elim0,a.2)
      have h := original_scalar_weight_second_jet_pointwise_product E J g Aref Dref φ hφ T hT p x y
      have hc := congrArg (fun a => coeff a) h
      change slots (crop T) 2 p a = φ p * slots T 2 p a +
        d p (a.1 (0 : Fin 2)) * slots T 1 p ((fun _ => a.1 (1 : Fin 2)),a.2) +
        d p (a.1 (1 : Fin 2)) * slots T 1 p ((fun _ => a.1 (0 : Fin 2)),a.2) +
        H p (a.1 (0 : Fin 2)) (a.1 (1 : Fin 2)) * slots T 0 p (Fin.elim0,a.2)
      rw [hTwo,hTwo,hOne,hOne,hZero]
      simpa only [map_add,map_smul,smul_eq_mul] using hc
  let B := 4*(1+16*(r:ℝ))*A
  have hB : 0 ≤ B := by positivity
  have hMatrix (p : P) (z : ∀ j, JetCoordinates r j) (j : Fin 3) :
      ‖matrix p z j‖ ≤ B * ∑ i, ‖z i‖ :=
    scalarJetMatrix_bound _ _ _ hA.le (hBounds p).1 (hBounds p).2.1 (hBounds p).2.2 z j
  have hMatZero (p : P) (hp : p.val ∉ tsupport χ) (z : ∀ j, JetCoordinates r j) :
      matrix p z = 0 := by
    obtain ⟨hφ0,hd,hH⟩ := hSupportJets p hp
    have hd0 : d p = 0 := funext hd
    have hH0 : H p = 0 := funext fun i => funext (hH i)
    change scalarJetMatrix r (φ p) (d p) (H p) z = 0
    rw [show φ p = 0 from hφ0,hd0,hH0]
    exact scalarJetMatrix_zero_coefficients r z
  have hSmoothCrop (a : Core) : CovariantSobolev.SmoothTensor ad (crop a.val.val) :=
    original_smooth_scalar_mul_tensor E J φ hφ 0 a.val.val a.val.property.1
  have hLpCrop (a : Core) (j : Fin 3) : MemLp (slots (crop a.val.val) j) 2 μ := by
    have hMeas : Measurable (slots (crop a.val.val) j) := by
      change @Measurable P (JetCoordinates r j) (borel P) _ (slots (crop a.val.val) j)
      rw [BorelSpace.measurable_eq (α := JetCoordinates r j)]
      exact OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel.the_same_smooth_native_tensor_has_borel_original_weighted_CFC_jets
        S hPreferred hTan 0 (crop a.val.val) (hSmoothCrop a) (fun _ => 1) measurable_const j.val
    have hs (i : Fin 3) : MemLp (slots a.val.val i) 2 μ := a.val.property.2 i
    have hg : MemLp (fun p => ∑ i : Fin 3, ‖slots a.val.val i p‖) 2 μ := by
      have he : (fun p => ∑ i : Fin 3, ‖slots a.val.val i p‖) =
          (fun p => ‖slots a.val.val 0 p‖)+(fun p => ‖slots a.val.val 1 p‖)+
            (fun p => ‖slots a.val.val 2 p‖) := by
        funext p
        simp only [Fin.sum_univ_three,Pi.add_apply]
      rw [he]
      exact ((hs 0).norm.add (hs 1).norm).add (hs 2).norm
    refine (hg.const_smul B).of_le hMeas.aestronglyMeasurable ?_
    filter_upwards [] with p
    rw [hSlot a.val.val a.val.property.1 p j]
    change ‖matrix p (fun i => slots a.val.val i p) j‖ ≤ ‖B • (∑ i, ‖slots a.val.val i p‖)‖
    rw [norm_smul,Real.norm_of_nonneg hB,Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
    exact hMatrix p _ j
  let cut (a : Core) : Core :=
    ⟨⟨crop a.val.val,hSmoothCrop a,hLpCrop a⟩,
      original_orbifold_scalar_mul_tensor E S.atlas φ hOrb 0 a.val.val a.property⟩
  have read (a : Core) : ∀ᵐ p ∂μ, ∀ j, (coreJet a).ofLp j p = slots a.val.val j p :=
    ae_all_iff.mpr (fun j => (a.val.property.2 j).coeFn_toLp)
  have formula (a : Core) : ∀ᵐ p ∂μ, ∀ j,
      (coreJet (cut a)).ofLp j p = matrix p (fun i => (coreJet a).ofLp i p) j := by
    filter_upwards [read a,read (cut a)] with p ha hc j
    rw [hc j]
    change slots (crop a.val.val) j p = _
    rw [hSlot a.val.val a.val.property.1 p j]
    exact congrArg (fun z => matrix p z j) (funext ha).symm
  run_tac liftM (recordBoundary "LITERAL_LEIBNIZ_AND_CORE_MEMBERSHIP")
  let C₀ : Submodule ℝ Jet := AdjointCoreSubspace.coreJetSubmodule E J S.atlas g μ Aref Dref 0 2
  have hC₀ : (C₀ : Set Jet) = range coreJet :=
    AdjointCoreSubspace.coreJetSubmodule_carrier E J S.atlas g μ Aref Dref 0 2
  have hXclosure : (X : Set Jet) = closure (range coreJet) := hX
  obtain ⟨Mul,hCoreMul⟩ :=
    extend_core_jet_matrix μ coreJet cut C₀ X hC₀ hXclosure matrix hB hMatrix formula
  let iX (a : Core) : X := ⟨coreJet a,by
    change coreJet a ∈ (X : Set Jet)
    rw [hXclosure]
    exact subset_closure (mem_range_self a)⟩
  have dense : DenseRange iX := by
    intro x
    change x ∈ closure (range iX)
    rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image,mem_preimage,← range_comp]
    change x.val ∈ closure (range coreJet)
    rw [← hXclosure]
    exact x.property
  let proj (j : Fin 3) : X →L[ℝ] Lp (JetCoordinates r j) 2 μ :=
    (PiLp.proj (𝕜 := ℝ) 2 _ j).comp X.subtypeL
  have coreProof (a : Core) : ∀ᵐ p ∂μ, ∀ j,
      proj j (Mul (iX a)) p = matrix p (fun i => proj i (iX a) p) j := by
    change ∀ᵐ p ∂μ, ∀ j, (Mul (iX a)).val.ofLp j p =
      matrix p (fun i => (coreJet a).ofLp i p) j
    rw [hCoreMul a (iX a) rfl]
    exact formula a
  refine ⟨Mul,fun a x hx => ⟨cut a,rfl,hCoreMul a x hx⟩,?_,?_⟩
  · obtain ⟨Mult0,_,hMult0⟩ := bounded_real_scalar_L2_multiplier
      (μ := μ) (F := JetCoordinates r 0) φ hφMeas A hA.le (fun p => (hBounds p).1)
    have hm (x : X) : proj 0 (Mul x) = Mult0 (proj 0 x) := by
      apply equal_on_dense_core dense (proj 0 |>.continuous.comp Mul.continuous)
        (Mult0.continuous.comp (proj 0).continuous) _ x
      intro a
      apply Lp.ext
      filter_upwards [coreProof a,hMult0 (proj 0 (iX a))] with p hcore hmult
      exact (hcore 0).trans hmult.symm
    intro x
    change (fun p => proj 0 (Mul x) p) =ᵐ[μ] fun p => φ p • proj 0 x p
    rw [hm x]
    exact hMult0 (proj 0 x)
  · intro x j
    let U : Set P := {p : P | p.val ∉ tsupport χ}
    have hOpenU : IsOpen U := isClosed_closure.isOpen_compl.preimage
      (continuous_subtype_val : Continuous (Subtype.val : P → M))
    have hU : MeasurableSet U := hOpenU.measurableSet
    let m : P → ℝ := U.indicator (fun _ => 1)
    have hm : Measurable m := measurable_const.indicator hU
    have hmb (p : P) : ‖m p‖ ≤ 1 := by
      by_cases hp : p ∈ U <;> simp [m,hp]
    obtain ⟨Mask,_,hMask⟩ := bounded_real_scalar_L2_multiplier
      (μ := μ) (F := JetCoordinates r j) m hm 1 zero_le_one hmb
    have hMaskZero (x : X) : Mask (proj j (Mul x)) = 0 := by
      apply equal_on_dense_core dense
        (Mask.continuous.comp ((proj j).continuous.comp Mul.continuous)) continuous_const _ x
      intro a
      apply Lp.ext
      filter_upwards [hMask (proj j (Mul (iX a))),coreProof a,
        Lp.coeFn_zero (E := JetCoordinates r j) (p := 2) (μ := μ)] with p ha hc hz
      change Mask (proj j (Mul (iX a))) p = (0 : Lp (JetCoordinates r j) 2 μ) p
      change Mask (proj j (Mul (iX a))) p = m p • proj j (Mul (iX a)) p at ha
      change (0 : Lp (JetCoordinates r j) 2 μ) p = 0 at hz
      rw [ha,hz]
      by_cases hp : p ∈ U
      · rw [hc j,hMatZero p hp]
        exact smul_zero _
      · rw [show m p = 0 from indicator_of_notMem hp _]
        exact zero_smul ℝ _
    have hav := (hMask (proj j (Mul x))).mono (fun p hp => by
      change Mask (proj j (Mul x)) p = _ at hp
      rwa [hMaskZero x] at hp)
    change (fun p => proj j (Mul x) p) =ᵐ[μ.restrict U] fun _ => 0
    apply (ae_restrict_iff' hU).mpr
    filter_upwards [hav,Lp.coeFn_zero (E := JetCoordinates r j) (p := 2) (μ := μ)] with p hp hz hpu
    have hOne : m p = 1 := indicator_of_mem hpu _
    change (0 : Lp (JetCoordinates r j) 2 μ) p = m p • proj j (Mul x) p at hp
    rw [hOne,one_smul] at hp
    exact hp.symm.trans hz

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDCompactOrbifoldBumpActsOnTheSameNativeH2
