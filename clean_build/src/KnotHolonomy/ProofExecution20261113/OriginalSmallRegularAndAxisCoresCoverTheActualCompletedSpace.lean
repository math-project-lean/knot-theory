import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import KnotHolonomy.ProofExecution20261113.OriginalAxisCenteredWindowsKeepTheirActualPhysicalCoverMeasure

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalAxisCenteredWindowsKeepTheirActualPhysicalCoverMeasure
open KnotHolonomy.Dots.Development.SingularAnalysis
set_option maxRecDepth 13000
set_option synthInstance.maxHeartbeats 700000
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalSmallRegularAndAxisCoresCoverTheActualCompletedSpace

universe u

open private tangential_apply normalInclusion_apply normalProjection_apply from
  KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions

/-- A coordinate ball may have several representatives over the same point.
Only the distance to its center needs to be constant on each valid fiber. -/
private theorem close_window_inside_ball
    {X : Type} [TopologicalSpace X] [T2Space X]
    (valid : Set (Model 4)) (proj : Model 4 → X)
    (c : Model 4) (r : ℝ) (O : Set X)
    (hvalid : Metric.closedBall c r ⊆ valid)
    (hproj : ContinuousOn proj valid)
    (hO : O ⊆ proj '' Metric.closedBall c r)
    (hfiber : ∀ z ∈ valid, ∀ w ∈ valid, proj z = proj w → dist z c = dist w c) :
    IsCompact (closure O) ∧
    closure O ⊆ proj '' Metric.closedBall c r ∧
    ∀ z ∈ valid, proj z ∈ closure O → z ∈ Metric.closedBall c r := by
  have hball : IsCompact (Metric.closedBall c r) := isCompact_closedBall c r
  have hcompact : IsCompact (proj '' Metric.closedBall c r) :=
    hball.image_of_continuousOn (hproj.mono hvalid)
  have hclosure : closure O ⊆ proj '' Metric.closedBall c r :=
    closure_minimal hO hcompact.isClosed
  refine ⟨hcompact.of_isClosed_subset isClosed_closure hclosure, hclosure, ?_⟩
  intro z hz hzO
  obtain ⟨w, hw, heq⟩ := hclosure hzO
  have hradius := hfiber z hz w (hvalid hw) heq.symm
  exact Metric.mem_closedBall.mpr (hradius.le.trans (Metric.mem_closedBall.mp hw))

/-- Lift the two normal components, retaining both tangential components. -/
private theorem lift_normal_coordinates (ν : ℕ) (hν : 0 < ν) (y : Model 4) :
    ∃ z, ASDGeometry.normalUniformizingCoordinates ν z = y := by
  obtain ⟨v, hv⟩ :=
    NormalCone.coverMap_surjective (Nat.ne_of_gt hν) (ASDGeometry.normalProjection y)
  let z := ASDGeometry.tangentialProjection y + ASDGeometry.normalInclusion v
  have hz0 : z 0 = y 0 := by
    simp only [z, PiLp.add_apply, (tangential_apply y).1,
      (normalInclusion_apply v).1, add_zero]
  have hz1 : z 1 = y 1 := by
    simp only [z, PiLp.add_apply, (tangential_apply y).2.1,
      (normalInclusion_apply v).2.1, add_zero]
  have hzv : ASDGeometry.normalProjection z = v := by
    apply WithLp.ofLp_injective 2
    funext i
    fin_cases i
    · change ASDGeometry.normalProjection z 0 = v 0
      rw [(normalProjection_apply z).1]
      simp only [z, PiLp.add_apply, (tangential_apply y).2.2.1,
        (normalInclusion_apply v).2.2.1, zero_add]
    · change ASDGeometry.normalProjection z 1 = v 1
      rw [(normalProjection_apply z).2]
      simp only [z, PiLp.add_apply, (tangential_apply y).2.2.2,
        (normalInclusion_apply v).2.2.2, zero_add]
  refine ⟨z, ?_⟩
  unfold ASDGeometry.normalUniformizingCoordinates
  rw [hzv, hv]
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i
  · change (ASDGeometry.tangentialProjection z +
      ASDGeometry.normalInclusion (ASDGeometry.normalProjection y)) 0 = y 0
    simp only [PiLp.add_apply, (tangential_apply z).1,
      (normalInclusion_apply (ASDGeometry.normalProjection y)).1, add_zero, hz0]
  · change (ASDGeometry.tangentialProjection z +
      ASDGeometry.normalInclusion (ASDGeometry.normalProjection y)) 1 = y 1
    simp only [PiLp.add_apply, (tangential_apply z).2.1,
      (normalInclusion_apply (ASDGeometry.normalProjection y)).2.1, add_zero, hz1]
  · change (ASDGeometry.tangentialProjection z +
      ASDGeometry.normalInclusion (ASDGeometry.normalProjection y)) 2 = y 2
    simp only [PiLp.add_apply, (tangential_apply z).2.2.1,
      (normalInclusion_apply (ASDGeometry.normalProjection y)).2.2.1, zero_add, (normalProjection_apply y).1]
  · change (ASDGeometry.tangentialProjection z +
      ASDGeometry.normalInclusion (ASDGeometry.normalProjection y)) 3 = y 3
    simp only [PiLp.add_apply, (tangential_apply z).2.2.2,
      (normalInclusion_apply (ASDGeometry.normalProjection y)).2.2.2, zero_add, (normalProjection_apply y).2]

private theorem ordinary_window
    {Knot : Representative} {disk : ImmersedDisk Knot}
    (G : Completion.Geometry disk) (a : ASDGeometry.Complement G) (r : ℝ)
    (hr : 0 < r) :
    let e := extChartAt (𝓡 4) a
    let proj := fun z => (e.symm z).val
    Metric.closedBall (e a) r ⊆ e.target →
    ∃ O : Set (Completion.Ambient disk),
      IsOpen O ∧ a.val ∈ O ∧ IsCompact (closure O) ∧
      closure O ⊆ proj '' Metric.closedBall (e a) r ∧
      ∀ z ∈ e.target, proj z ∈ closure O → z ∈ Metric.closedBall (e a) r := by
  let _ := G.ambientT2
  intro e proj hvalid
  let P := ASDGeometry.Complement G
  let V : Set P := e.source ∩ e ⁻¹' Metric.ball (e a) r
  have hV : IsOpen V :=
    isOpen_extChartAt_preimage' (I := 𝓡 4) a Metric.isOpen_ball
  have ha : a ∈ V :=
    ⟨mem_extChartAt_source (I := 𝓡 4) a, Metric.mem_ball_self hr⟩
  let O := (Subtype.val : P → Completion.Ambient disk) '' V
  have hO : IsOpen O := G.complementOpen.isOpen.isOpenMap_subtype_val V hV
  have hproj : ContinuousOn proj e.target :=
    continuous_subtype_val.comp_continuousOn
      (continuousOn_extChartAt_symm (I := 𝓡 4) a)
  have hsub : O ⊆ proj '' Metric.closedBall (e a) r := by
    rintro _ ⟨b, hb, rfl⟩
    refine ⟨e b, Metric.ball_subset_closedBall hb.2, ?_⟩
    exact congrArg (Subtype.val : P → _) (e.left_inv hb.1)
  have hfiber : ∀ z ∈ e.target, ∀ w ∈ e.target, proj z = proj w →
      dist z (e a) = dist w (e a) := by
    intro z hz w hw heq
    have hinv : e.symm z = e.symm w := Subtype.ext heq
    have hzw : z = w :=
      (e.right_inv hz).symm.trans ((congrArg e hinv).trans (e.right_inv hw))
    exact congrArg (fun t => dist t (e a)) hzw
  exact ⟨O, hO, ⟨a, ha, rfl⟩,
    close_window_inside_ball e.target proj (e a) r O hvalid hproj hsub hfiber⟩

private theorem axis_window
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hG : S.GeometryConditions)
    (hν : 0 < ν) (s : Completion.Surface disk) (r : ℝ) (hr : 0 < r) :
    let G := S.completion
    let C := (S.atlas.charts s).chart
    let b := Completion.surfaceMap disk s
    let c := C.chart.symm b
    let U := ASDGeometry.uniformizingSource G ν C
    let proj := ASDGeometry.uniformizingMap G ν C
    ASDGeometry.normalProjection c = 0 →
    Metric.closedBall c r ⊆ U →
    ∃ O : Set (Completion.Ambient disk),
      IsOpen O ∧ b ∈ O ∧ IsCompact (closure O) ∧
      closure O ⊆ proj '' Metric.closedBall c r ∧
      ∀ z ∈ U, proj z ∈ closure O → z ∈ Metric.closedBall c r := by
  intro G C b c U proj hc hvalid
  let _ := G.ambientT2
  have hC : C = S.metricData.normalCharts s := hG.atlasReduction.1 s
  have hb : b ∈ C.chart.target := by
    rw [hC]
    exact hG.metric.2.1.1 s
  let F := ASDGeometry.normalUniformizingCoordinates ν
  have hradius : ∀ z, dist (F z) c = dist z c :=
    (the_original_axis_centered_windows_keep_their_actual_physical_cover_measure
      S hG s c hc).1
  let O := C.chart.target ∩ C.chart.symm ⁻¹' Metric.ball c r
  have hO : IsOpen O :=
    C.chart.isOpen_inter_preimage_symm Metric.isOpen_ball
  have hbO : b ∈ O := ⟨hb, Metric.mem_ball_self hr⟩
  have hF : Continuous F :=
    ASDGeometry.normalUniformizingCoordinates_continuous ν
  have hmaps : MapsTo F U C.chart.source := fun _ hz => hz
  have hproj : ContinuousOn proj U :=
    C.chart.continuousOn.comp hF.continuousOn hmaps
  -- The ordinary chart inverse need not itself be a uniformizing lift.
  have hsub : O ⊆ proj '' Metric.closedBall c r := by
    intro x hx
    obtain ⟨z, hz⟩ := lift_normal_coordinates ν hν (C.chart.symm x)
    have hzF : F z = C.chart.symm x := hz
    have hxball : dist (C.chart.symm x) c < r := Metric.mem_ball.mp hx.2
    have hzball : dist z c < r := by
      rw [← hradius z, hzF]
      exact hxball
    have hzx : proj z = x :=
      (congrArg C.chart hzF).trans (C.chart.right_inv hx.1)
    exact ⟨z, Metric.mem_closedBall.mpr hzball.le, hzx⟩
  -- Injectivity is needed only after applying the angular covering map.
  have hfiber : ∀ z ∈ U, ∀ w ∈ U, proj z = proj w → dist z c = dist w c := by
    intro z hz w hw heq
    have himage : C.chart (F z) = C.chart (F w) := heq
    have hzw : F z = F w :=
      C.chart.injOn (hmaps hz) (hmaps hw) himage
    calc
      dist z c = dist (F z) c := (hradius z).symm
      _ = dist (F w) c := congrArg (fun t => dist t c) hzw
      _ = dist w c := hradius w
  exact ⟨O, hO, hbO, close_window_inside_ball U proj c r O hvalid hproj hsub hfiber⟩

/-- Keep the same family when restricting the countable cover to a compact set. -/
private theorem select_windows
    {X I : Type} [TopologicalSpace X] [SecondCountableTopology X]
    (O : I → Set X) (hopen : ∀ i, IsOpen (O i))
    (hcover : ∀ x, ∃ i, x ∈ O i) :
    ∃ D : Set I, D.Countable ∧ (∀ x, ∃ i ∈ D, x ∈ O i) ∧
      ∀ K : Set X, IsCompact K →
        ∃ J : Finset I, (↑J : Set I) ⊆ D ∧ ∀ x ∈ K, ∃ i ∈ J, x ∈ O i := by
  classical
  have hall : (univ : Set X) ⊆ ⋃ i, O i := by
    intro x _
    exact mem_iUnion.mpr (hcover x)
  obtain ⟨D, hD, hsub⟩ :=
    isLindelof_univ.elim_countable_subcover O hopen hall
  refine ⟨D, hD, ?_, ?_⟩
  · intro x
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hsub (mem_univ x))
    exact ⟨i, hi, hxi⟩
  · intro K hK
    have hKD : K ⊆ ⋃ i ∈ D, O i :=
      (subset_univ K).trans hsub
    obtain ⟨B, hBD, hB, hKB⟩ :=
      hK.elim_finite_subcover_image (fun i _ => hopen i) hKD
    refine ⟨hB.toFinset, ?_, ?_⟩
    · intro i hi
      exact hBD (hB.mem_toFinset.mp hi)
    · intro x hx
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hKB hx)
      exact ⟨i, hB.mem_toFinset.mpr hi, hxi⟩

theorem the_prescribed_ordinary_and_axis_cores_cover_the_completion_with_compact_closures_and_all_local_lifts :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    let I := P ⊕ Completion.Surface disk
    let C := fun s => (S.atlas.charts s).chart
    let base := fun i : I => Sum.elim (fun a : P => a.val) (Completion.surfaceMap disk) i
    let ctr := fun i : I => Sum.elim (fun a : P => extChartAt (𝓡 4) a a)
      (fun s => (C s).chart.symm (Completion.surfaceMap disk s)) i
    let valid := fun i : I => Sum.elim (fun a : P => (extChartAt (𝓡 4) a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s)) i
    let proj := fun i : I => Sum.elim (fun (a : P) (z : Model 4) => ((extChartAt (𝓡 4) a).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s)) i
    ∀ (_ : S.GeometryConditions) (_ : 0 < ν),
    ∀ (α : I → Model 4 ≃ₜ Model 4) (ρ : I → ℝ),
      (∀ s, ASDGeometry.normalProjection (ctr (.inr s)) = 0) →
      (∀ i, 0 < ρ i ∧ Metric.closedBall (ctr i) (ρ i) ⊆
        α i '' Metric.ball 0 (1 / 8 : ℝ) ∧ α i '' Metric.ball 0 (1 / 8 : ℝ) ⊆ valid i) →
      ∃ (O : I → Set (Completion.Ambient disk)) (D : Set I),
        (∀ i, IsOpen (O i) ∧ base i ∈ O i ∧ IsCompact (closure (O i)) ∧
          closure (O i) ⊆ proj i '' Metric.closedBall (ctr i) (ρ i) ∧
          ∀ z ∈ valid i, proj i z ∈ closure (O i) → z ∈ Metric.closedBall (ctr i) (ρ i)) ∧
        D.Countable ∧ (∀ x, ∃ i ∈ D, x ∈ O i) ∧
        ∀ K : Set (Completion.Ambient disk), IsCompact K →
          ∃ J : Finset I, (↑J : Set I) ⊆ D ∧ ∀ x ∈ K, ∃ i ∈ J, x ∈ O i := by
  classical
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientSecondCountable
  intro P I C base ctr valid proj hG hν α ρ haxis hcore
  have hvalid (i : I) : Metric.closedBall (ctr i) (ρ i) ⊆ valid i :=
    (hcore i).2.1.trans (hcore i).2.2
  have windows (i : I) :
      ∃ O : Set (Completion.Ambient disk),
        IsOpen O ∧ base i ∈ O ∧ IsCompact (closure O) ∧
        closure O ⊆ proj i '' Metric.closedBall (ctr i) (ρ i) ∧
        ∀ z ∈ valid i, proj i z ∈ closure O → z ∈ Metric.closedBall (ctr i) (ρ i) := by
    cases i with
    | inl a =>
      exact ordinary_window G a (ρ (.inl a)) (hcore (.inl a)).1 (hvalid (.inl a))
    | inr s =>
      exact axis_window S hG hν s (ρ (.inr s)) (hcore (.inr s)).1
        (haxis s) (hvalid (.inr s))
  choose O hO using windows
  have hcover (x : Completion.Ambient disk) : ∃ i, x ∈ O i := by
    by_cases hx : x ∈ range (Completion.surfaceMap disk)
    · obtain ⟨s, rfl⟩ := hx
      exact ⟨.inr s, (hO (.inr s)).2.1⟩
    · let a : P := ⟨x, hx⟩
      exact ⟨.inl a, (hO (.inl a)).2.1⟩
  obtain ⟨D, hD, hcount, hfinite⟩ :=
    select_windows O (fun i => (hO i).1) hcover
  exact ⟨O, D, hO, hD, hcount, hfinite⟩

end KnotHolonomy.ProofExecution20261113.OriginalSmallRegularAndAxisCoresCoverTheActualCompletedSpace
