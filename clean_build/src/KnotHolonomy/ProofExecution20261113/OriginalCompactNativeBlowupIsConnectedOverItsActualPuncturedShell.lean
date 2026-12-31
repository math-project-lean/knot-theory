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

namespace KnotHolonomy.ProofExecution20261113.OriginalCompactNativeBlowupIsConnectedOverItsActualPuncturedShell

private def recordBoundary (name : String) : Lean.Elab.Command.CommandElabM Unit := do
  let out ← IO.getStdout
  out.putStrLn ("B1087_BOUNDARY " ++ name)
  out.flush

run_cmd recordBoundary "IMPORTS_READY"

private theorem euclidean_rank_gt_one (n : ℕ) (hn : 1 < n) :
    1 < Module.rank ℝ (EuclideanSpace ℝ (Fin n)) :=
  Module.one_lt_rank_of_one_lt_finrank (by simpa only [finrank_euclideanSpace_fin] using hn)

private theorem punctured_closed_unit_ball_connected
    (c : E4) (hc : c ∈ Metric.ball (0 : E4) 1) :
    IsConnected (Metric.closedBall (0 : E4) 1 \ {c}) := by
  let h : E4 ≃ₜ Metric.ball (0 : E4) 1 := Homeomorph.unitBall
  let c₀ : Metric.ball (0 : E4) 1 := ⟨c, hc⟩
  let H : E4 → E4 := fun z => (h z).val
  have hH : Continuous H := continuous_subtype_val.comp h.continuous
  have hImage :
      H '' {h.symm c₀}ᶜ = Metric.ball (0 : E4) 1 \ {c} := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨(h z).property, ?_⟩
      intro hzc
      apply hz
      exact mem_singleton_iff.mpr (h.injective <|
        (Subtype.ext (mem_singleton_iff.mp hzc)).trans (h.apply_symm_apply c₀).symm)
    · intro hx
      let w : Metric.ball (0 : E4) 1 := ⟨x, hx.1⟩
      refine ⟨h.symm w, ?_, congrArg Subtype.val (h.apply_symm_apply w)⟩
      intro hw
      apply hx.2
      exact mem_singleton_iff.mpr
        (congrArg Subtype.val (h.symm.injective (mem_singleton_iff.mp hw)))
  have hOpenPunctured : IsConnected (Metric.ball (0 : E4) 1 \ {c}) := by
    rw [← hImage]
    exact (isConnected_compl_singleton_of_one_lt_rank (euclidean_rank_gt_one 4 (by decide)) _).image H hH.continuousOn
  have hSub : Metric.ball (0 : E4) 1 \ {c} ⊆ Metric.closedBall (0 : E4) 1 \ {c} :=
    fun _ hx => ⟨Metric.ball_subset_closedBall hx.1, hx.2⟩
  have hClosure : Metric.closedBall (0 : E4) 1 \ {c} ⊆
      closure (Metric.ball (0 : E4) 1 \ {c}) := by
    intro x hx
    have hIn : x ∈ closure (Metric.ball (0 : E4) 1) := by
      rw [closure_ball (0 : E4) one_ne_zero]
      exact hx.1
    exact (isClosed_singleton : IsClosed ({c} : Set E4)).isOpen_compl.closure_inter ⟨hIn, hx.2⟩
  exact hOpenPunctured.subset_closure hSub hClosure

set_option linter.style.haveILetI false in
private theorem radial_retraction_on_actual_coordinate_ball
    (chart : OpenPartialHomeomorph E4 E4) (r : ℝ) (hr : 0 < r)
    (hChartBall : Metric.closedBall (0 : E4) r ⊆ chart.source)
    (hTarget : chart.target ⊆ Metric.ball (0 : E4) 1)
    (hChart : Continuous chart) :
    let c := chart (0 : E4)
    let A := ↥(Metric.closedBall (0 : E4) 1 \ {c})
    let Shell := ↥(ambientPuncturedBall chart r)
    (∃ R : A → Shell,
      Continuous R ∧ Function.Surjective R ∧
      (∀ x : A, x.val ∈ ambientPuncturedBall chart r → (R x).val = x.val) ∧
      (∀ x : A, x.val ∈ chart.target →
        (R x).val = chart (max 1 (r / ‖chart.symm x.val‖) • chart.symm x.val))) ∧
    IsConnected (Set.univ : Set Shell) := by
  intro c A Shell
  classical
  let radial : E4 → E4 := fun z => max 1 (r / ‖z‖) • z
  let formula : A → E4 := fun x => chart (radial (chart.symm x.val))
  let R₀ : A → E4 := fun x => if x.val ∈ chart.target then formula x else x.val
  have hZero : (0 : E4) ∈ chart.source := hChartBall (by
    simpa only [Metric.mem_closedBall, dist_self] using hr.le)
  have hCenterBall : c ∈ coordinateBall chart r :=
    ⟨0, by simpa only [Metric.mem_ball, dist_self] using hr, rfl⟩
  have hClosedImage : chart '' Metric.closedBall (0 : E4) r ⊆ chart.target := by
    rintro _ ⟨z, hz, rfl⟩
    exact chart.map_source (hChartBall hz)
  have hOpenImage : coordinateBall chart r ⊆ chart '' Metric.closedBall (0 : E4) r :=
    image_mono Metric.ball_subset_closedBall
  have hInverseNonzero (x : A) (hx : x.val ∈ chart.target) : chart.symm x.val ≠ 0 := by
    intro h
    have hxEq : x.val = c :=
      (chart.right_inv hx).symm.trans (congrArg chart h)
    exact x.property.2 (mem_singleton_iff.mpr hxEq)
  have hRadialFix (z : E4) (hz : z ≠ 0) (h : r ≤ ‖z‖) : radial z = z := by
    have hScale : r / ‖z‖ ≤ 1 := (div_le_iff₀ (norm_pos_iff.mpr hz)).2 (by simpa using h)
    exact by simp only [radial, max_eq_left hScale, one_smul]
  have hRadial (z : E4) (hz : z ≠ 0) (hs : z ∈ chart.source) :
      radial z ∈ chart.source ∧ r ≤ ‖radial z‖ := by
    by_cases h : r ≤ ‖z‖
    · rw [hRadialFix z hz h]
      exact ⟨hs, h⟩
    · have hScale : 1 ≤ r / ‖z‖ := (le_div_iff₀ (norm_pos_iff.mpr hz)).2
        (by simpa using (le_of_not_ge h))
      have hNorm : ‖radial z‖ = r := by
        change ‖max 1 (r / ‖z‖) • z‖ = r
        rw [max_eq_right hScale, norm_smul,
          Real.norm_of_nonneg (div_nonneg hr.le (norm_nonneg _)),
          div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hz)]
      exact ⟨hChartBall (by simp only [Metric.mem_closedBall, dist_zero_right, hNorm, le_refl]), hNorm.ge⟩
  have hFix (x : A) (hx : x.val ∉ coordinateBall chart r) : R₀ x = x.val := by
    by_cases ht : x.val ∈ chart.target
    · have hGe : r ≤ ‖chart.symm x.val‖ := by
        by_contra! h
        exact hx ⟨chart.symm x.val, by simpa only [Metric.mem_ball, dist_zero_right] using h,
          chart.right_inv ht⟩
      simp only [R₀, ite_eq_left ht, formula, hRadialFix _ (hInverseNonzero x ht) hGe,
        chart.right_inv ht]
    · simp only [R₀, ite_eq_right ht]
  have hRange (x : A) : R₀ x ∈ ambientPuncturedBall chart r := by
    by_cases hx : x.val ∈ chart.target
    · rw [show R₀ x = formula x by simp only [R₀, ite_eq_left hx]]
      let z := chart.symm x.val
      obtain ⟨hSource, hNorm⟩ := hRadial z (hInverseNonzero x hx) (chart.map_target hx)
      change chart (radial z) ∈ Metric.closedBall (0 : E4) 1 \ coordinateBall chart r
      refine ⟨Metric.ball_subset_closedBall (hTarget (chart.map_source hSource)), ?_⟩
      rintro ⟨w, hw, he⟩
      have hwSource := hChartBall (Metric.ball_subset_closedBall hw)
      have hwEq := chart.injOn hwSource hSource he
      have hwNorm : ‖w‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hw
      exact (not_lt_of_ge hNorm) (hwEq ▸ hwNorm)
    · have hxNot : x.val ∉ coordinateBall chart r :=
        fun h => hx (hClosedImage (hOpenImage h))
      rw [hFix x hxNot]
      exact ⟨x.property.1, hxNot⟩
  let V : Set A := Subtype.val ⁻¹' chart.target
  let W : Set A := Subtype.val ⁻¹' (chart '' Metric.closedBall (0 : E4) r)ᶜ
  have hV : IsOpen V := chart.open_target.preimage continuous_subtype_val
  have hW : IsOpen W :=
    (((isCompact_closedBall (0 : E4) r).image hChart).isClosed.isOpen_compl).preimage
      continuous_subtype_val
  have hCover : V ∪ W = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x.val ∈ chart.target
    · exact Or.inl hx
    · exact Or.inr (fun hm => hx (hClosedImage hm))
  have hInv : ContinuousOn (fun x : A => chart.symm x.val) V :=
    chart.symm.continuousOn.comp continuous_subtype_val.continuousOn (fun _ hx => hx)
  have hRadialCont : ContinuousOn (fun x : A => radial (chart.symm x.val)) V := by
    have hScale : ContinuousOn (fun x : A => max (1 : ℝ) (r / ‖chart.symm x.val‖)) V :=
      ContinuousOn.sup continuousOn_const (continuousOn_const.div hInv.norm
        (fun x hx => norm_ne_zero_iff.mpr (hInverseNonzero x hx)))
    exact hScale.smul hInv
  have hContV : ContinuousOn R₀ V :=
    (chart.continuousOn.comp hRadialCont
      (fun x hx => (hRadial _ (hInverseNonzero x hx) (chart.map_target hx)).1)).congr
        (fun x hx => by simp only [R₀, ite_eq_left (show x.val ∈ chart.target from hx), formula, Function.comp_apply])
  have hContW : ContinuousOn R₀ W :=
    continuous_subtype_val.continuousOn.congr (fun x hx =>
      hFix x (fun h => hx (hOpenImage h)))
  have hR₀ : Continuous R₀ := by
    rw [← continuousOn_univ, ← hCover]
    exact hContV.union_of_isOpen hContW hV hW
  let R : A → Shell := fun x => ⟨R₀ x, hRange x⟩
  have hR : Continuous R := hR₀.subtype_mk hRange
  have hSurj : Function.Surjective R := by
    intro y
    let x : A := ⟨y.val, y.property.1, fun hc => y.property.2 ((mem_singleton_iff.mp hc).symm ▸ hCenterBall)⟩
    exact ⟨x, Subtype.ext (hFix x y.property.2)⟩
  have hA : ConnectedSpace A :=
    isConnected_iff_connectedSpace.mp
      (punctured_closed_unit_ball_connected c (hTarget (chart.map_source hZero)))
  letI := hA
  refine ⟨⟨R, hR, hSurj, fun x hx => hFix x hx.2, ?_⟩, ?_⟩
  · intro x hx
    exact ite_eq_left hx
  · rw [← hSurj.range_eq]
    exact isConnected_range hR

run_cmd recordBoundary "ACTUAL_RADIAL_RETRACTION_AND_SHELL"

set_option linter.style.haveILetI false in
theorem same_actual_global_blowup_is_connected_over_the_same_shell :
∀ {K : Representative} (disk : ImmersedDisk K),
  let E := KnotHolonomy.Dots.SharedGeometry.E4;
  let chart := (punctureGeometry disk).chart;
  let r := (punctureGeometry disk).radius;
  let c := chart (0 : E);
  let A := ↥(Metric.closedBall (0 : E) 1 \ {c});
  let Shell := ↥(PuncturedSpace disk);
  (∃ R : A → Shell,
    Continuous R ∧ Function.Surjective R ∧
    (∀ x : A, x.val ∈ PuncturedSpace disk → (R x).val = x.val) ∧
    (∀ x : A, x.val ∈ chart.target →
      (R x).val = chart (max 1 (r / ‖chart.symm x.val‖) • chart.symm x.val))) ∧
  IsConnected (Set.univ : Set Shell) ∧
  (∀ y : Shell, IsConnected ((globalBlowdownToShell disk) ⁻¹' {y})) ∧
  IsConnected (Set.univ : Set (GlobalBlowup disk)) ∧
  PreconnectedSpace (GlobalBlowup disk)
:= by
  intro K disk E chart r c A Shell
  have hRank : 1 < Module.rank ℝ BlowupE3 := by
    change 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3))
    exact euclidean_rank_gt_one 3 (by decide)
  have hSphere : IsConnected BlowupSphere :=
    isConnected_sphere hRank (0 : BlowupE3) zero_le_one
  obtain ⟨hR, hShell⟩ := radial_retraction_on_actual_coordinate_ball chart r
    (punctureGeometry disk).radius_pos (punctureGeometry disk).chart_ball
    (punctureGeometry disk).target (punctureGeometry disk).smooth.continuous
  have hFibers (y : Shell) : IsConnected ((globalBlowdownToShell disk) ⁻¹' {y}) := by
    have hFiberEq : (globalBlowdownToShell disk) ⁻¹' {y} =
        {x : GlobalBlowup disk | globalBlowdown disk x = y.val} := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq]
      exact Subtype.ext_iff
    rw [hFiberEq]
    by_cases hy : y.val ∈ doubleImages disk.map
    · let z : ActualDoublePoint disk := ⟨y.val, hy⟩
      have hz : {x : GlobalBlowup disk | globalBlowdown disk x = y.val} =
          Set.range (globalExceptionalMap disk z) := globalBlowdown_center_fiber disk z
      rw [hz]
      letI : ConnectedSpace ↥BlowupSphere := isConnected_iff_connectedSpace.mp hSphere
      exact isConnected_range (globalExceptionalMap_continuous disk z)
    · obtain ⟨x₀, hx₀⟩ := globalBlowdownToShell_surjective disk y
      have hx : globalBlowdown disk x₀ = y.val := congrArg Subtype.val hx₀
      have hSingleton : {x : GlobalBlowup disk | globalBlowdown disk x = y.val} = {x₀} := by
        ext x
        simp only [mem_ofPred_eq, mem_singleton_iff]
        constructor
        · intro he
          exact globalBlowdown_injective_off_double disk x x₀ (he.trans hx.symm)
            (by rwa [he])
        · rintro rfl
          exact hx
      rw [hSingleton]
      exact isConnected_singleton
  have hQuotient : Topology.IsQuotientMap (globalBlowdownToShell disk) :=
    (globalBlowdownToShell_isProperMap disk).isClosedMap.isQuotientMap
      (globalBlowdownToShell_continuous disk) (globalBlowdownToShell_surjective disk)
  have hGlobal : IsConnected (Set.univ : Set (GlobalBlowup disk)) := by
    simpa only [preimage_univ] using
      Topology.IsCoinducing.isConnected_preimage_of_isClosed hFibers
        hQuotient.isCoinducing isClosed_univ hShell
  exact ⟨hR, hShell, hFibers, hGlobal, ⟨hGlobal.2⟩⟩

run_cmd recordBoundary "ACTUAL_FIBERS_AND_TOTAL_SPACE_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalCompactNativeBlowupIsConnectedOverItsActualPuncturedShell
