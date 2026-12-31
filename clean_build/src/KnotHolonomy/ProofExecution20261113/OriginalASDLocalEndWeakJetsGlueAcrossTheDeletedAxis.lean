import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredWeakFirstJetsExtendAcrossTheActualDeletedAxis
import KnotHolonomy.ProofExecution20261113.OriginalASDEndChartTransitionPreservesAllFourWeakFirstJets

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDLocalEndWeakJetsGlueAcrossTheDeletedAxis

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1297:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_207232094536_B1297_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private abbrev V4 := Model 4

private theorem pairing_on_subdomain {F : Type u}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {W U : Set V4} (hWU : W ⊆ U) (q : V4 → F) {v : V4 → F} (hv : tsupport v ⊆ W) :
    (∫ y : V4, inner ℝ (q y) (v y) ∂(volume : Measure V4).restrict W) =
      ∫ y : V4, inner ℝ (q y) (v y) ∂(volume : Measure V4).restrict U := by
  have hZero (y : V4) (hy : y ∉ W) : inner ℝ (q y) (v y) = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hv h)), inner_zero_right]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero hZero).trans
    (setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun y hy => hZero y (fun h => hy (hWU h)))).symm

private theorem pairing_integrable {F : Type u}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {μ : Measure V4} {q v : V4 → F} (hq : MemLp q 2 μ) (hv : MemLp v 2 μ) :
    Integrable (fun y => inner ℝ (q y) (v y)) μ := by
  refine (L2.integrable_inner (𝕜 := ℝ) (hq.toLp q) (hv.toLp v)).congr ?_
  filter_upwards [hq.coeFn_toLp,hv.coeFn_toLp] with y hyq hyv
  rw [hyq,hyv]

private theorem pairing_sum {F : Type u}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {J : Type} [Fintype J] (μ : Measure V4) (q : V4 → F)
    (p : J → V4 → F) (v : V4 → F)
    (hI : ∀ j, Integrable (fun y => inner ℝ (q y) (p j y)) μ)
    (hSum : ∀ y, (∑ j, p j y) = v y) :
    (∫ y, inner ℝ (q y) (v y) ∂μ) = ∑ j, ∫ y, inner ℝ (q y) (p j y) ∂μ := by
  rw [← integral_finsetSum Finset.univ (fun j _ => hI j)]
  apply integral_congr_ae
  exact Eventually.of_forall (fun y => by
    change inner ℝ (q y) (v y) = ∑ j, inner ℝ (q y) (p j y)
    rw [← inner_sum, hSum])

run_cmd recordBoundary "SUPPORTED_INNER_PAIRINGS_AND_FINITE_SUM"

private theorem patch_test_identity {F : Type u}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (U S : Set V4) (hSU : S ⊆ U) (q dq v : V4 → F) (d : V4)
    (hq : MemLp q 2 ((volume : Measure V4).restrict U))
    (hdq : MemLp dq 2 ((volume : Measure V4).restrict U))
    (hv : ContDiff ℝ ∞ v) (hvK : HasCompactSupport v) (hvS : tsupport v ⊆ S)
    (hLoc : ∀ x ∈ S, ∃ W : Set V4, IsOpen W ∧ x ∈ W ∧ W ⊆ S ∧
      ∀ w : V4 → F, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ tsupport w ⊆ W →
        (∫ y : V4, inner ℝ (dq y) (w y) ∂(volume : Measure V4).restrict W) =
          -(∫ y : V4, inner ℝ (q y) (fderiv ℝ w y d) ∂(volume : Measure V4).restrict W)) :
    (∫ y : V4, inner ℝ (dq y) (v y) ∂(volume : Measure V4).restrict U) =
      -(∫ y : V4, inner ℝ (q y) (fderiv ℝ v y d) ∂(volume : Measure V4).restrict U) := by
  classical
  let μ := (volume : Measure V4).restrict U
  choose W hOpen hAt hWS hTest using
    (fun x : tsupport v => hLoc x (hvS x.property))
  have hCover : tsupport v ⊆ ⋃ x, W x := by
    intro y hy
    exact mem_iUnion.mpr ⟨⟨y,hy⟩,hAt ⟨y,hy⟩⟩
  obtain ⟨cover,hCoverFin⟩ := hvK.elim_finite_subcover W hOpen hCover
  let P (j : ↥cover) := W j.val
  have hP : tsupport v ⊆ ⋃ j, P j := by
    intro y hy
    obtain ⟨j,hj,hyW⟩ := mem_iUnion₂.mp (hCoverFin hy)
    exact mem_iUnion.mpr ⟨⟨j,hj⟩,hyW⟩
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (I := 𝓘(ℝ,V4)) (isClosed_tsupport v) P (fun j => hOpen j.val) hP
  let p (j : ↥cover) (y : V4) := ρ j y • v y
  let pD (j : ↥cover) (y : V4) := fderiv ℝ (p j) y d
  have hp (j : ↥cover) : ContDiff ℝ ∞ (p j) :=
    (contMDiff_iff_contDiff.mp (ρ j).contMDiff).smul hv
  have hpK (j : ↥cover) : HasCompactSupport (p j) :=
    hvK.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_right (ρ j) v)
  have hpS (j : ↥cover) : tsupport (p j) ⊆ P j :=
    (tsupport_smul_subset_left (ρ j) v).trans (hρ j)
  have hpDS (j : ↥cover) : tsupport (pD j) ⊆ P j :=
    (tsupport_fderiv_apply_subset ℝ d).trans (hpS j)
  have hpSum (y : V4) : (∑ j, p j y) = v y := by
    change (∑ j, ρ j y • v y) = v y
    rw [← Finset.sum_smul]
    by_cases hy : y ∈ tsupport v
    · rw [← finsum_eq_sum_of_fintype, ρ.sum_eq_one hy, one_smul]
    · rw [image_eq_zero_of_notMem_tsupport hy, smul_zero]
  have hpDSum (y : V4) : (∑ j, pD j y) = fderiv ℝ v y d := by
    have hEq : (fun x => ∑ j, p j x) = v := funext hpSum
    have hDeriv : fderiv ℝ v y = ∑ j, fderiv ℝ (p j) y := by
      calc
        _ = fderiv ℝ (fun x => ∑ j, p j x) y :=
          congrArg (fun f : V4 → F => fderiv ℝ f y) hEq.symm
        _ = _ := (HasFDerivAt.fun_sum (fun j (_ : j ∈ Finset.univ) =>
          ((hp j).differentiable (by simp) y).hasFDerivAt)).fderiv
    change (∑ j, fderiv ℝ (p j) y d) = fderiv ℝ v y d
    rw [hDeriv, sum_apply]
  have hPair (j : ↥cover) :
      (∫ y, inner ℝ (dq y) (p j y) ∂μ) = -(∫ y, inner ℝ (q y) (pD j y) ∂μ) := by
    have hjU : P j ⊆ U := (hWS j.val).trans hSU
    rw [← pairing_on_subdomain hjU dq (hpS j), ← pairing_on_subdomain hjU q (hpDS j)]
    exact hTest j.val (p j) ⟨hp j,hpK j,hpS j⟩
  have hI (j : ↥cover) : Integrable (fun y => inner ℝ (dq y) (p j y)) μ :=
    pairing_integrable hdq ((hp j).continuous.memLp_of_hasCompactSupport (hpK j))
  have hID (j : ↥cover) : Integrable (fun y => inner ℝ (q y) (pD j y)) μ := by
    have hContinuous : Continuous (pD j) :=
      ((hp j).continuous_fderiv (by simp)).clm_apply continuous_const
    exact pairing_integrable hq (hContinuous.memLp_of_hasCompactSupport
      ((hpK j).fderiv_apply ℝ d))
  calc
    _ = ∑ j, ∫ y, inner ℝ (dq y) (p j y) ∂μ := pairing_sum μ dq p v hI hpSum
    _ = ∑ j, -(∫ y, inner ℝ (q y) (pD j y) ∂μ) := Finset.sum_congr rfl fun j _ => hPair j
    _ = _ := by
      rw [Finset.sum_neg_distrib, pairing_sum μ q pD (fun y => fderiv ℝ v y d) hID hpDSum]

run_cmd recordBoundary "ACTUAL_FINITE_SMOOTH_PARTITION_OFF_AXIS"

theorem the_same_locally_read_end_weak_jets_glue_to_all_full_axis_tests :
let V := Model 4;
let AX : Set V := {x | ASDGeometry.normalProjection x = 0};
let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
∀ (F : Type u) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  (U : Set V), IsOpen U →
    let Test := fun (W : Set V) (f : V → F) =>
      ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ W;
    let μ := (volume : Measure V).restrict U;
    ∀ (q : V → F) (dq : Fin 4 → V → F),
      MemLp q 2 μ → (∀ i, MemLp (dq i) 2 μ) →
      (∀ x ∈ U \ AX, ∃ W : Set V, IsOpen W ∧ x ∈ W ∧ W ⊆ U \ AX ∧
        ∀ (i : Fin 4) (v : V → F), Test W v →
          (∫ y : V, inner ℝ (dq i y) (v y) ∂(volume : Measure V).restrict W) =
            -(∫ y : V, inner ℝ (q y) (fderiv ℝ v y (d i)) ∂(volume : Measure V).restrict W)) →
      ∀ (i : Fin 4) (v : V → F), Test U v →
        Integrable (fun y : V => inner ℝ (dq i y) (v y)) μ ∧
        Integrable (fun y : V => inner ℝ (q y) (fderiv ℝ v y (d i))) μ ∧
        (∫ y : V, inner ℝ (dq i y) (v y) ∂μ) =
          -(∫ y : V, inner ℝ (q y) (fderiv ℝ v y (d i)) ∂μ) := by
  intro V AX d F _ _ _ U hU Test μ q dq hq hdq hLocal
  obtain ⟨_, hAxis⟩ :=
    OriginalASDMeasuredWeakFirstJetsExtendAcrossTheActualDeletedAxis.the_actual_deleted_axis_does_not_change_the_measured_weak_first_chart_jets.{u}
  obtain ⟨_, hExtend⟩ := hAxis F U hU
  apply hExtend q dq hq hdq
  intro i v hv
  refine patch_test_identity U (U \ AX) sdiff_subset q (dq i) v (d i)
    hq (hdq i) hv.1 hv.2.1 hv.2.2 ?_
  intro x hx
  obtain ⟨W, hW, hxW, hWsub, hWeak⟩ := hLocal x hx
  exact ⟨W,hW,hxW,hWsub,hWeak i⟩

run_cmd recordBoundary "SAME_FOUR_FULL_AXIS_WEAK_JETS"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDLocalEndWeakJetsGlueAcrossTheDeletedAxis
