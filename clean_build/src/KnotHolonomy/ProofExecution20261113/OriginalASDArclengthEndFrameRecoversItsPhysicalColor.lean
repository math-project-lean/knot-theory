import KnotHolonomy.ProofExecution20261113.OriginalASDCutEndProfilesHaveTheirActualFourDimensionalWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalASDEndColorsReadTheSameWeightedFullCoverFibers

noncomputable section
open KnotHolonomy.ProofExecution20261021 KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open Set Function Filter Topology Manifold MeasureTheory Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone KnotHolonomy.Unknotting.DiagramEquivalence
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise BigOperators Topology ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

open KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.EuclideanDirac KnotHolonomy.Dots.Development.SingularAnalysis.SpatialHessian KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneForm
open scoped SchwartzMap LineDeriv

namespace KnotHolonomy.ProofExecution20261113.OriginalASDArclengthEndFrameRecoversItsPhysicalColor

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1291:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_b9336d426845_B1291_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
set_option synthInstance.maxHeartbeats 350000 in
set_option backward.isDefEq.respectTransparency false in
set_option linter.unusedTactic false in
theorem the_actual_arclength_cover_frame_has_a_smooth_contracting_physical_color_recovery :
∀ (K : Representative) (n : ℕ), n ≠ 0 →
  ∀ (ell : ℕ) (z₀ : Circle) (c : Circle) (R : ℝ), R ≤ innerRadius K →
    let Ω := tubeArclengthSpatialRegion K c R ∩
      {y : Spatial | (arclengthSpatialCoordinates.symm y).2 ≠ 0};
    let arc := tubeArclengthSpatialChart K c;
    let Color := SU2HilbertTrace.HilbertSU2;
    let F := SU2OneForm.ComplexForm;
    IsOpen Ω ∧ (∀ y ∈ Ω, arc.symm y ∈ nativeTubeSourceOpen K) ∧
    ∃ Rec : Spatial → F →L[ℝ] Color,
      ContDiffOn ℝ ∞ Rec Ω ∧ (∀ y ∈ Ω, ‖Rec y‖ ≤ 1) ∧
      (∀ y ∈ Ω, ∀ hy : arc.symm y ∈ nativeTubeSourceOpen K,
        Rec y = FixedCone.zeroFormInclusion.adjoint.comp
          ((regularCoverFiberInverse K n ell z₀ ⟨arc.symm y,hy⟩).comp
            SU2OneForm.realRecovery)) ∧
      ∀ y ∈ Ω, ∀ (hy : arc.symm y ∈ nativeTubeSourceOpen K) (r : ℝ) (v : Color),
        Rec y ((r : ℂ) • SU2OneForm.realEmbedding
          (regularCoverFiberMap K n ell z₀ ⟨arc.symm y,hy⟩
            (FixedCone.zeroFormInclusion v))) = r • v := by
  classical
  intro K n hn ell z₀ c R hR Ω arc Color F
  have hΩ : IsOpen Ω :=
    (tubeArclengthSpatialRegion_isOpen K c R).inter
      (isOpen_ne_fun arclengthSpatialCoordinates.symm.continuous.snd continuous_const)
  have hNormal (y : Spatial) : (arc.symm y).2 = (arclengthSpatialCoordinates.symm y).2 := by
    change ((tubeArclengthSpatialChart K c).symm y).2 = _
    rw [tubeArclengthSpatialChart_symm_apply, arclengthSpatialCoordinates_symm_apply]
  have hRadius (y : Spatial) (hy : y ∈ Ω) : ‖(arc.symm y).2‖ < innerRadius K := by
    have hyBall : (arclengthSpatialCoordinates.symm y).2 ∈ Metric.ball 0 R := hy.1.2
    have hyNorm : ‖(arclengthSpatialCoordinates.symm y).2‖ < R := by
      simpa only [Metric.mem_ball, dist_zero_right] using hyBall
    rw [hNormal]
    exact hyNorm.trans_le hR
  have hDomain (y : Spatial) (hy : y ∈ Ω) : arc.symm y ∈ nativeTubeSourceOpen K := by
    change ‖(arc.symm y).2‖ < tubeRadius K ∧ (arc.symm y).2 ≠ 0
    exact ⟨(hRadius y hy).trans ((innerRadius_lt_outerRadius K).trans
      (outerRadius_lt_tubeRadius K)), (hNormal y).symm ▸ hy.2⟩
  run_tac liftM (recordBoundary "ORIGINAL_OPEN_PUNCTURED_CHART_AND_INNER_RADIUS")
  let Q : RealForm →L[ℝ] Color := FixedCone.zeroFormInclusion.adjoint
  let onTube (x : nativeTubeSourceOpen K) : F →L[ℝ] Color :=
    Q.comp ((regularCoverFiberInverse K n ell z₀ x).comp SU2OneForm.realRecovery)
  let Rec (y : Spatial) : F →L[ℝ] Color :=
    if hy : arc.symm y ∈ nativeTubeSourceOpen K then onTube ⟨arc.symm y,hy⟩ else 0
  have hExact (y : Spatial) (hy : arc.symm y ∈ nativeTubeSourceOpen K) :
      Rec y = onTube ⟨arc.symm y,hy⟩ := dite_eq_left hy
  refine ⟨hΩ,hDomain,Rec,?_,?_,fun y _ hy => hExact y hy,?_⟩
  · intro x hx
    let liftArc (y : Spatial) : nativeTubeSourceOpen K :=
      if hy : arc.symm y ∈ nativeTubeSourceOpen K then ⟨arc.symm y,hy⟩
      else ⟨arc.symm x,hDomain x hx⟩
    have hN := hΩ.mem_nhds hx
    have hVal : (Subtype.val ∘ liftArc) =ᶠ[𝓝 x] (fun y : Spatial => arc.symm y) := by
      filter_upwards [hN] with y hy
      simp only [Function.comp_apply, liftArc, dite_eq_left (hDomain y hy)]
    have hLift :
        ContMDiffAt 𝓘(ℝ,Spatial) sourceModel ∞ liftArc x := by
      apply (ContMDiffAt.subtypeVal_comp_iff (nativeTubeSourceOpen K) liftArc x).mp
      exact ContMDiffAt.congr_of_eventuallyEq
        ((tubeArclengthSpatialChart_symm_contMDiff K c).contMDiffAt (x := x)) hVal
    have hMid : ContDiffAt ℝ ∞
        (fun y : Spatial => regularCoverFiberInverse K n ell z₀ (liftArc y)) x :=
      ((regularCoverFiberInverse_contMDiff K hn ell z₀).contMDiffAt.comp x hLift).contDiffAt
    have hLocal : ContDiffAt ℝ ∞ (fun y : Spatial => onTube (liftArc y)) x :=
      contDiffAt_const.clm_comp (hMid.clm_comp contDiffAt_const)
    have hGerm : Rec =ᶠ[𝓝 x] (fun y : Spatial => onTube (liftArc y)) := by
      filter_upwards [hN] with y hy
      simpa only [liftArc, dite_eq_left (hDomain y hy)] using hExact y (hDomain y hy)
    exact (hLocal.congr_of_eventuallyEq hGerm).contDiffWithinAt
  · intro y hy
    let x : nativeTubeSourceOpen K := ⟨arc.symm y,hDomain y hy⟩
    have hQ : ‖Q‖ ≤ 1 := by
      change ‖FixedCone.zeroFormInclusion.adjoint‖ ≤ 1
      rw [LinearIsometryEquiv.norm_map]
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro v
      rw [zeroFormInclusion_norm, one_mul]
    have hMid : ‖regularCoverFiberInverse K n ell z₀ x‖ ≤ 1 := by
      rw [regularCoverFiberInverse, LinearIsometryEquiv.norm_map]
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro v
      rw [regularCoverFiberMap_norm K hn ell z₀ x (hRadius y hy).le, one_mul]
    have hInner : ‖(regularCoverFiberInverse K n ell z₀ x).comp SU2OneForm.realRecovery‖ ≤ 1 := by
      apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
      simpa only [one_mul] using mul_le_mul hMid SU2OneForm.norm_realRecovery_le
        (norm_nonneg _) zero_le_one
    rw [hExact y (hDomain y hy)]
    change ‖Q.comp ((regularCoverFiberInverse K n ell z₀ x).comp SU2OneForm.realRecovery)‖ ≤ 1
    apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
    simpa only [one_mul] using mul_le_mul hQ hInner (norm_nonneg _) zero_le_one
  · intro y hyΩ hy r v
    let x : nativeTubeSourceOpen K := ⟨arc.symm y,hy⟩
    have hZero (w : Color) : Q (FixedCone.zeroFormInclusion w) = w := by
      apply ext_inner_left ℝ
      intro a
      change inner ℝ a (FixedCone.zeroFormInclusion.adjoint (FixedCone.zeroFormInclusion w)) =
        inner ℝ a w
      rw [ContinuousLinearMap.adjoint_inner_right, zeroFormInclusion_inner]
    rw [hExact y hy]
    change onTube x ((r : ℂ) • SU2OneForm.realEmbedding
      (regularCoverFiberMap K n ell z₀ x (FixedCone.zeroFormInclusion v))) = r • v
    have hScalar (w : SU2OneForm.ComplexForm) : (r : ℂ) • w = r • w := by
      apply PiLp.ext
      intro i
      apply PiLp.ext
      intro j
      change (r : ℂ) * (w.ofLp i).ofLp j = r • (w.ofLp i).ofLp j
      exact Complex.real_smul.symm
    rw [hScalar, map_smul]
    change r • Q (regularCoverFiberInverse K n ell z₀ x (SU2OneForm.realRecovery
      (SU2OneForm.realEmbedding (regularCoverFiberMap K n ell z₀ x
        (FixedCone.zeroFormInclusion v))))) = r • v
    rw [SU2OneForm.realRecovery_realEmbedding,
      regularCoverFiberInverse_left K hn ell z₀ x (hRadius y hyΩ).le, hZero]

run_cmd recordBoundary "EXACT_SMOOTH_CONTRACTION_AND_REAL_SCALAR_RECOVERY"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDArclengthEndFrameRecoversItsPhysicalColor
