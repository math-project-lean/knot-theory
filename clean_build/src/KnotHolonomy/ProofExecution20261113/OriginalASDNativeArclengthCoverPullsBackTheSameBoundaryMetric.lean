import KnotHolonomy.ProofExecution20261113.OriginalASDArclengthEndCoverHasItsActualLocalInverse
import KnotHolonomy.ProofExecution20261113.OriginalASDArclengthEndCutReadsTheActualPhysicalZeroForm
import KnotHolonomy.ProofExecution20261113.OriginalASDActualAngularGraphHasBoundedArclengthH1TimeProfiles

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

namespace KnotHolonomy.ProofExecution20261113.OriginalASDNativeArclengthCoverPullsBackTheSameBoundaryMetric

open _root_.Topology
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1295:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_94adbe699be2_B1295_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

set_option linter.unusedVariables false in
private def literalOriginalJudgment : Prop :=
∀ (K : Representative) (n : ℕ), n ≠ 0 →
  ∀ (b : Complement K) (c : Circle) (R : ℝ), R ≤ innerRadius K →
    let Ω := tubeArclengthSpatialRegion K c R ∩
      {y : Spatial | (arclengthSpatialCoordinates.symm y).2 ≠ 0};
    let arc := tubeArclengthSpatialChart K c;
    let p := fun y : Spatial => regularCoveredParam K n b (arc.symm y);
    IsOpen Ω ∧ ContMDiffOn 𝓘(ℝ,Spatial) (𝓡 3) ∞ p Ω ∧
      (∀ y ∈ Ω, ∀ u v : Spatial,
        let dp := fun v : Spatial => mfderiv 𝓘(ℝ,Spatial) (𝓡 3) p y
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm v);
        patchedConeInner K (n : ℝ) (p y) (dp u) (dp v) = inner ℝ u v)

run_cmd recordBoundary "LITERAL_PRODUCTION_TYPE_ELABORATED"


private abbrev spatialModel := 𝓘(ℝ, Spatial)

private abbrev puncturedArclength (K : Representative) (c : Circle) (R : ℝ) : Set Spatial :=
  tubeArclengthSpatialRegion K c R ∩ {y : Spatial | (arclengthSpatialCoordinates.symm y).2 ≠ 0}

private abbrev arclengthParam (K : Representative) (n : ℕ) (b : Complement K) (c : Circle)
    (y : Spatial) : Complement K :=
  regularCoveredParam K n b ((tubeArclengthSpatialChart K c).symm y)

private theorem punctured_arclength_open (K : Representative) (c : Circle) (R : ℝ) :
    IsOpen (puncturedArclength K c R) :=
  (tubeArclengthSpatialRegion_isOpen K c R).inter
    (isOpen_ne_fun (continuous_snd.comp arclengthSpatialCoordinates.symm.continuous) continuous_const)

private theorem arclength_normal (K : Representative) (c : Circle) (y : Spatial) :
    ((tubeArclengthSpatialChart K c).symm y).2 = (arclengthSpatialCoordinates.symm y).2 := by
  rw [tubeArclengthSpatialChart_symm_apply, arclengthSpatialCoordinates_symm_apply]

private theorem arclength_native_source (K : Representative) (c : Circle) {R : ℝ}
    (hR : R ≤ innerRadius K) {y : Spatial} (hy : y ∈ puncturedArclength K c R) :
    (tubeArclengthSpatialChart K c).symm y ∈ nativeTubeSourceOpen K ∧
      ‖((tubeArclengthSpatialChart K c).symm y).2‖ ≤ innerRadius K := by
  have hBall : (arclengthSpatialCoordinates.symm y).2 ∈ Metric.ball (0 : E2) R := hy.1.2
  have hNorm : ‖((tubeArclengthSpatialChart K c).symm y).2‖ < R := by
    rw [arclength_normal]
    simpa only [Metric.mem_ball, dist_zero_right] using hBall
  have hTube : R ≤ tubeRadius K :=
    hR.trans ((innerRadius_lt_outerRadius K).trans (outerRadius_lt_tubeRadius K)).le
  have hNe : ((tubeArclengthSpatialChart K c).symm y).2 ≠ 0 :=
    (arclength_normal K c y) ▸ hy.2
  exact ⟨⟨hNorm.trans_le hTube,hNe⟩,hNorm.le.trans hR⟩


private theorem arclength_inner_coordinates (u v : Spatial) :
    (arclengthSpatialCoordinates.symm u).1 * (arclengthSpatialCoordinates.symm v).1 +
      inner ℝ (arclengthSpatialCoordinates.symm u).2 (arclengthSpatialCoordinates.symm v).2 =
      inner ℝ u v := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, star_trivial,
    Fin.sum_univ_two, Fin.sum_univ_three]
  change u 0 * v 0 + (v 1 * u 1 + v 2 * u 2) = v 0 * u 0 + v 1 * u 1 + v 2 * u 2
  ring

private theorem arclength_source_metric (K : Representative) (c : Circle) (y : Spatial)
    (hNormal : ((tubeArclengthSpatialChart K c).symm y).2 ≠ 0) (u v : Spatial) :
    let q := (tubeArclengthSpatialChart K c).symm y
    let L := fun w : Spatial =>
      mfderiv spatialModel sourceModel (fun z : Spatial => (tubeArclengthSpatialChart K c).symm z) y
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm w)
    tubeProductConeTensor K 1 q (L u) (L v) = inner ℝ u v := by
  let p := arclengthSpatialCoordinates.symm y
  let q := (tubeArclengthSpatialChart K c).symm y
  let L := fun w : Spatial =>
    mfderiv spatialModel sourceModel (fun z : Spatial => (tubeArclengthSpatialChart K c).symm z) y
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm w)
  let speed := tubeLongitudinalSpeed K q.1
  have hCoord := (arclengthSpatialCoordinates.symm.differentiableAt (x := y)).mdifferentiableAt
  have hParam := (tubeArclengthSourceParam_contMDiff K c).mdifferentiable (by simp) p
  have hDeriv (w : Spatial) :
      L w = (((arclengthSpatialCoordinates.symm w).1 * speed⁻¹) •
        DiagramReparametrization.angularDirection q.1, (arclengthSpatialCoordinates.symm w).2) := by
    have h := mfderiv_comp_apply y hParam hCoord
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm w)
    rw [mfderiv_eq_fderiv, arclengthSpatialCoordinates.symm.fderiv] at h
    have h' : L w = mfderiv 𝓘(ℝ, ℝ × E2) sourceModel (tubeArclengthSourceParam K c) p
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm (arclengthSpatialCoordinates.symm w)) := h
    rw [h', tubeArclengthSourceParam_mfderiv, smul_smul]
    rfl
  have hSpeed : speed ≠ 0 := (tubeLongitudinalSpeed_pos K q.1).ne'
  change tubeProductConeTensor K 1 q (L u) (L v) = _
  rw [hDeriv u, hDeriv v]
  let a := arclengthSpatialCoordinates.symm u
  let b := arclengthSpatialCoordinates.symm v
  calc
    _ = speed ^ 2 * (a.1 * speed⁻¹) * (b.1 * speed⁻¹) + NormalCone.metric 1 q.2 a.2 b.2 :=
      tubeProductConeTensor_angular K 1 q (a.1 * speed⁻¹) (b.1 * speed⁻¹) a.2 b.2
    _ = a.1 * b.1 + inner ℝ a.2 b.2 := by
      rw [NormalCone.metric_one (show q.2 ≠ 0 from hNormal)]
      field_simp [hSpeed]
      all_goals ring
    _ = _ := arclength_inner_coordinates u v

run_cmd recordBoundary "ACTUAL_ARCLENGTH_SPEED_AND_NORMAL_METRIC"

private theorem arclength_covered_metric_at (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (b : Complement K) (c : Circle) {R : ℝ} (hR : R ≤ innerRadius K)
    {y : Spatial} (hy : y ∈ puncturedArclength K c R) :
    ContMDiffAt spatialModel (𝓡 3) ∞ (arclengthParam K n b c) y ∧
      ∀ u v : Spatial,
        let dp := fun w : Spatial => mfderiv spatialModel (𝓡 3) (arclengthParam K n b c) y
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm w)
        patchedConeInner K (n : ℝ) (arclengthParam K n b c y) (dp u) (dp v) = inner ℝ u v := by
  classical
  let e := tubeArclengthSpatialChart K c
  let U := puncturedArclength K c R
  let q : nativeTubeSourceOpen K := ⟨e.symm y, (arclength_native_source K c hR hy).1⟩
  let lift (z : Spatial) : nativeTubeSourceOpen K :=
    if hz : z ∈ U then ⟨e.symm z, (arclength_native_source K c hR hz).1⟩ else q
  let inc : nativeTubeSourceOpen K → Source := Subtype.val
  have hLift {z : Spatial} (hz : z ∈ U) : inc (lift z) = e.symm z := by
    simp [lift, hz, inc]
  have hOpen : IsOpen U := punctured_arclength_open K c R
  have hGerm : inc ∘ lift =ᶠ[𝓝 y] (fun z : Spatial => e.symm z) := by
    filter_upwards [hOpen.mem_nhds hy] with z hz
    exact hLift hz
  have hs : ContMDiffAt spatialModel sourceModel ∞ (inc ∘ lift) y :=
    (tubeArclengthSpatialChart_symm_contMDiff K c).contMDiffAt.congr_of_eventuallyEq hGerm
  have hLiftMD : ContMDiffAt spatialModel sourceModel ∞ lift y :=
    (ContMDiffAt.subtypeVal_comp_iff (nativeTubeSourceOpen K) lift y).mp hs
  have hIncMD : ContMDiff sourceModel sourceModel ∞ inc := contMDiff_subtype_val
  have hSource := hGerm.mfderiv_eq (I := spatialModel) (I' := sourceModel)
  rw [mfderiv_comp y (hIncMD.mdifferentiable (by simp) (lift y)) (hLiftMD.mdifferentiableAt (by simp))]
    at hSource
  have hRadius : ‖(lift y).1.2‖ ≤ innerRadius K := by
    change ‖(inc (lift y)).2‖ ≤ innerRadius K
    rw [hLift hy]
    exact (arclength_native_source K c hR hy).2
  have hNativeMD := nativeTubeCoveredParam_contMDiff K n
  have hNativeGerm : nativeTubeCoveredParam K n ∘ lift =ᶠ[𝓝 y] arclengthParam K n b c := by
    filter_upwards [hOpen.mem_nhds hy] with z hz
    change nativeTubeCoveredParam K n (lift z) = regularCoveredParam K n b (e.symm z)
    rw [← hLift hz]
    exact (regularCoveredParam_apply K n b (lift z)).symm
  have hMD : ContMDiffAt spatialModel (𝓡 3) ∞ (arclengthParam K n b c) y :=
    (hNativeMD.contMDiffAt.comp y hLiftMD).congr_of_eventuallyEq hNativeGerm.symm
  have hNative := hNativeGerm.mfderiv_eq (I := spatialModel) (I' := (𝓡 3))
  rw [mfderiv_comp y (hNativeMD.mdifferentiable (by simp) (lift y)) (hLiftMD.mdifferentiableAt (by simp))]
    at hNative
  let input (w : Spatial) := (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm w
  let A (w : Spatial) := mfderiv spatialModel sourceModel lift y (input w)
  let L (w : Spatial) := mfderiv spatialModel sourceModel (fun z : Spatial => e.symm z) y (input w)
  let D (w : Spatial) := mfderiv spatialModel (𝓡 3) (arclengthParam K n b c) y (input w)
  have hA (w : Spatial) :
      nativeTubeSourceDerivativeEquiv K (lift y) (A w) = L w :=
    congrArg (fun J => J (input w)) hSource
  have hD (w : Spatial) :
      mfderiv sourceModel (𝓡 3) (nativeTubeCoveredParam K n) (lift y) (A w) = D w :=
    congrArg (fun J => J (input w)) hNative
  have hPoint : nativeTubeCoveredParam K n (lift y) = arclengthParam K n b c y :=
    hNativeGerm.eq_of_nhds
  have hNormal : (e.symm y).2 ≠ 0 := (arclength_native_source K c hR hy).1.2
  refine ⟨hMD, ?_⟩
  intro u v
  have hMetric := patchedConeInner_coveredParam K hn (lift y) hRadius (A u) (A v)
  rw [hD u, hD v, hA u, hA v] at hMetric
  let nativePair (p : Complement K) : ℝ := patchedConeInner K (n : ℝ) p (D u) (D v)
  let sourcePair (p : Source) : ℝ := tubeProductConeTensor K 1 p (L u) (L v)
  calc
    _ = nativePair (nativeTubeCoveredParam K n (lift y)) := (congrArg nativePair hPoint).symm
    _ = sourcePair (inc (lift y)) := hMetric
    _ = sourcePair (e.symm y) := congrArg sourcePair (hLift hy)
    _ = _ := arclength_source_metric K c y hNormal u v

run_cmd recordBoundary "EXACT_PATCHED_CONE_METRIC_ON_ARCLENGTH_GERM"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
theorem the_actual_arclength_cover_pulls_back_the_patched_end_metric_to_the_euclidean_metric : literalOriginalJudgment := by
  intro K n hn b c R hR Ω arc p
  refine ⟨punctured_arclength_open K c R, ?_, ?_⟩
  · intro y hy
    exact (arclength_covered_metric_at K hn b c hR hy).1.contMDiffWithinAt
  · intro y hy
    exact (arclength_covered_metric_at K hn b c hR hy).2

run_cmd recordBoundary "SOURCE_EOF"
#print axioms the_actual_arclength_cover_pulls_back_the_patched_end_metric_to_the_euclidean_metric

end KnotHolonomy.ProofExecution20261113.OriginalASDNativeArclengthCoverPullsBackTheSameBoundaryMetric
