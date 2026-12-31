import KnotHolonomy.ProofExecution20261113.OriginalASDCutEndProfilesHaveTheirActualFourDimensionalWeakJets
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

namespace KnotHolonomy.ProofExecution20261113.OriginalASDArclengthEndCutReadsTheActualPhysicalZeroForm

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1290:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_872938cb87bb_B1290_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

attribute [local instance] tubeLongitudeBorel tubeLongitudeBorelSpace
attribute [local instance] nativeTubeSourceBorel nativeTubeSourceBorelSpace

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 260000 in
set_option backward.isDefEq.respectTransparency false in
set_option linter.unusedTactic false in
theorem the_native_arclength_cut_reads_the_original_zero_form_in_the_actual_cover_frame :
∀ (K : Representative) (n : ℕ) (hn : n ≠ 0)
  (ell : ℕ) (z₀ : Circle) (b : Complement K) (c : Circle) (R : ℝ)
  (hR : R ≤ innerRadius K) (chi : 𝓢(Spatial, ℝ)),
    let Ω := tubeArclengthSpatialRegion K c R ∩
      {y : Spatial | (arclengthSpatialCoordinates.symm y).2 ≠ 0};
    let arc := tubeArclengthSpatialChart K c;
    let baseVol := patchedConeMeasure K (n : ℝ);
    let EndR := Lp SU2HilbertTrace.HilbertSU2 2 baseVol;
    let Hn := FixedCone.H K (n : ℝ);
    let Read := fun v : Hn => schwartzL2Product (realSchwartz chi)
      (complexifyRealL2 (regularArclengthL2 K c R (wholeRegularCoverL2Map K hn ell z₀ b hR v)));
    ∀ (ι : EndR →ₗᵢ[ℝ] Hn),
      (∀ f : EndR, (ι f : Complement K → SU2OneForm.RealForm) =ᵐ[baseVol]
        fun p => FixedCone.zeroFormInclusion (f p)) →
      (∀ y ∈ Ω, arc.symm y ∈ nativeTubeSourceOpen K) ∧
      ∀ f : EndR, ∀ᵐ y ∂(volume : Measure Spatial).restrict Ω,
        ∀ hy : arc.symm y ∈ nativeTubeSourceOpen K,
          Read (ι f) y = (chi y : ℂ) • SU2OneForm.realEmbedding
            (regularCoverFiberMap K n ell z₀ ⟨arc.symm y,hy⟩
              (FixedCone.zeroFormInclusion (f (nativeTubeCoveredParam K n ⟨arc.symm y,hy⟩)))) := by
  intro K n hn ell z₀ b c R hR chi Ω arc baseVol EndR Hn Read ι hZero
  have hDomain (y : Spatial) (hy : y ∈ Ω) : arc.symm y ∈ nativeTubeSourceOpen K := by
    have hyBall : (arclengthSpatialCoordinates.symm y).2 ∈ Metric.ball 0 R := hy.1.2
    have hyNorm : ‖(arclengthSpatialCoordinates.symm y).2‖ < R := by
      simpa only [Metric.mem_ball, dist_zero_right] using hyBall
    have hyPuncture : (arclengthSpatialCoordinates.symm y).2 ≠ 0 := hy.2
    have hNormal : (arc.symm y).2 = (arclengthSpatialCoordinates.symm y).2 := by
      change ((tubeArclengthSpatialChart K c).symm y).2 = _
      rw [tubeArclengthSpatialChart_symm_apply, arclengthSpatialCoordinates_symm_apply]
    change ‖(arc.symm y).2‖ < tubeRadius K ∧ (arc.symm y).2 ≠ 0
    rw [hNormal]
    exact ⟨hyNorm.trans_le (hR.trans
      ((innerRadius_lt_outerRadius K).trans (outerRadius_lt_tubeRadius K)).le), hyPuncture⟩
  refine ⟨hDomain, ?_⟩
  intro f
  run_tac liftM (recordBoundary "ORIGINAL_PUNCTURED_CHART_DOMAIN")
  let U := wholeRegularCoverL2Map K hn ell z₀ b hR (ι f)
  let Frame := fun x : nativeTubeSourceOpen K =>
    regularCoverFiberMap K n ell z₀ x (FixedCone.zeroFormInclusion (f (nativeTubeCoveredParam K n x)))
  let P := fun x : Source => ∀ hx : x ∈ nativeTubeSourceOpen K, U x = Frame ⟨x,hx⟩
  have hInv : (fun x : nativeTubeSourceOpen K => U (x : Source)) =ᵐ[regularOpenSourceMeasure K R]
      regularCoverLift K hn ell z₀ b hR (ι f) :=
    regularSourceL2Equiv_symm_ae K hR (regularCoverLift K hn ell z₀ b hR (ι f))
  have hLift := regularCoverLift_ae K hn ell z₀ b hR (ι f)
  have hCovered := nativeTubeCoveredParam_ae K hn b hR (hZero f)
  have hP : ∀ᵐ x ∂regularTubeSourceMeasure K R, P x := by
    rw [← (regularSourceInclusionMeasurePreserving K hR).map_eq]
    apply ((MeasurableEmbedding.subtype_coe (nativeTubeSourceOpen K).isOpen.measurableSet).ae_map_iff).2
    filter_upwards [hInv,hLift,hCovered] with x hxInv hxLift hxZero
    intro hx
    change U (x : Source) = Frame ⟨(x : Source),hx⟩
    have hSubtype : (⟨(x : Source),hx⟩ : nativeTubeSourceOpen K) = x := Subtype.ext rfl
    rw [hSubtype, hxInv, hxLift]
    change regularCoverFiberMap K n ell z₀ x (ι f (nativeTubeCoveredParam K n x)) = Frame x
    rw [hxZero]
  run_tac liftM (recordBoundary "SAME_ZERO_FORM_LIFT_ON_WHOLE_REGULAR_SOURCE_AE")
  let Reg := tubeArclengthSpatialRegion K c R
  let dy : Measure Spatial := volume
  have hRegRestriction : dy.restrict Ω ≤ dy.restrict Reg :=
    Measure.restrict_mono inter_subset_left le_rfl
  have hChartP : ∀ᵐ y ∂dy.restrict Reg, P (arc.symm y) :=
    (tubeArclengthSpatialChart_measurePreserving K c R).quasiMeasurePreserving.ae
      (hP.filter_mono (ae_mono Measure.restrict_le_self))
  have hMem : ∀ᵐ y ∂dy.restrict Reg, y ∈ Reg :=
    ae_restrict_mem (tubeArclengthSpatialRegion_isOpen K c R).measurableSet
  let RealRead := regularArclengthL2 K c R U
  let ComplexRead := complexifyRealL2 RealRead
  have hReal := regularArclengthL2_ae K c R U
  have hComplex := complexifyRealL2_ae RealRead
  have hCut := schwartzL2Product_ae (realSchwartz chi) ComplexRead
  filter_upwards [
    hChartP.filter_mono (ae_mono hRegRestriction), hMem.filter_mono (ae_mono hRegRestriction),
    hReal.filter_mono (ae_mono Measure.restrict_le_self),
    hComplex.filter_mono (ae_mono Measure.restrict_le_self),
    hCut.filter_mono (ae_mono Measure.restrict_le_self)] with y hyP hyReg hyReal hyComplex hyCut
  intro hy
  change schwartzL2Product (realSchwartz chi) ComplexRead y =
    (chi y : ℂ) • SU2OneForm.realEmbedding (Frame ⟨arc.symm y,hy⟩)
  rw [hyCut, realSchwartz_apply, hyComplex, hyReal, regularArclengthFunction,
    Set.indicator_of_mem hyReg, hyP hy]

run_cmd recordBoundary "EXACT_ARCLENGTH_AND_COMPLEX_CUTOFF_READ"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDArclengthEndCutReadsTheActualPhysicalZeroForm
