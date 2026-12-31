import KnotHolonomy.ProofExecution20261113.OriginalASDArclengthEndCutReadsTheActualPhysicalZeroForm
import KnotHolonomy.ProofExecution20261113.OriginalASDArclengthEndFrameRecoversItsPhysicalColor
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

namespace KnotHolonomy.ProofExecution20261113.OriginalASDArclengthScalarFrameHasItsActualSmoothLongitudeConnection

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1298:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_0f9dcfafbafe_B1298_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

set_option backward.isDefEq.respectTransparency false in
private theorem regular_frame_on_zero_forms (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (z₀ : Circle) (x : nativeTubeSourceOpen K) (a : SU2HilbertTrace.HilbertSU2) :
    regularCoverFiberMap K n ell z₀ x (FixedCone.zeroFormInclusion a) =
      FixedCone.zeroFormInclusion (SU2HilbertTrace.gaugeIsometry (nativeRegularGauge K ell x) a) := by
  have hField := regularCoverFiberMap_field K hn ell z₀ (nativeZeroForm K (fun _ => a)) x
  rw [nativeZeroForm_coordinates] at hField
  refine hField.trans ?_
  apply PiLp.ext
  intro i
  fin_cases i <;>
    simp [regularCoverCoefficients, coveredExtendedCoefficients, nativeTubeCoveredPairCoefficients,
      nativeZeroForm, FixedCone.zeroFormInclusion, nativeRegularGauge]

set_option backward.isDefEq.respectTransparency false in
private theorem arclength_longitude_derivative (K : Representative) (c : Circle)
    (y v : Spatial) :
    (mfderiv 𝓘(ℝ,Spatial) sourceModel (tubeArclengthSpatialChart K c).symm y
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm v)).1 =
      v.ofLp 0 • ((tubeLongitudinalSpeed K ((tubeArclengthSpatialChart K c).symm y).1)⁻¹ •
        DiagramReparametrization.angularDirection ((tubeArclengthSpatialChart K c).symm y).1) := by
  have hi := (arclengthSpatialCoordinates.symm.differentiableAt (x := y)).mdifferentiableAt
  have hp := (tubeArclengthSourceParam_contMDiff K c).mdifferentiable (by simp)
    (arclengthSpatialCoordinates.symm y)
  have h := mfderiv_comp_apply y hp hi ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm v)
  rw [mfderiv_eq_fderiv, arclengthSpatialCoordinates.symm.fderiv] at h
  change mfderiv 𝓘(ℝ,Spatial) sourceModel (tubeArclengthSpatialChart K c).symm y
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm v) =
    mfderiv 𝓘(ℝ, ℝ × E2) sourceModel (tubeArclengthSourceParam K c) (arclengthSpatialCoordinates.symm y)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (arclengthSpatialCoordinates.symm y)).symm
        (arclengthSpatialCoordinates.symm v)) at h
  rw [tubeArclengthSourceParam_mfderiv] at h
  exact congrArg Prod.fst h

run_cmd recordBoundary "ORIGINAL_ZERO_FORM_AND_TRUE_LONGITUDINAL_DERIVATIVE"

set_option linter.tacticAnalysis.introMerge false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 260000 in
set_option backward.isDefEq.respectTransparency false in
theorem the_actual_regular_scalar_end_frame_intertwines_the_boundary_connection_with_its_smooth_longitude_part :
∀ (K : Representative) (n : ℕ) (hn : n ≠ 0)
  (ell : ℕ) (z₀ : Circle) (base : Complement K) (c : Circle) (R S : ℝ), R ≤ innerRadius K →
  R ≤ S →
  ∀ (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (q : ℝ), (n : ℝ) * q = (ell : ℝ) →
    ∀ (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ),
      ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
        (fun z : TangentBundle (𝓡 1) Circle => beta z.proj z.2) →
      NativeCollarNormalForm K A q beta S →
      let Ω := tubeArclengthSpatialRegion K c R ∩
        {y : Spatial | (arclengthSpatialCoordinates.symm y).2 ≠ 0};
      let arc := tubeArclengthSpatialChart K c;
      let p := fun y : Spatial => regularCoveredParam K n base (arc.symm y);
      let Color := SU2HilbertTrace.HilbertSU2;
      ∃ (G : Spatial → Color →L[ℝ] Color) (C : Spatial → Spatial →L[ℝ] Color →L[ℝ] Color),
        ContDiffOn ℝ ∞ G Ω ∧ ContDiff ℝ ∞ C ∧
        (∃ M : ℝ, 0 < M ∧ ∀ y, ‖C y‖ ≤ M) ∧
        (∀ (y u : Spatial),
          C y u = (u.ofLp 0 * regularLongitudeCoefficient K beta (arc.symm y).1) •
            SU2HilbertTrace.adjoint (angularConnection 1)) ∧
        (∀ y ∈ Ω, ∀ (hy : arc.symm y ∈ nativeTubeSourceOpen K) (v : Color),
          G y v = SU2HilbertTrace.gaugeIsometry (nativeRegularGauge K ell ⟨arc.symm y,hy⟩) v ∧
          regularCoverFiberMap K n ell z₀ ⟨arc.symm y,hy⟩ (FixedCone.zeroFormInclusion v) =
            FixedCone.zeroFormInclusion (G y v)) ∧
        ∀ f : Complement K → Color, ContMDiff (𝓡 3) 𝓘(ℝ,Color) ∞ f →
          ∀ y ∈ Ω, ∀ v : Spatial,
            let Fy := fun z : Spatial => G z (f (p z));
            let dp := mfderiv 𝓘(ℝ,Spatial) (𝓡 3) p y
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm v);
            fderiv ℝ Fy y v + C y v (Fy y) =
              G y (hilbertNativeAdjointConnection (𝓡 3) A hA f (p y) dp)

:= by
  classical
  intro K n hn ell z₀ base c R S hR hRS A hA q hCompat beta hBeta hCollar Ω arc p Color
  obtain ⟨hΩ, hDomain, _⟩ :=
    OriginalASDArclengthEndFrameRecoversItsPhysicalColor.the_actual_arclength_cover_frame_has_a_smooth_contracting_physical_color_recovery
      K n hn ell z₀ c R hR
  have hRadius (y : Spatial) (hy : y ∈ Ω) : ‖(arc.symm y).2‖ < R := by
    have hyBall : (arclengthSpatialCoordinates.symm y).2 ∈ Metric.ball 0 R := hy.1.2
    have hNormal : (arc.symm y).2 = (arclengthSpatialCoordinates.symm y).2 := by
      change ((tubeArclengthSpatialChart K c).symm y).2 = _
      rw [tubeArclengthSpatialChart_symm_apply, arclengthSpatialCoordinates_symm_apply]
    rw [hNormal]
    simpa only [Metric.mem_ball, dist_zero_right] using hyBall
  let Lift (x : nativeTubeSourceOpen K) (y : Spatial) : nativeTubeSourceOpen K :=
    if hy : arc.symm y ∈ nativeTubeSourceOpen K then ⟨arc.symm y, hy⟩ else x
  have hLiftValue (x : nativeTubeSourceOpen K) (y : Spatial) (hy : y ∈ Ω) :
      Lift x y = ⟨arc.symm y, hDomain y hy⟩ := dite_eq_left (hDomain y hy)
  have hLiftAt (x : nativeTubeSourceOpen K) (y : Spatial) (hy : y ∈ Ω) :
      ContMDiffAt 𝓘(ℝ,Spatial) sourceModel ∞ (Lift x) y := by
    apply (ContMDiffAt.subtypeVal_comp_iff (nativeTubeSourceOpen K) (Lift x) y).mp
    refine (tubeArclengthSpatialChart_symm_contMDiff K c).contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hΩ.mem_nhds hy] with z hz
    exact congrArg (Subtype.val : nativeTubeSourceOpen K → Source) (hLiftValue x z hz)
  let G (y : Spatial) : Color →L[ℝ] Color :=
    if hy : arc.symm y ∈ nativeTubeSourceOpen K then
      (SU2HilbertTrace.gaugeIsometry (nativeRegularGauge K ell ⟨arc.symm y, hy⟩)).toContinuousLinearMap
    else 0
  have hGValue (y : Spatial) (hy : arc.symm y ∈ nativeTubeSourceOpen K) (v : Color) :
      G y v = SU2HilbertTrace.gaugeIsometry (nativeRegularGauge K ell ⟨arc.symm y, hy⟩) v := by
    rw [show G y = _ from dite_eq_left hy]
    rfl
  have hG : ContDiffOn ℝ ∞ G Ω := contDiffOn_clm_apply.mpr fun v y hy => by
    let x : nativeTubeSourceOpen K := ⟨arc.symm y, hDomain y hy⟩
    have hs := hilbertGauge_contMDiff sourceModel (nativeRegularGauge K ell)
      (fun _ : nativeTubeSourceOpen K => v) (nativeRegularGauge_contMDiff K ell) contMDiff_const
    have hComp : ContDiffAt ℝ ∞
        (fun t => SU2HilbertTrace.gaugeIsometry (nativeRegularGauge K ell (Lift x t)) v) y :=
      (hs.contMDiffAt.comp y (hLiftAt x y hy)).contDiffAt
    refine (hComp.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hΩ.mem_nhds hy] with t ht
    rw [hGValue t (hDomain t ht) v, hLiftValue x t ht]
  let B (y : Spatial) := regularLongitudeCoefficient K beta (arc.symm y).1
  let B₀ := nativeLongitudeBound K beta hBeta
  let Hact : Color →L[ℝ] Color := SU2HilbertTrace.adjoint (angularConnection 1)
  let d₀ : Spatial →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  let T₀ : Spatial →L[ℝ] Color →L[ℝ] Color := d₀.smulRight Hact
  let C (y : Spatial) : Spatial →L[ℝ] Color →L[ℝ] Color := B y • T₀
  have hB : ContDiff ℝ ∞ B :=
    ((regularLongitudeCoefficient_contMDiff K beta hBeta).comp
      (contMDiff_fst.comp (tubeArclengthSpatialChart_symm_contMDiff K c))).contDiff
  have hCValue (y u : Spatial) : C y u = (u.ofLp 0 * B y) • Hact := by
    change B y • (u.ofLp 0 • Hact) = _
    rw [smul_smul, mul_comm]
  have hC : ContDiff ℝ ∞ C := by
    apply contDiff_clm_apply_iff.mpr
    intro u
    apply contDiff_clm_apply_iff.mpr
    intro a
    simp only [hCValue, smul_apply]
    change ContDiff ℝ ∞ (fun y => (u.ofLp 0 * B y) •
      (Hact a : SU2HilbertTrace.HilbertSU2))
    exact (contDiff_const.mul hB).smul contDiff_const
  have hBound : ∃ M : ℝ, 0 < M ∧ ∀ y, ‖C y‖ ≤ M := by
    have hNonneg : 0 ≤ B₀ := nativeLongitudeBound_nonneg K beta hBeta
    refine ⟨B₀ * ‖T₀‖ + 1, by positivity, ?_⟩
    intro y
    have hBy : |B y| ≤ B₀ := nativeLongitudeBound_spec K beta hBeta (arc.symm y).1
    have hNorm (y : Spatial) : ‖C y‖ ≤ |B y| * ‖T₀‖ := by
      refine ContinuousLinearMap.opNorm_le_bound (C y) (mul_nonneg (abs_nonneg (B y)) (norm_nonneg T₀)) ?_
      intro u
      change ‖B y • T₀ u‖ ≤ _
      have hScalar : ‖B y • T₀ u‖ ≤ |B y| * ‖T₀ u‖ := by
        change ‖B y • (T₀ u : SU2HilbertTrace.HilbertSU2 →L[ℝ]
          SU2HilbertTrace.HilbertSU2)‖ ≤ _
        simpa only [Real.norm_eq_abs] using ContinuousLinearMap.opNorm_smul_le (B y)
          (T₀ u : SU2HilbertTrace.HilbertSU2 →L[ℝ] SU2HilbertTrace.HilbertSU2)
      exact hScalar.trans (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (T₀.le_opNorm u) (abs_nonneg _))
    exact (hNorm y).trans ((mul_le_mul_of_nonneg_right hBy (norm_nonneg T₀)).trans
      (le_add_of_nonneg_right zero_le_one))
  run_tac liftM (recordBoundary "SAME_SMOOTH_SCALAR_GAUGE_AND_GLOBALLY_BOUNDED_LONGITUDE_CLM")
  refine ⟨G, C, hG, hC, hBound, hCValue, ?_, ?_⟩
  · intro y hy hyt v
    refine ⟨hGValue y hyt v, ?_⟩
    rw [hGValue y hyt v]
    exact regular_frame_on_zero_forms K hn ell z₀ ⟨arc.symm y, hyt⟩ v
  · intro f hf y hy v Fy dp
    let x₀ : nativeTubeSourceOpen K := ⟨arc.symm y, hDomain y hy⟩
    let l := Lift x₀
    let x := l y
    let w := (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm v
    let dx : TangentSpace sourceModel x := mfderiv 𝓘(ℝ,Spatial) sourceModel l y w
    let pNative := nativeTubeCoveredParam K n
    have hl := hLiftAt x₀ y hy
    have hlDiff := hl.mdifferentiableAt (by simp)
    have hArcVal : (x : Source) = arc.symm y :=
      congrArg (Subtype.val : nativeTubeSourceOpen K → Source) (hLiftValue x₀ y hy)
    have hParam (z : Spatial) (hz : z ∈ Ω) : p z = pNative (l z) := by
      rw [show l z = ⟨arc.symm z, hDomain z hz⟩ from hLiftValue x₀ z hz]
      exact regularCoveredParam_apply K n base ⟨arc.symm z, hDomain z hz⟩
    have hParamGerm : p =ᶠ[𝓝 y] pNative ∘ l := by
      filter_upwards [hΩ.mem_nhds hy] with z hz
      exact hParam z hz
    have hParamVal : p y = pNative x := hParam y hy
    have hNativeDiff := (nativeTubeCoveredParam_contMDiff K n).mdifferentiable (by simp) x
    have hParamDeriv : (mfderiv 𝓘(ℝ,Spatial) (𝓡 3) p y :
          TangentSpace 𝓘(ℝ,Spatial) y →L[ℝ] EuclideanSpace ℝ (Fin 3)) =
        mfderiv 𝓘(ℝ,Spatial) (𝓡 3) (pNative ∘ l) y := by
      rw [hParamGerm.mfderiv_eq]
      rfl
    have hDP : (dp : EuclideanSpace ℝ (Fin 3)) = mfderiv sourceModel (𝓡 3) pNative x dx :=
      (congrArg (fun t : TangentSpace 𝓘(ℝ,Spatial) y →L[ℝ] EuclideanSpace ℝ (Fin 3) => t w) hParamDeriv).trans
        (mfderiv_comp_apply y hNativeDiff hlDiff w)
    have hGauge (z : Spatial) (hz : z ∈ Ω) (a : Color) :
        G z a = SU2HilbertTrace.gaugeIsometry (nativeRegularGauge K ell (l z)) a := by
      rw [show l z = ⟨arc.symm z, hDomain z hz⟩ from hLiftValue x₀ z hz]
      exact hGValue z (hDomain z hz) a
    let Fs : nativeTubeSourceOpen K → Color := f ∘ pNative
    let Rs (z : nativeTubeSourceOpen K) := SU2HilbertTrace.gaugeIsometry (nativeRegularGauge K ell z) (Fs z)
    have hFs : ContMDiff sourceModel 𝓘(ℝ,Color) ∞ Fs :=
      hf.comp (nativeTubeCoveredParam_contMDiff K n)
    have hRs : ContMDiff sourceModel 𝓘(ℝ,Color) ∞ Rs :=
      hilbertGauge_contMDiff sourceModel (nativeRegularGauge K ell) Fs (nativeRegularGauge_contMDiff K ell) hFs
    have hRy (z : Spatial) (hz : z ∈ Ω) : Fy z = Rs (l z) := by
      change G z (f (p z)) = _
      rw [hParam z hz, hGauge z hz]
      rfl
    have hRGerm : Fy =ᶠ[𝓝 y] Rs ∘ l := by
      filter_upwards [hΩ.mem_nhds hy] with z hz
      exact hRy z hz
    have hPrim : fderiv ℝ Fy y v = mvfderiv sourceModel Rs x dx := by
      rw [hRGerm.fderiv_eq]
      have h := mvfderiv_comp_apply y
        (hRs.mdifferentiable (by simp) x) hlDiff w
      rw [mvfderiv_eq_fderiv] at h
      have hw : NormedSpace.fromTangentSpace (𝕜 := ℝ) y w = v :=
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).apply_symm_apply v
      simpa only [dx, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hw] using h
    run_tac liftM (recordBoundary "ACTUAL_COVER_COMPOSITION_WITH_UNCHANGED_DP_AND_FY_GERM")
    let inc : nativeTubeSourceOpen K → Source := Subtype.val
    have hInc : ContMDiff sourceModel sourceModel ∞ inc := contMDiff_subtype_val
    have hArcGerm : inc ∘ l =ᶠ[𝓝 y] (arc.symm : Spatial → Source) := by
      filter_upwards [hΩ.mem_nhds hy] with z hz
      exact congrArg (Subtype.val : nativeTubeSourceOpen K → Source) (hLiftValue x₀ z hz)
    have hArcDeriv : (mfderiv 𝓘(ℝ,Spatial) sourceModel (inc ∘ l) y :
          TangentSpace 𝓘(ℝ,Spatial) y →L[ℝ] TangentSpace sourceModel (arc.symm y)) =
        mfderiv 𝓘(ℝ,Spatial) sourceModel (arc.symm : Spatial → Source) y := by
      rw [hArcGerm.mfderiv_eq]
      rfl
    have hTangent : (nativeTubeSourceDerivativeEquiv K x dx :
          TangentSpace sourceModel (arc.symm y)) =
        mfderiv 𝓘(ℝ,Spatial) sourceModel (arc.symm : Spatial → Source) y w := by
      rw [nativeTubeSourceDerivativeEquiv_apply]
      exact (mfderiv_comp_apply y (hInc.mdifferentiable (by simp) x) hlDiff w).symm.trans
        (congrArg
          (fun L : TangentSpace 𝓘(ℝ,Spatial) y →L[ℝ] TangentSpace sourceModel (arc.symm y) => L w)
          hArcDeriv)
    have hLongTangent : (nativeTubeSourceDerivativeEquiv K x dx).1 =
        v.ofLp 0 • ((tubeLongitudinalSpeed K x.val.1)⁻¹ •
          DiagramReparametrization.angularDirection x.val.1) := by
      calc
        _ = (mfderiv 𝓘(ℝ,Spatial) sourceModel (arc.symm : Spatial → Source) y w).1 :=
          congrArg Prod.fst hTangent
        _ = v.ofLp 0 • ((tubeLongitudinalSpeed K (arc.symm y).1)⁻¹ •
              DiagramReparametrization.angularDirection (arc.symm y).1) :=
          arclength_longitude_derivative K c y v
        _ = _ := by rw [hArcVal]
    let a := v.ofLp 0 * B y
    have hLong : beta x.val.1 (nativeTubeSourceDerivativeEquiv K x dx).1 = a := by
      rw [hLongTangent, map_smul]
      change v.ofLp 0 * regularLongitudeCoefficient K beta x.val.1 = a
      rw [hArcVal]
    have hxRadius : ‖x.val.2‖ < S := by
      rw [hArcVal]
      exact (hRadius y hy).trans_le hRS
    have hTrans :
        tangentFormToSU2 sourceModel (nativeRegularMatrix K n ell A)
          (nativeRegularMatrix_su2 K n ell A hA) x dx = angularConnection a := by
      apply Subtype.ext
      change nativeRegularMatrix K n ell A x dx = a • KnotHolonomy.Analysis.SU2AngularConnection.H
      rw [nativeRegularMatrix_collar_compatible K n ell A q hCompat beta S hCollar x hxRadius dx, hLong]
    have hCov := nativeRegularMatrix_covariance K n ell A hA Fs x
      (hFs.mdifferentiable (by simp) x) dx
    have hPull := nativeTubeCoveredConnection_pullback K n A hA f x
      (hf.mdifferentiable (by simp) (pNative x)) dx
    let evalConn (z : Complement K) (u : EuclideanSpace ℝ (Fin 3)) : Color :=
      hilbertNativeAdjointConnection (𝓡 3) A hA f z u
    have hEval : evalConn (p y) dp = evalConn (pNative x) (mfderiv sourceModel (𝓡 3) pNative x dx) :=
      congrArg₂ evalConn hParamVal hDP
    run_tac liftM (recordBoundary "NATIVE_COMPATIBLE_CONNECTION_HAS_ONLY_THE_ORIGINAL_LONGITUDE")
    calc
      fderiv ℝ Fy y v + C y v (Fy y) = mvfderiv sourceModel Rs x dx + a • Hact (Rs x) := by
        rw [hPrim, hCValue, hRy y hy]
        rfl
      _ = hilbertNativeAdjointConnection sourceModel (nativeRegularMatrix K n ell A)
          (nativeRegularMatrix_su2 K n ell A hA) Rs x dx := by
        simp only [hilbertNativeAdjointConnection_apply, hTrans, hilbertAdjoint_angularConnection a (Rs x), Hact] <;> rfl
      _ = SU2HilbertTrace.gaugeIsometry (nativeRegularGauge K ell x)
          (hilbertNativeAdjointConnection sourceModel (nativeTubeCoveredMatrix K n A)
            (nativeTubeCoveredMatrix_su2 K n A hA) Fs x dx) := hCov
      _ = SU2HilbertTrace.gaugeIsometry (nativeRegularGauge K ell x)
          (evalConn (pNative x) (mfderiv sourceModel (𝓡 3) pNative x dx)) :=
        congrArg (SU2HilbertTrace.gaugeIsometry (nativeRegularGauge K ell x)) hPull
      _ = G y (hilbertNativeAdjointConnection (𝓡 3) A hA f (p y) dp) := by
        change _ = G y (evalConn (p y) dp)
        rw [hEval, hGauge y hy]
  run_tac liftM (recordBoundary "ACTUAL_BETA_INTERTWINING_WITH_SAME_REAL_GAUGE_AND_DP")

run_cmd recordBoundary "DECLARATION_DONE"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDArclengthScalarFrameHasItsActualSmoothLongitudeConnection

set_option linter.unusedVariables false
