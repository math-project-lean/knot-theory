import KnotHolonomy.Dots.Development.ImmersedCobordism.SourceSheetComplexCharts
import KnotHolonomy.Dots.Development.ImmersedCobordism.SheetNormalCoordinates
import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupCanonicalJacobian
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold ComplexConjugate
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism

namespace KnotHolonomy.ProofExecution20261113.OriginalBranchNormalBlowdownReadsItsActualOrderedCoordinates

variable {K : Representative}

/- Tangent coordinate first, transverse coordinate second. Both complex
   directions, not just the transverse direction, carry the actual reflected
   second-sheet conjugation. -/
private def rawSource {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (b : Bool) (q : ℂ × ℂ) : ℂ × ℂ :=
  (sheetFiberCorrection s b q.2, sheetFiberCorrection s b q.1)

private def readTarget {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (b : Bool) (q : ℂ × ℂ) : ℂ × ℂ :=
  if b then rawSource s b q else q

private def localBranch (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool) :
    OpenPartialHomeomorph (globalLocalOpen d y) (ℂ × ℂ) :=
  (sheetComplexChart b).subtypeRestr ⟨globalExceptionalLocal d y (northSphere 0)⟩

private def actualBranch (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool) :
    OpenPartialHomeomorph (GlobalBlowup d) (ℂ × ℂ) :=
  (localBranch d y b).lift_openEmbedding (globalLocalSiteInclusion_isOpenEmbedding d y)

private def physical (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool)
    (q : ℂ × ℂ) : ℂ × ℂ :=
  let s := disjointDoublePointSites d y
  readTarget s b (complexFour.symm ((normalizedSiteChart s).symm
    (globalBlowdown d ((actualBranch d y b).symm (rawSource s b q)))))

private def model (q : ℂ × ℂ) : ℂ × ℂ := (q.1, q.1 * q.2)

private theorem correction_mul {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (b : Bool) (u v : ℂ) :
    sheetFiberCorrection s b (u * v) =
      sheetFiberCorrection s b u * sheetFiberCorrection s b v := by
  classical
  cases b
  · rfl
  · by_cases hn : y.val ∈ negativeDoubleImages d.map <;>
      simp [sheetFiberCorrection, siteSecondParameter, hn, map_mul]

private theorem correction_mul_canceled {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (b : Bool) (u v : ℂ) :
    sheetFiberCorrection s b (sheetFiberCorrection s b u * sheetFiberCorrection s b v) =
      u * v := by
  rw [← correction_mul, sheetFiberCorrection_involutive]

private theorem chart_source_at_actual_sheet (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (b : Bool) (u : ℂ) (hu : u ∈ (sourceSheetComplexChart d y b).target) :
    globalProperTransform d ((sourceSheetComplexChart d y b).symm u) ∈
      (actualBranch d y b).source := by
  let p := (sourceSheetComplexChart d y b).symm u
  have hp : p ∈ properTransformSheetOpen d (y, b) :=
    (sourceSheetComplexChart d y b).map_target hu
  change globalProperTransform d p ∈ (actualBranch d y b).source
  rw [globalProperTransform_on_sheet d (y, b) ⟨p, hp⟩]
  refine ⟨properTransformSheetLocal d (y, b) ⟨p, hp⟩, ?_, rfl⟩
  simp only [localBranch, OpenPartialHomeomorph.subtypeRestr_source, mem_preimage]
  change siteSourceLift (disjointDoublePointSites d y) b (p : E2) ∈ (sheetComplexChart b).source
  exact siteSourceLift_mem_sheetComplexChart _ b _

private theorem actual_chart_value (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (b : Bool) (u : ℂ) (hu : u ∈ (sourceSheetComplexChart d y b).target) :
    actualBranch d y b (globalProperTransform d ((sourceSheetComplexChart d y b).symm u)) =
      rawSource (disjointDoublePointSites d y) b (u, 0) := by
  let p := (sourceSheetComplexChart d y b).symm u
  have hp : p ∈ properTransformSheetOpen d (y, b) :=
    (sourceSheetComplexChart d y b).map_target hu
  change actualBranch d y b (globalProperTransform d p) = _
  rw [globalProperTransform_on_sheet d (y, b) ⟨p, hp⟩]
  change actualBranch d y b
    (globalLocalSiteInclusion d y (properTransformSheetLocal d (y, b) ⟨p, hp⟩)) = _
  unfold actualBranch
  rw [OpenPartialHomeomorph.lift_openEmbedding_apply]
  change sheetComplexChart b (siteSourceLift (disjointDoublePointSites d y) b (p : E2)) = _
  rw [sheetComplexChart_siteSourceLift]
  have he : siteSheetCoordinate (disjointDoublePointSites d y) b (p : E2) = u :=
    (sourceSheetComplexChart d y b).right_inv hu
  rw [he]
  simp only [rawSource, map_zero]

private theorem chart_target_at_actual_sheet (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (b : Bool) (u : ℂ) (hu : u ∈ (sourceSheetComplexChart d y b).target) :
    rawSource (disjointDoublePointSites d y) b (u, 0) ∈ (actualBranch d y b).target := by
  rw [← actual_chart_value d y b u hu]
  exact (actualBranch d y b).map_source (chart_source_at_actual_sheet d y b u hu)

private theorem chart_inverse_at_actual_sheet (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (b : Bool) (u : ℂ) (hu : u ∈ (sourceSheetComplexChart d y b).target) :
    (actualBranch d y b).symm (rawSource (disjointDoublePointSites d y) b (u, 0)) =
      globalProperTransform d ((sourceSheetComplexChart d y b).symm u) := by
  rw [← actual_chart_value d y b u hu]
  exact (actualBranch d y b).left_inv (chart_source_at_actual_sheet d y b u hu)

private theorem actual_inverse_is_local (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (b : Bool) (z : ℂ × ℂ) :
    (actualBranch d y b).symm z =
      globalLocalSiteInclusion d y ((localBranch d y b).symm z) := rfl

private theorem physical_chart_cancel (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (b : Bool) (z : ℂ × ℂ) :
    (normalizedSiteChart (disjointDoublePointSites d y)).symm
      (globalBlowdown d ((actualBranch d y b).symm z)) =
      realBlowdown (((localBranch d y b).symm z).val) := by
  let s := disjointDoublePointSites d y
  let x := (localBranch d y b).symm z
  have hx : realBlowdown x.val ∈ (normalizedSiteChart s).source :=
    globalLocal_real_mem_chart d y x
  rw [actual_inverse_is_local]
  change (normalizedSiteChart s).symm (normalizedSiteChart s (realBlowdown x.val)) =
    realBlowdown x.val
  exact (normalizedSiteChart s).left_inv hx

private theorem actual_local_polynomial (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool)
    (q : ℂ × ℂ) (hq : rawSource (disjointDoublePointSites d y) b q ∈ (actualBranch d y b).target) :
    physical d y b q = model q := by
  let s := disjointDoublePointSites d y
  let v := rawSource s b q
  have hres : (((localBranch d y b).symm v).val) = (sheetComplexChart b).symm v :=
    OpenPartialHomeomorph.subtypeRestr_symm_apply _ _ hq
  change readTarget s b (complexFour.symm ((normalizedSiteChart s).symm
    (globalBlowdown d ((actualBranch d y b).symm v)))) = _
  rw [physical_chart_cancel, hres]
  cases b
  · change complexFour.symm (complexFour (localBlowdown (northBlowupFrom v))) = _
    rw [northCanonicalBlowdown_actual, complexFour.symm_apply_apply]
    change (q.1, q.2 * q.1) = (q.1, q.1 * q.2)
    rw [mul_comm q.2 q.1]
  · change rawSource s true
      (complexFour.symm (complexFour (localBlowdown (southBlowupFrom v)))) = _
    rw [southCanonicalBlowdown_actual, complexFour.symm_apply_apply]
    change rawSource s true
      (sheetFiberCorrection s true q.2 * sheetFiberCorrection s true q.1,
        sheetFiberCorrection s true q.1) = _
    apply Prod.ext
    · exact sheetFiberCorrection_involutive s true q.1
    · change sheetFiberCorrection s true (sheetFiberCorrection s true q.2 *
        sheetFiberCorrection s true q.1) = q.1 * q.2
      rw [correction_mul_canceled, mul_comm q.2 q.1]

private theorem actual_local_germ (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool)
    (u : ℂ) (hu : u ∈ (sourceSheetComplexChart d y b).target) :
    physical d y b =ᶠ[𝓝 (u, 0)] model := by
  have hc : Continuous (rawSource (disjointDoublePointSites d y) b) :=
    ((sheetFiberCorrection (disjointDoublePointSites d y) b).continuous.comp continuous_snd).prodMk
      ((sheetFiberCorrection (disjointDoublePointSites d y) b).continuous.comp continuous_fst)
  have hp := chart_target_at_actual_sheet d y b u hu
  filter_upwards [hc.continuousAt.preimage_mem_nhds ((actualBranch d y b).open_target.mem_nhds hp)]
    with q hq
  exact actual_local_polynomial d y b q hq

private def coordinateDifferential (u : ℂ) : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
  (ContinuousLinearMap.fst ℂ ℂ ℂ).prod (u • ContinuousLinearMap.snd ℂ ℂ ℂ)

private theorem model_derivative_complex (u : ℂ) :
    HasFDerivAt model (coordinateDifferential u) (u, 0) := by
  have h₁ : HasFDerivAt (fun q : ℂ × ℂ => q.1)
      (ContinuousLinearMap.fst ℂ ℂ ℂ) (u, 0) := hasFDerivAt_fst
  have h₂ : HasFDerivAt (fun q : ℂ × ℂ => q.2)
      (ContinuousLinearMap.snd ℂ ℂ ℂ) (u, 0) := hasFDerivAt_snd
  have hmul : HasFDerivAt (fun q : ℂ × ℂ => q.1 * q.2)
      (u • ContinuousLinearMap.snd ℂ ℂ ℂ + (0 : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ) (u, 0) :=
    h₁.mul h₂
  have hz : (0 : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ = 0 := by
    apply ContinuousLinearMap.ext
    intro q
    change (0 : ℂ) * q.1 = 0
    exact zero_mul _
  rw [hz, add_zero] at hmul
  exact h₁.prodMk hmul

private theorem physical_derivative (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool)
    (u : ℂ) (hu : u ∈ (sourceSheetComplexChart d y b).target) :
    fderiv ℝ (physical d y b) (u, 0) = (coordinateDifferential u).restrictScalars ℝ := by
  rw [(actual_local_germ d y b u hu).fderiv_eq, ((model_derivative_complex u).restrictScalars ℝ).fderiv]

private theorem actual_normal_real_determinant
    (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool)
    (u : ℂ) (hu : u ∈ (sourceSheetComplexChart d y b).target) :
    LinearMap.det (fderiv ℝ (physical d y b) (u, 0)).toLinearMap = Complex.normSq u := by
  rw [(actual_local_germ d y b u hu).fderiv_eq,
    real_jacobian_of_complex_derivative (model_derivative_complex u),
    complexPairLinearMap_det]
  simp [coordinateDifferential, smul_eq_mul]

private def realFrame (f : (ℂ × ℂ) → (ℂ × ℂ)) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => complexFour (f (![ (1, 0), (Complex.I, 0), (0, 1), (0, Complex.I)] j)) i

private theorem source_frame_det_one {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (b : Bool) :
    Matrix.det (realFrame (rawSource s b)) = 1 := by
  classical
  rw [Matrix.det_succ_row_zero (n := 3)]
  cases b
  · norm_num [realFrame, rawSource, sheetFiberCorrection, complexFour_coordinates,
      Matrix.det_fin_three, Matrix.submatrix_apply, Fin.sum_univ_succ, Fin.succAbove,
      show Fin.succAbove (2 : Fin 4) (2 : Fin 3) = (3 : Fin 4) from rfl]
  · by_cases hn : y.val ∈ negativeDoubleImages d.map <;>
      norm_num [realFrame, rawSource, sheetFiberCorrection, siteSecondParameter, hn,
        complexFour_coordinates, Matrix.det_fin_three, Matrix.submatrix_apply,
        Fin.sum_univ_succ, Fin.succAbove,
        show Fin.succAbove (2 : Fin 4) (2 : Fin 3) = (3 : Fin 4) from rfl]

private theorem target_frame_det_one {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (b : Bool) :
    Matrix.det (realFrame (readTarget s b)) = 1 := by
  cases b
  · change Matrix.det (realFrame id) = 1
    rw [Matrix.det_succ_row_zero (n := 3)]
    norm_num [realFrame, complexFour_coordinates, Matrix.det_fin_three,
      Matrix.submatrix_apply, Fin.sum_univ_succ, Fin.succAbove,
      show Fin.succAbove (2 : Fin 4) (2 : Fin 3) = (3 : Fin 4) from rfl]
  · exact source_frame_det_one s true

private theorem actual_ambient_frame_jacobian (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (b : Bool) (u : ℂ) (hu : u ∈ (sourceSheetComplexChart d y b).target) :
    let s := disjointDoublePointSites d y
    let x := complexFour (if b then (0, sheetFiberCorrection s b u) else (u, 0))
    0 < LinearMap.det (fderiv ℝ (normalizedSiteChart s) x).toLinearMap := by
  let s := disjointDoublePointSites d y
  change 0 < LinearMap.det (fderiv ℝ (normalizedSiteChart s)
    (complexFour (if b then (0, sheetFiberCorrection s b u) else (u, 0)))).toLinearMap
  have hu' : ‖u‖ < s.radius := by
    change u ∈ Metric.ball 0 s.radius at hu
    simpa only [Metric.mem_ball, dist_zero_right] using hu
  apply normalizedSiteChart_jacobian_pos s
  apply normalizedSiteChart_closedBall_source
  apply Metric.mem_closedBall.mpr
  rw [dist_zero_right]
  cases b
  · change ‖complexFour (u, 0)‖ ≤ s.radius
    rw [complexFour_first_axis, sourcePlane_norm, Complex.orthonormalBasisOneI.repr.norm_map]
    exact hu'.le
  · change ‖complexFour (0, siteSecondParameter s u)‖ ≤ s.radius
    rw [complexFour_second_axis, secondPlane_norm, Complex.orthonormalBasisOneI.repr.norm_map,
      siteSecondParameter_norm]
    exact hu'.le

/-- The two local frames use the genuine source and the original ambient
    Jacobian. The germ is of the literal physical blowdown. Its differential
    preserves the actual sheet tangent and induces the stated transverse map. -/
theorem the_original_ordered_branch_blowdown_reads_its_physical_normal_differential :
    ∀ {K : Representative} (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool),
    let s := disjointDoublePointSites d y
    let A := fun q : ℂ × ℂ => (sheetFiberCorrection s b q.2, sheetFiberCorrection s b q.1)
    let B := fun q : ℂ × ℂ => if b then A q else q
    let e := ((sheetComplexChart b).subtypeRestr
      ⟨globalExceptionalLocal d y (northSphere 0)⟩).lift_openEmbedding
        (globalLocalSiteInclusion_isOpenEmbedding d y)
    let F := fun q : ℂ × ℂ => B (complexFour.symm ((normalizedSiteChart s).symm
      (globalBlowdown d (e.symm (A q)))))
    let frame : ((ℂ × ℂ) → (ℂ × ℂ)) → Matrix (Fin 4) (Fin 4) ℝ :=
      fun f i j => complexFour
        (f (![ (1, 0), (Complex.I, 0), (0, 1), (0, Complex.I)] j)) i
    Matrix.det (frame A) = 1 ∧ Matrix.det (frame B) = 1 ∧
    ∀ u : ℂ, u ∈ (sourceSheetComplexChart d y b).target →
      e.symm (A (u, 0)) = globalProperTransform d ((sourceSheetComplexChart d y b).symm u) ∧
      (F =ᶠ[𝓝 (u, 0)] fun q : ℂ × ℂ => (q.1, q.1 * q.2)) ∧
      0 < LinearMap.det (fderiv ℝ (normalizedSiteChart s)
        (complexFour (if b then (0, sheetFiberCorrection s b u) else (u, 0)))).toLinearMap ∧
      LinearMap.det (fderiv ℝ F (u, 0)).toLinearMap = Complex.normSq u ∧
      (∀ w : ℂ,
        fderiv ℝ F (u, 0) (w, 0) = (w, 0) ∧
        fderiv ℝ F (u, 0) (0, w) = (0, u * w)) ∧
      (u ≠ 0 → ∀ w : ℂ, fderiv ℝ F (u, 0) (0, u⁻¹ * w) = (0, w)) := by
  intro K d y b
  refine ⟨source_frame_det_one _ b, target_frame_det_one _ b, ?_⟩
  intro u hu
  refine ⟨chart_inverse_at_actual_sheet d y b u hu, actual_local_germ d y b u hu,
    actual_ambient_frame_jacobian d y b u hu, actual_normal_real_determinant d y b u hu, ?_, ?_⟩
  · intro w
    change fderiv ℝ (physical d y b) (u, 0) (w, 0) = _ ∧
      fderiv ℝ (physical d y b) (u, 0) (0, w) = _
    rw [physical_derivative d y b u hu]
    simp [coordinateDifferential, smul_eq_mul]
  · intro hne w
    change fderiv ℝ (physical d y b) (u, 0) (0, u⁻¹ * w) = _
    rw [physical_derivative d y b u hu]
    simp [coordinateDifferential, smul_eq_mul, hne]

end KnotHolonomy.ProofExecution20261113.OriginalBranchNormalBlowdownReadsItsActualOrderedCoordinates
