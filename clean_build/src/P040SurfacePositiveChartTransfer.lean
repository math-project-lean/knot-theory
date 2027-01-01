import P040NE02ActualGraphClasses
import P040DG11RelativeProductClass
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option maxRecDepth 6000
open Set Function Filter CategoryTheory Manifold DifferentialGeometry.Topology
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040CT08
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open TE09 PD04 PD05 PD06 P040DG11 DG01 DG01.RationalCap
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (V 2) Y]
  [IsManifold (𝓡 2) ∞ Y] [T2Space Y]

/-- The canonical PD06 positive chart is a genuine smooth TE09 base chart. -/
def canonicalPositiveSmoothChart (O : SmoothOrientation (n:=2) Y) (p : Y) :
    SmoothBaseChart Y :=
  (SmoothBaseChart.canonical p).postcompose (surfacePointCorrection O p)

theorem canonicalPositiveSmoothChart_volume (O : SmoothOrientation (n:=2) Y) (p : Y) :
    0 < (canonicalPositiveSmoothChart O p).volume O p := by
  let a := SmoothBaseChart.canonical p
  let R := surfacePointCorrection O p
  have hp : p ∈ a.val.source := mem_chart_source _ _
  have coeff : a.volume O p = GC11.physicalSurfaceChartCoefficient O p p := by
    have h := SmoothBaseChart.canonical_volume p O ((chartAt (V 2) p).map_source hp)
    change a.volume O (a.val.symm (a.val p)) = GC11.physicalSurfaceChartCoefficient O p p at h
    rw [a.val.left_inv hp] at h
    exact h
  have vol : (canonicalPositiveSmoothChart O p).volume O p =
      R.symm.toContinuousLinearMap.det * a.volume O p := by
    change (a.postcompose R).volume O p = _
    unfold SmoothBaseChart.volume
    rw [a.postcompose_tangentFrame R hp]
    have h := P018.TE09.plane_topform_linear_change (a.volumeForm O p) R.symm.toContinuousLinearMap
    simpa only [SmoothBaseChart.volumeForm,ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousLinearEquiv.symm_trans_apply,Function.comp_def] using! h
  have hi : R.symm.toContinuousLinearMap.comp R.toContinuousLinearMap =
      ContinuousLinearMap.id ℝ (V 2) := by
    apply ContinuousLinearMap.ext
    intro v
    exact R.symm_apply_apply v
  have det : R.symm.toContinuousLinearMap.det * R.toContinuousLinearMap.det = 1 := by
    have h := congrArg ContinuousLinearMap.det hi
    change LinearMap.det (R.symm.toLinearMap.comp R.toLinearMap) =
      LinearMap.det (LinearMap.id : V 2 →ₗ[ℝ] V 2) at h
    rw [LinearMap.det_comp,LinearMap.det_id] at h
    exact h
  have ne : R.symm.toContinuousLinearMap.det ≠ 0 := by
    intro h
    rw [h,zero_mul] at det
    exact zero_ne_one det
  have pos := mul_pos (surfacePointCorrection_pos O p) (sq_pos_of_ne_zero ne)
  have algebra : (R.toContinuousLinearMap.det * GC11.physicalSurfaceChartCoefficient O p p) *
      R.symm.toContinuousLinearMap.det ^ 2 =
      R.symm.toContinuousLinearMap.det * GC11.physicalSurfaceChartCoefficient O p p := by
    linear_combination (GC11.physicalSurfaceChartCoefficient O p p * R.symm.toContinuousLinearMap.det) * det
  rw [vol,coeff]
  exact lt_of_lt_of_eq pos algebra

/-- Positivity at the actual point suffices for the local physical
normalizer; no global positivity extension or substitute chart is assumed. -/
theorem positive_smooth_chart_overlap
    (O : SmoothOrientation (n:=2) Y) (a b : SmoothBaseChart Y) (p : Y)
    (ha : p ∈ a.val.source) (hb : p ∈ b.val.source)
    (pa : 0 < a.volume O p) (pb : 0 < b.volume O p) :
    DifferentiableAt ℝ (actualRelativeChartOverlap a.val b.val) (a.val p) ∧
      0 < (fderiv ℝ (actualRelativeChartOverlap a.val b.val) (a.val p)).det := by
  have overlap : a.val p ∈ a.overlap b :=
    ⟨a.val.map_source ha,by change a.val.symm (a.val p) ∈ b.val.source; rwa [a.val.left_inv ha]⟩
  have smooth := (a.coordinateChange_smooth b).contDiffAt ((a.overlap_open b).mem_nhds overlap)
  have h := a.volume_change b O p
  rw [b.tangent_change_eq a hb ha] at h
  exact ⟨smooth.differentiableAt (by simp),
    (mul_pos_iff_of_pos_right pb).mp (h ▸ pa)⟩

theorem chartPointClass_positive_overlap
    (e f : OpenPartialHomeomorph Y (V 2)) (p : Y)
    (he : p ∈ e.source) (hf : p ∈ f.source)
    (hd : DifferentiableAt ℝ (actualRelativeChartOverlap e f) (e p))
    (positive : 0 < (fderiv ℝ (actualRelativeChartOverlap e f) (e p)).det)
    (μ : integralLocalHomology 2 (0:V 2)) :
    chartPointClass 2 e p he μ =
      chartPointClass 2 f p hf μ := by
  have same : actualPhysicalChartNormalizingIso 2 e p he =
      actualPhysicalChartNormalizingIso 2 f p hf := by
    apply Iso.ext
    apply ModuleCat.hom_ext
    rw [actualPhysicalChartNormalizingIso_hom,actualPhysicalChartNormalizingIso_hom]
    exact physicalChartToZero_positive_overlap e f p he hf hd positive 1 (by simp [V])
  exact congrArg (fun I : integralLocalHomology 2 p ≅ integralLocalHomology 2 (0:V 2) =>
    (integerToRationalRelativeH ({p}ᶜ) 2).hom (I.inv.hom μ)) same

theorem positive_smooth_chart_point_class
    (O : SmoothOrientation (n:=2) Y) (a : SmoothBaseChart Y) (p : Y)
    (ha : p ∈ a.val.source) (positive : 0 < a.volume O p) :
    chartPointClass 2 a.val p ha PD04.literalPlaneTwo =
      chartPointClass 2 (surfacePointChart O p) p (surfacePointChart_source O p) PD04.literalPlaneTwo := by
  let b := canonicalPositiveSmoothChart O p
  have hb : p ∈ b.val.source := surfacePointChart_source O p
  have overlap := positive_smooth_chart_overlap O a b p ha hb positive
    (canonicalPositiveSmoothChart_volume O p)
  exact chartPointClass_positive_overlap a.val b.val p ha hb overlap.1 overlap.2 PD04.literalPlaneTwo

#print axioms canonicalPositiveSmoothChart_volume
#print axioms positive_smooth_chart_overlap
#print axioms positive_smooth_chart_point_class
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040CT08
