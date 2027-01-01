import KnotHolonomy.ContractRevision20261029.ActualBoundarySuspensionNormalTimeIntegral

/-! The actual variable normal lift of the original outward-time field.
Off-axis smoothness, the literal parallel equation and unit length are
derived from the original metric/end geometry. No frozen time vector,
axis smoothness, or auxiliary parallel-field premise is introduced. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualNormalTimeLiftGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeNormalCoverLeviCivita NativeNormalCoverPullbackFields
open NativeNormalCoverTangentBasis NativeGlobalTangentValues NativeOrbifoldBaseDifferential
open NativeReferenceCoverEnergy NativeModelCovariantTensor PositiveWeightSupply
open NativeNormalCoverMetricRegularity
open NativeProductEndSmoothOneForm NativeEndTranslation NativeEndParameterGeometry
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.ActualProductEndParallelTime
open ActualSupportedEndSuspension ActualNormalTransposeCovariantPairing ActualNormalCovariantMaximalWeak

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (s : Completion.Surface disk) (z0 : Circle) (side : Bool)
  (anchor : physicalEndOpen S.completion side)

/-- The actual inverse differential and the existing genuine manifold
pullback field are the identical time vector at every off-axis point. -/
theorem actualNormalTimeLift_eq_mpullback
    (q0 : ASDGeometry.Complement S.completion)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    actualNormalEndFrameExtension S hS s z0 side anchor z.val 0 =
      _root_.VectorField.mpullback (𝓡 4) (𝓡 4)
        (coverBaseExtension S.bundle (S.atlas.charts s) q0)
        (actualParallelEndFrame S.completion nu z0 side anchor 0) z.val := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  apply (actualAtlasCoverTangent_bijective S hS s z).1
  rw [actualNormalEndFrameExtension,dif_pos z.property,actualNormalEndFrameVector,
    actualNormalVectorPreimage_apply,actualAtlasCover_mpullback_apply S hS s q0 z]

theorem actualNormalTimeLift_germ_mpullback
    (q0 : ASDGeometry.Complement S.completion)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    (fun y => actualNormalEndFrameExtension S hS s z0 side anchor y 0) =ᶠ[𝓝 z.val]
      _root_.VectorField.mpullback (𝓡 4) (𝓡 4)
        (coverBaseExtension S.bundle (S.atlas.charts s) q0)
        (actualParallelEndFrame S.completion nu z0 side anchor 0) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  filter_upwards [(S.atlas.charts s).offAxis_open.mem_nhds z.property] with y hy
  exact actualNormalTimeLift_eq_mpullback S hS s z0 side anchor q0 ⟨y,hy⟩

theorem actualNormalTimeLift_contDiffAt
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hztail : coverPoint nu (S.atlas.charts s).chart z ∈ actualPhysicalTailSet S side) :
    ContDiffAt ℝ ∞ (fun y => actualNormalEndFrameExtension S hS s z0 side anchor y 0) z.val := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  let q := coverPoint nu (S.atlas.charts s).chart z
  have hq : q.val ∈ actualEndOpen S.completion side := by
    obtain ⟨p,ht,hp⟩ := hztail
    rw [show q = nativeProductEndPoint S.completion side p from hp.symm]
    exact ⟨(p.1.val,p.2),rfl⟩
  have hT := actualParallelEndFrame_contMDiffAt S.completion nu z0 side anchor
    S.metricData hS.metric 0 q hq
  exact (actualAtlasCover_mpullback_contDiffAt S hS s q z _ hT).congr_of_eventuallyEq
    (actualNormalTimeLift_germ_mpullback S hS s z0 side anchor q z)

/-- Parallelness in every actual normal direction, with the actual
variable field retained. The physical direction is realized internally. -/
theorem actualNormalTimeLift_parallel
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hztail : coverPoint nu (S.atlas.charts s).chart z ∈ actualPhysicalTailSet S side)
    (v : Model 4) :
    fderiv ℝ (fun y => actualNormalEndFrameExtension S hS s z0 side anchor y 0) z.val v +
      nativeChartChristoffelVector (actualAtlasCoverSmoothMetric S hS s) (0 : Model 4) z.val v
        (actualNormalEndFrameExtension S hS s z0 side anchor z.val 0) = 0 := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  let q := coverPoint nu (S.atlas.charts s).chart z
  let f := coverBaseExtension S.bundle (S.atlas.charts s) q
  let time := actualParallelEndFrame S.completion nu z0 side anchor 0
  let X := fun y => actualNormalEndFrameExtension S hS s z0 side anchor y 0
  have hq : q.val ∈ actualEndOpen S.completion side := by
    obtain ⟨p,ht,hp⟩ := hztail
    rw [show q = nativeProductEndPoint S.completion side p from hp.symm]
    exact ⟨(p.1.val,p.2),rfl⟩
  have ht := actualParallelEndFrame_contMDiffAt S.completion nu z0 side anchor
    S.metricData hS.metric 0 q hq
  obtain ⟨Z,hZ,hZv⟩ := exists_globalSmoothTangentValues q
    (fun _ : Fin 1 => coverTangent nu (S.atlas.charts s).chart z v)
  let Y := Z 0
  have hYv : _root_.VectorField.mpullback (𝓡 4) (𝓡 4) f Y z.val = v :=
    actualAtlasCover_mpullback_eq_of_value S hS s q z v Y (hZv 0)
  have hpar : leviCivitaFormula S.metricData.metric time Y q = 0 := by
    obtain ⟨p,hpt,hpq⟩ := hztail
    rw [show q = nativeProductEndPoint S.completion side p from hpq.symm]
    exact actualOutwardTime_parallel S.completion nu z0 side anchor S.metricData hS.metric p hpt Y
  have hnat := actualAtlasCover_mpullback_leviCivita S hS s q z Y time (hZ 0 q) ht
  have hzero : leviCivitaFormula (actualAtlasCoverSmoothMetric S hS s)
      (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) f time)
      (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) f Y) z.val = 0 := by
    apply (actualAtlasCoverTangent_bijective S hS s z).1
    rw [map_zero]
    exact hnat.trans hpar
  have hLC : leviCivitaFormula (actualAtlasCoverSmoothMetric S hS s) X (fun _ => v) z.val = 0 := by
    have hg := actualNormalTimeLift_germ_mpullback S hS s z0 side anchor q z
    have he := nativeLeviCivita_germ_congr (actualAtlasCoverSmoothMetric S hS s)
      X (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) f time)
      (fun _ => v) (fun _ => v) z.val hg Filter.EventuallyEq.rfl
    exact he.trans ((actualLC_direction_point_congr (actualAtlasCoverSmoothMetric S hS s)
      (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) f time)
      (fun _ => v) (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) f Y) z.val hYv.symm).trans hzero)
  exact (actualModel_leviCivita (actualAtlasCoverSmoothMetric S hS s) z.val X (fun _ => v)).symm.trans hLC

/-- Exact normal coordinate equation used for weak extension across the
null axis; smoothness is only asserted at the actual off-axis point. -/
theorem actualNormalTimeLift_coordinate_parallel
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hztail : coverPoint nu (S.atlas.charts s).chart z ∈ actualPhysicalTailSet S side)
    (a j : Fin 4) :
    fderiv ℝ (fun y => actualNormalEndFrameExtension S hS s z0 side anchor y 0 j) z.val
      (EuclideanSpace.basisFun (Fin 4) ℝ a) =
      -(∑ k : Fin 4, christoffel (actualAtlasCoverSmoothMetric S hS s) (0 : Model 4) z.val j a k *
        actualNormalEndFrameExtension S hS s z0 side anchor z.val 0 k) := by
  let X := fun y => actualNormalEndFrameExtension S hS s z0 side anchor y 0
  have hX := (actualNormalTimeLift_contDiffAt S hS s z0 side anchor z hztail).differentiableAt (by simp)
  have hd := (PiLp.proj 2 (fun _ : Fin 4 => ℝ) j).hasFDerivAt.comp z.val hX.hasFDerivAt
  have hpar := congrArg (fun w : Model 4 => w j)
    (actualNormalTimeLift_parallel S hS s z0 side anchor z hztail (EuclideanSpace.basisFun (Fin 4) ℝ a))
  have he : fderiv ℝ (fun y => X y j) z.val (EuclideanSpace.basisFun (Fin 4) ℝ a) =
      (fderiv ℝ X z.val (EuclideanSpace.basisFun (Fin 4) ℝ a)) j := by
    change fderiv ℝ ((PiLp.proj 2 (fun _ : Fin 4 => ℝ) j : Model 4 →L[ℝ] ℝ) ∘ X) z.val
      (EuclideanSpace.basisFun (Fin 4) ℝ a) = _
    rw [hd.fderiv]
    rfl
  rw [he]
  simpa [X,nativeChartChristoffelVector,EuclideanSpace.basisFun_apply,add_eq_zero_iff_eq_neg] using hpar

theorem actualNormalTimeLift_metric_unit
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hztail : coverPoint nu (S.atlas.charts s).chart z ∈ actualPhysicalTailSet S side) :
    (actualAtlasCoverSmoothMetric S hS s).tensor z.val
      (actualNormalEndFrameExtension S hS s z0 side anchor z.val 0)
      (actualNormalEndFrameExtension S hS s z0 side anchor z.val 0) = 1 := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  change actualCoverMetricTensor nu (S.metricData.surfaceMetrics s)
    (S.metricData.normalConnections s) z.val _ _ = 1
  rw [← actualAtlasCover_metric S hS s z]
  have he : coverTangent nu (S.atlas.charts s).chart z
      (actualNormalEndFrameExtension S hS s z0 side anchor z.val 0) =
      actualParallelEndFrame S.completion nu z0 side anchor 0 (coverPoint nu (S.atlas.charts s).chart z) := by
    rw [actualNormalEndFrameExtension,dif_pos z.property,actualNormalEndFrameVector,
      actualNormalVectorPreimage_apply]
  rw [he]
  obtain ⟨p,ht,hp⟩ := hztail
  rw [← hp]
  simpa using (actualParallelEndFrame_metric_germ S.completion nu z0 side anchor S.metricData
    hS.metric p ht 0 0).self_of_nhds

#print axioms actualNormalTimeLift_contDiffAt
#print axioms actualNormalTimeLift_parallel
#print axioms actualNormalTimeLift_coordinate_parallel
#print axioms actualNormalTimeLift_metric_unit
end KnotHolonomy.ContractRevision20261029.ActualNormalTimeLiftGeometry
end
