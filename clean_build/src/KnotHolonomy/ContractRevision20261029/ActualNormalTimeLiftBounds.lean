import KnotHolonomy.ContractRevision20261029.ActualNormalTimeLiftGeometry

/-! The SAME variable physical time lift has bounded normal coefficients
on compact full-cover patches. Its zero-axis representative has genuine
L2 weak partials -Gamma X, supplied by original unit length, metric bounds,
off-axis parallelness and the already proved codimension-two removal.
No smoothness of X on the axis or new parallel-field premise is assumed. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261029.ActualNormalTimeLiftBounds
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeNormalCoverLeviCivita NativeNormalCoverMetricBounds
open NativeNormalCoverAlmostEverywhere NativeSmoothNormalCoverMetric NativeNormalCoverMetricRegularity
open NativeEndParameterGeometry
open ActualSupportedEndSuspension ActualNormalCovariantMaximalWeak ActualNormalTimeLiftGeometry
open ActualOffAxisFluxDistribution

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (s : Completion.Surface disk) (circle0 : Circle) (side : Bool)
  (anchor : physicalEndOpen S.completion side)

theorem actualNormalTimeLift_compact_norm_bound (P : Set (Model 4)) (hP : IsCompact P) :
    ∃ B : ℝ, 0 < B ∧ ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val ∈ P → coverPoint nu (S.atlas.charts s).chart z ∈ actualPhysicalTailSet S side →
      ‖actualNormalEndFrameExtension S hS s circle0 side anchor z.val 0‖ ≤ B := by
  obtain ⟨c,hc,hlower⟩ := actualCoverMetricTensor_compact_lower_bound nu
    (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s) (hS.metric.2.1.2.1 s) P hP
  refine ⟨1+c⁻¹,by positivity,?_⟩
  intro z hz ht
  have hunit := actualNormalTimeLift_metric_unit S hS s circle0 side anchor z ht
  change actualCoverMetricTensor nu (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s)
    z.val _ _ = 1 at hunit
  have hh := (hlower z.val hz (actualNormalEndFrameExtension S hS s circle0 side anchor z.val 0)).trans_eq hunit
  have hsq : ‖actualNormalEndFrameExtension S hS s circle0 side anchor z.val 0‖^2 ≤ c⁻¹ := by
    rw [← one_div]
    apply (le_div_iff₀ hc).mpr
    simpa only [mul_comm] using hh
  nlinarith [sq_nonneg (‖actualNormalEndFrameExtension S hS s circle0 side anchor z.val 0‖-1),inv_pos.mpr hc]

theorem actualNormalTimeLift_compact_memLp
    (U : Set (Model 4))
    (hUc : U ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (hUtail : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val ∈ U → coverPoint nu (S.atlas.charts s).chart z ∈ actualPhysicalTailSet S side)
    (P : Set (Model 4)) (hP : IsCompact P) (hPU : P ⊆ U) :
    MemLp (fun z => actualNormalEndFrameExtension S hS s circle0 side anchor z 0) 2 (volume.restrict P) := by
  classical
  let X := fun z => actualNormalEndFrameExtension S hS s circle0 side anchor z 0
  let A := OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart
  have hPA : P ∩ A =ᵐ[(volume : Measure (Model 4))] P := by
    filter_upwards [actualNormalProjection_ne_zero_ae] with z hn
    apply propext
    constructor
    · exact fun hz => hz.1
    · intro hz
      exact ⟨hz,actualOffAxisSource_mem_of_normalProjection_ne_zero S.completion nu
        (S.atlas.charts s).chart z (hUc (hPU hz)) hn⟩
  have hcont : ContinuousOn X (P ∩ A) := by
    intro z hz
    exact (actualNormalTimeLift_contDiffAt S hS s circle0 side anchor ⟨z,hz.2⟩
      (hUtail ⟨z,hz.2⟩ (hPU hz.1))).continuousAt.continuousWithinAt
  have hm : AEStronglyMeasurable X (volume.restrict P) := by
    have hh := hcont.aestronglyMeasurable (μ := (volume : Measure (Model 4)))
      (hP.measurableSet.inter (S.atlas.charts s).offAxis_open.measurableSet)
    rwa [Measure.restrict_congr_set hPA] at hh
  obtain ⟨B,hB,hbound⟩ := actualNormalTimeLift_compact_norm_bound S hS s circle0 side anchor P hP
  letI : IsFiniteMeasure ((volume : Measure (Model 4)).restrict P) :=
    isFiniteMeasure_restrict.mpr hP.measure_lt_top.ne
  apply MemLp.of_bound hm B
  filter_upwards [ae_restrict_mem hP.measurableSet] with z hz
  by_cases ha : z ∈ A
  · exact hbound ⟨z,ha⟩ hz (hUtail ⟨z,ha⟩ (hPU hz))
  · have ha' : z ∉ OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart := ha
    simpa only [X,actualNormalEndFrameExtension,dif_neg ha',norm_zero] using hB.le

theorem actualNormalTimeLift_coordinate_locallyL2
    (U : Set (Model 4))
    (hUc : U ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (hUtail : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val ∈ U → coverPoint nu (S.atlas.charts s).chart z ∈ actualPhysicalTailSet S side)
    (j : Fin 4) : LocallyL2 U (fun z => actualNormalEndFrameExtension S hS s circle0 side anchor z 0 j) := by
  intro P hP hPU
  exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℝ) j).comp_memLp'
    (actualNormalTimeLift_compact_memLp S hS s circle0 side anchor U hUc hUtail P hP hPU)

def actualNormalTimeWeakPartial (a j : Fin 4) (z : Model 4) : ℝ :=
  -(∑ k : Fin 4, christoffel (actualAtlasCoverSmoothMetric S hS s) (0 : Model 4) z j a k *
    actualNormalEndFrameExtension S hS s circle0 side anchor z 0 k)

theorem actualNormalTimeWeakPartial_locallyL2
    (U : Set (Model 4))
    (hUc : U ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (hUtail : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val ∈ U → coverPoint nu (S.atlas.charts s).chart z ∈ actualPhysicalTailSet S side)
    (a j : Fin 4) : LocallyL2 U (actualNormalTimeWeakPartial S hS s circle0 side anchor a j) := by
  have hΓ (k : Fin 4) : ContinuousOn
      (fun z => christoffel (actualAtlasCoverSmoothMetric S hS s) (0 : Model 4) z j a k) U := by
    have hh : ContDiffOn ℝ ∞
        (fun z => christoffel (actualAtlasCoverSmoothMetric S hS s) (0 : Model 4) z j a k) univ := by
      simpa only [extChartAt_model_space_eq_id,PartialEquiv.refl_target] using
        nativeChristoffel_contDiffOn (actualAtlasCoverSmoothMetric S hS s) (0 : Model 4) j a k
    exact hh.continuousOn.mono (subset_univ U)
  intro P hP hPU
  apply MemLp.neg
  apply memLp_finsetSum
  intro k _
  simpa only [mul_comm] using nativeLocallyL2_mul_continuousOn U
    (fun z => actualNormalEndFrameExtension S hS s circle0 side anchor z 0 k)
    (fun z => christoffel (actualAtlasCoverSmoothMetric S hS s) (0 : Model 4) z j a k)
    (actualNormalTimeLift_coordinate_locallyL2 S hS s circle0 side anchor U hUc hUtail k)
    (hΓ k) P hP hPU

/-- The original zero-axis time lift has genuine weak ordinary partials
on the FULL cover patch. No axis smoothness is presumed. -/
theorem actualNormalTimeLift_weak_partial
    (U : Set (Model 4)) (hU : IsOpen U)
    (hUc : U ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (hUtail : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val ∈ U → coverPoint nu (S.atlas.charts s).chart z ∈ actualPhysicalTailSet S side)
    (a j : Fin 4) (test : Model 4 → ℝ) (ht : ContDiff ℝ ∞ test)
    (hc : HasCompactSupport test) (hs : tsupport test ⊆ U) :
    (∫ z, actualNormalTimeWeakPartial S hS s circle0 side anchor a j z*test z) =
      -(∫ z, actualNormalEndFrameExtension S hS s circle0 side anchor z 0 j*
        fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ a)) := by
  let X := fun z => actualNormalEndFrameExtension S hS s circle0 side anchor z 0 j
  let A := OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart
  have hXO : ContDiffOn ℝ ∞ X (U ∩ A) := by
    intro z hz
    have hh := actualNormalTimeLift_contDiffAt S hS s circle0 side anchor ⟨z,hz.2⟩ (hUtail ⟨z,hz.2⟩ hz.1)
    exact ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℝ) j).contDiff.comp_contDiffAt z hh).contDiffWithinAt
  have hweak (psi : Model 4 → ℝ) (hp : ContDiff ℝ ∞ psi) (hpc : HasCompactSupport psi)
      (hps : tsupport psi ⊆ U ∩ {z | ASDGeometry.normalProjection z ≠ 0}) :
      (∫ z, actualNormalTimeWeakPartial S hS s circle0 side anchor a j z*psi z) =
        -(∫ z, X z*fderiv ℝ psi z (EuclideanSpace.basisFun (Fin 4) ℝ a)) := by
    have hpsA : tsupport psi ⊆ U ∩ A := by
      intro z hz
      exact ⟨(hps hz).1,actualOffAxisSource_mem_of_normalProjection_ne_zero S.completion nu
        (S.atlas.charts s).chart z (hUc (hps hz).1) (hps hz).2⟩
    have he : (fun z => actualNormalTimeWeakPartial S hS s circle0 side anchor a j z*psi z) =
        (fun z => fderiv ℝ X z (EuclideanSpace.basisFun (Fin 4) ℝ a)*psi z) := by
      funext z
      by_cases hz : z ∈ tsupport psi
      · have hzA := hpsA hz
        rw [actualNormalTimeLift_coordinate_parallel S hS s circle0 side anchor ⟨z,hzA.2⟩
          (hUtail ⟨z,hzA.2⟩ hzA.1) a j]
        rfl
      · simp only [image_eq_zero_of_notMem_tsupport hz,mul_zero]
    rw [he]
    exact nativeLocalSmooth_partial_test_identity (U ∩ A) (hU.inter (S.atlas.charts s).offAxis_open)
      X hXO (EuclideanSpace.basisFun (Fin 4) ℝ a) psi hp hpc hpsA
  have hh := actualOffAxisFlux_full_test (ι := Unit) U (fun _ => X)
    (actualNormalTimeWeakPartial S hS s circle0 side anchor a j)
    (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ a)
    (fun _ => actualNormalTimeLift_coordinate_locallyL2 S hS s circle0 side anchor U hUc hUtail j)
    (actualNormalTimeWeakPartial_locallyL2 S hS s circle0 side anchor U hUc hUtail a j)
    (fun psi hp hpc hps => by simpa using hweak psi hp hpc hps) test ht hc hs
  simpa only [Fintype.sum_unique] using hh

#print axioms actualNormalTimeLift_compact_norm_bound
#print axioms actualNormalTimeLift_compact_memLp
#print axioms actualNormalTimeWeakPartial_locallyL2
#print axioms actualNormalTimeLift_weak_partial
end KnotHolonomy.ContractRevision20261029.ActualNormalTimeLiftBounds
end
