import KnotHolonomy.ContractRevision20261029.ActualNormalTimeLiftGeometry

/-! Every vector of the ORIGINAL physical end frame has one common
compact bound after the literal normal inverse differential. Full-cover
measurability includes the same zero-axis values. Only off-axis smoothness
and original metric orthonormality are used; no axis frame is invented. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261029.ActualNormalEndFrameBounds
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeNormalCoverLeviCivita NativeNormalCoverPullbackFields
open NativeNormalCoverTangentBasis NativeOrbifoldBaseDifferential NativeReferenceCoverEnergy
open NativeNormalCoverMetricBounds NativeNormalCoverMetricRegularity NativeNormalCoverAlmostEverywhere
open NativeProductEndSmoothOneForm NativeEndTranslation NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.ActualProductEndParallelTime
open ActualSupportedEndSuspension ActualNormalTransposeCovariantPairing ActualNormalCovariantMaximalWeak

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (s : Completion.Surface disk) (circle0 : Circle) (side : Bool)
  (anchor : physicalEndOpen S.completion side)

theorem actualNormalEndFrame_contDiffAt
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hztail : coverPoint nu (S.atlas.charts s).chart z ∈ actualPhysicalTailSet S side) (i : Fin 4) :
    ContDiffAt ℝ ∞ (fun y => actualNormalEndFrameExtension S hS s circle0 side anchor y i) z.val := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  let q := coverPoint nu (S.atlas.charts s).chart z
  have hq : q.val ∈ actualEndOpen S.completion side := by
    obtain ⟨p,ht,hp⟩ := hztail
    rw [show q = nativeProductEndPoint S.completion side p from hp.symm]
    exact ⟨(p.1.val,p.2),rfl⟩
  have hF := actualParallelEndFrame_contMDiffAt S.completion nu circle0 side anchor
    S.metricData hS.metric i q hq
  apply (actualAtlasCover_mpullback_contDiffAt S hS s q z _ hF).congr_of_eventuallyEq
  filter_upwards [(S.atlas.charts s).offAxis_open.mem_nhds z.property] with y hy
  apply (actualAtlasCoverTangent_bijective S hS s ⟨y,hy⟩).1
  rw [actualNormalEndFrameExtension,dif_pos hy,actualNormalEndFrameVector,
    actualNormalVectorPreimage_apply,actualAtlasCover_mpullback_apply S hS s q ⟨y,hy⟩]

theorem actualNormalEndFrame_metric_unit
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hztail : coverPoint nu (S.atlas.charts s).chart z ∈ actualPhysicalTailSet S side) (i : Fin 4) :
    actualCoverMetricTensor nu (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s)
      z.val (actualNormalEndFrameExtension S hS s circle0 side anchor z.val i)
        (actualNormalEndFrameExtension S hS s circle0 side anchor z.val i) = 1 := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  rw [← actualAtlasCover_metric S hS s z]
  have he : coverTangent nu (S.atlas.charts s).chart z
      (actualNormalEndFrameExtension S hS s circle0 side anchor z.val i) =
      actualParallelEndFrame S.completion nu circle0 side anchor i (coverPoint nu (S.atlas.charts s).chart z) := by
    rw [actualNormalEndFrameExtension,dif_pos z.property,actualNormalEndFrameVector,
      actualNormalVectorPreimage_apply]
  rw [he]
  obtain ⟨p,ht,hp⟩ := hztail
  rw [← hp]
  simpa using (actualParallelEndFrame_metric_germ S.completion nu circle0 side anchor S.metricData
    hS.metric p ht i i).self_of_nhds

theorem actualNormalEndFrame_compact_bound_measurable
    (U : Set (Model 4))
    (hUc : U ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (hUtail : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val ∈ U → coverPoint nu (S.atlas.charts s).chart z ∈ actualPhysicalTailSet S side)
    (P : Set (Model 4)) (hP : IsCompact P) (hPU : P ⊆ U) :
    ∃ B : ℝ, 0 < B ∧
      AEStronglyMeasurable (actualNormalEndFrameExtension S hS s circle0 side anchor) (volume.restrict P) ∧
      ∀ z ∈ P, ∀ i, ‖actualNormalEndFrameExtension S hS s circle0 side anchor z i‖ ≤ B := by
  classical
  let L := actualNormalEndFrameExtension S hS s circle0 side anchor
  let A := OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart
  have hPA : P ∩ A =ᵐ[(volume : Measure (Model 4))] P := by
    filter_upwards [actualNormalProjection_ne_zero_ae] with z hn
    apply propext
    exact ⟨fun hz => hz.1,fun hz => ⟨hz,actualOffAxisSource_mem_of_normalProjection_ne_zero
      S.completion nu (S.atlas.charts s).chart z (hUc (hPU hz)) hn⟩⟩
  have hcont : ContinuousOn L (P ∩ A) := by
    apply continuousOn_pi.mpr
    intro i z hz
    exact (actualNormalEndFrame_contDiffAt S hS s circle0 side anchor ⟨z,hz.2⟩
      (hUtail ⟨z,hz.2⟩ (hPU hz.1)) i).continuousAt.continuousWithinAt
  have hm : AEStronglyMeasurable L (volume.restrict P) := by
    have hh := hcont.aestronglyMeasurable (μ := (volume : Measure (Model 4)))
      (hP.measurableSet.inter (S.atlas.charts s).offAxis_open.measurableSet)
    rwa [Measure.restrict_congr_set hPA] at hh
  obtain ⟨c,hc,hlower⟩ := actualCoverMetricTensor_compact_lower_bound nu
    (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s) (hS.metric.2.1.2.1 s) P hP
  refine ⟨1+c⁻¹,by positivity,hm,?_⟩
  intro z hz i
  by_cases ha : z ∈ OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart
  · have hunit := actualNormalEndFrame_metric_unit S hS s circle0 side anchor ⟨z,ha⟩ (hUtail ⟨z,ha⟩ (hPU hz)) i
    have hh := (hlower z hz (L z i)).trans_eq hunit
    have hsq : ‖L z i‖^2 ≤ c⁻¹ := by
      rw [← one_div]
      apply (le_div_iff₀ hc).mpr
      simpa only [mul_comm] using hh
    nlinarith [sq_nonneg (‖L z i‖-1),inv_pos.mpr hc]
  · simp only [L,actualNormalEndFrameExtension,dif_neg ha,norm_zero]
    positivity

theorem actualNormalEndFrame_coordinate_mul_locallyL2
    (U : Set (Model 4))
    (hUc : U ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (hUtail : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val ∈ U → coverPoint nu (S.atlas.charts s).chart z ∈ actualPhysicalTailSet S side)
    (i j : Fin 4) (f : Model 4 → ℝ) (hf : LocallyL2 U f) :
    LocallyL2 U (fun z => actualNormalEndFrameExtension S hS s circle0 side anchor z i j*f z) := by
  intro P hP hPU
  obtain ⟨B,hB,hm,hbound⟩ := actualNormalEndFrame_compact_bound_measurable S hS s circle0 side anchor U hUc hUtail P hP hPU
  have hcoord : AEStronglyMeasurable (fun z => actualNormalEndFrameExtension S hS s circle0 side anchor z i j)
      (volume.restrict P) :=
    (by fun_prop : Continuous (fun L : Fin 4 → Model 4 => L i j)).comp_aestronglyMeasurable hm
  apply ((hf P hP hPU).norm.const_mul B).mono'
    (hcoord.mul (hf P hP hPU).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem hP.measurableSet] with z hz
  simp only [Pi.mul_apply,norm_mul]
  exact mul_le_mul_of_nonneg_right ((PiLp.norm_apply_le _ j).trans (hbound z hz i)) (norm_nonneg _)

#print axioms actualNormalEndFrame_contDiffAt
#print axioms actualNormalEndFrame_metric_unit
#print axioms actualNormalEndFrame_compact_bound_measurable
#print axioms actualNormalEndFrame_coordinate_mul_locallyL2
end KnotHolonomy.ContractRevision20261029.ActualNormalEndFrameBounds
end
