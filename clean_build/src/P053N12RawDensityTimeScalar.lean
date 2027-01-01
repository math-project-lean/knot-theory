import P053N12RawDensityAxisSmooth

/-! The original attached-time scalar on original full uniformizers. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
open Set Function Filter MeasureTheory Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P036OriginalTargetDensity
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261020.NativeOrbifoldBaseDifferential
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverAlmostEverywhere
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverScalarGradient
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverMetricRegularity
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverLeviCivita
open KnotHolonomy.ContractRevision20261020.NativeReferenceCoverEnergy
open KnotHolonomy.ContractRevision20261020.NativeEndParameterGeometry
open KnotHolonomy.ContractRevision20261020.NativeProductEndSmoothOneForm
open KnotHolonomy.ContractRevision20261021.ActualProductEndTimeField
open KnotHolonomy.ContractRevision20261021.ActualProductEndParallelTime
open KnotHolonomy.ContractRevision20261029.ActualNormalTransposeCovariantPairing
open KnotHolonomy.ContractRevision20261029.ActualNormalCovariantMaximalWeak
open KnotHolonomy.ContractRevision20261029.ActualNormalTimeLiftGeometry
open KnotHolonomy.ContractRevision20261029.ActualSupportedEndSuspension

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

def actualNativeAttachedTime (s : Completion.Surface d) (z : Model 4) : ℝ :=
  actualAttachedTime d (ASDGeometry.uniformizingMap S.completion nu (S.atlas.charts s).chart z)

theorem actualNativeAttachedTime_continuous (s : Completion.Surface d) :
    ContinuousOn (actualNativeAttachedTime S s)
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) := by
  apply (actualAttachedTime_continuous d).comp_continuousOn
  exact (S.atlas.charts s).chart.chart.continuousOn.comp
    (ASDGeometry.normalUniformizingCoordinates_continuous nu).continuousOn (fun z hz => hz)

private theorem actualNativeAttachedTime_eq_base_near
    (s : Completion.Surface d) (q0 : ASDGeometry.Complement S.completion)
    (z : ASDAdjoint.OffAxisSource nu (S.atlas.charts s).chart) :
    actualNativeAttachedTime S s =ᶠ[𝓝 z.val]
      (actualComplementTime S.completion ∘ coverBaseExtension S.bundle (S.atlas.charts s) q0) := by
  filter_upwards [(S.atlas.charts s).offAxis_open.mem_nhds z.property] with w hw
  change actualAttachedTime d (ASDGeometry.uniformizingMap S.completion nu (S.atlas.charts s).chart w) =
    actualComplementTime S.completion (coverBaseExtension S.bundle (S.atlas.charts s) q0 w)
  rw [coverBaseExtension_apply S.bundle (S.atlas.charts s) q0 ⟨w,hw⟩]
  rfl

private theorem actualTime_positive_of_tail (side : Bool)
    (q : ASDGeometry.Complement S.completion) (hq : q ∈ actualPhysicalTailSet S side) :
    0 < actualComplementTime S.completion q := by
  obtain ⟨p,hp,rfl⟩ := hq
  change 1 < p.2.val at hp
  have ht := actualComplementTime_endPoint S.completion side
    (⟨p.1.val,p.2⟩) (nativeProductEndPoint S.completion side p).property
  change actualComplementTime S.completion (nativeProductEndPoint S.completion side p) = p.2.val at ht
  rw [ht]
  linarith

theorem actualNativeAttachedTime_contDiffAt_offaxis
    (s : Completion.Surface d) (side : Bool)
    (z : ASDAdjoint.OffAxisSource nu (S.atlas.charts s).chart)
    (hz : ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z ∈ actualPhysicalTailSet S side) :
    ContDiffAt ℝ ∞ (actualNativeAttachedTime S s) z.val := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let q := ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z
  have htime := actualComplementTime_contMDiffAt S.completion (actualTime_positive_of_tail S side q hz)
  have hcover := coverBaseExtension_contMDiffAt S.bundle (S.atlas.charts s) q z
  have hcomp : ContDiffAt ℝ ∞
      (actualComplementTime S.completion ∘ coverBaseExtension S.bundle (S.atlas.charts s) q) z.val := by
    apply contMDiffAt_iff_contDiffAt.mp
    apply ContMDiffAt.comp z.val _ hcover
    rw [coverBaseExtension_apply S.bundle (S.atlas.charts s) q z]
    exact htime
  exact hcomp.congr_of_eventuallyEq (actualNativeAttachedTime_eq_base_near S s q z)

variable (hS : S.GeometryConditions)

/-- The true normal differential of the original time is the metric dual
of the same original parallel time vector. -/
theorem actualNativeAttachedTime_differential_offaxis
    (s : Completion.Surface d) (circle0 : Circle) (side : Bool)
    (anchor : ↥(physicalEndOpen S.completion side))
    (z : ASDAdjoint.OffAxisSource nu (S.atlas.charts s).chart)
    (hz : ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z ∈ actualPhysicalTailSet S side)
    (v : Model 4) :
    actualCoverMetricTensor nu (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s)
        z.val (actualNormalEndFrameExtension S hS s circle0 side anchor z.val 0) v =
      fderiv ℝ (actualNativeAttachedTime S s) z.val v := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let q := ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z
  have htime := actualComplementTime_contMDiffAt S.completion (actualTime_positive_of_tail S side q hz)
  have he : ASDAdjoint.coverTangent nu (S.atlas.charts s).chart z
      (actualNormalEndFrameExtension S hS s circle0 side anchor z.val 0) =
      actualOutwardTimeField S.completion side anchor q := by
    simp only [actualNormalEndFrameExtension, dif_pos z.property, actualNormalEndFrameVector]
    rw [actualNormalVectorPreimage_apply]
    rfl
  calc
    _ = S.metricData.metric.tensor q
        (ASDAdjoint.coverTangent nu (S.atlas.charts s).chart z
          (actualNormalEndFrameExtension S hS s circle0 side anchor z.val 0))
        (ASDAdjoint.coverTangent nu (S.atlas.charts s).chart z v) :=
      (actualAtlasCover_metric S hS s z _ v).symm
    _ = S.metricData.metric.tensor q (actualOutwardTimeField S.completion side anchor q)
        (ASDAdjoint.coverTangent nu (S.atlas.charts s).chart z v) := by rw [he]
    _ = (mfderiv (modelWithCornersSelf ℝ (Model 4)) (modelWithCornersSelf ℝ ℝ)
        (actualComplementTime S.completion) q)
        (ASDAdjoint.coverTangent nu (S.atlas.charts s).chart z v) := by
      obtain ⟨p,hp,hpq⟩ := hz
      have hdual := actualOutwardTime_dual_attachedTime S.completion S.metricData hS.metric
        side anchor p hp (ASDAdjoint.coverTangent nu (S.atlas.charts s).chart z v)
      change nativeProductEndPoint S.completion side p = q at hpq
      rw [hpq] at hdual
      exact hdual
    _ = fderiv ℝ
        (actualComplementTime S.completion ∘ coverBaseExtension S.bundle (S.atlas.charts s) q) z.val v :=
      (actualCover_scalar_fderiv S.bundle (S.atlas.charts s) q
        (actualComplementTime S.completion) z v (htime.mdifferentiableAt (by simp))).symm
    _ = _ := congrArg (fun L : Model 4 →L[ℝ] ℝ => L v)
      ((actualNativeAttachedTime_eq_base_near S s q z).fderiv_eq (𝕜 := ℝ)).symm

/-- A smooth full-cover representative agrees pointwise with the original
physical time vector on every actual off-axis point. -/
theorem actualNormalTimeLift_smooth_rep_offaxis
    (s : Completion.Surface d) (circle0 : Circle) (side : Bool)
    (anchor : ↥(physicalEndOpen S.completion side))
    (U : Set (Model 4)) (hU : IsOpen U)
    (hUtail : ∀ z : ASDAdjoint.OffAxisSource nu (S.atlas.charts s).chart,
      z.val ∈ U → ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z ∈ actualPhysicalTailSet S side)
    (X : Model 4 → Model 4) (hX : ContDiffOn ℝ ∞ X U)
    (hae : (fun z => actualNormalEndFrameExtension S hS s circle0 side anchor z 0)
      =ᵐ[volume.restrict U] X)
    (z : ASDAdjoint.OffAxisSource nu (S.atlas.charts s).chart) (hz : z.val ∈ U) :
    X z.val = actualNormalEndFrameExtension S hS s circle0 side anchor z.val 0 := by
  let W := U ∩ ASDAdjoint.OffAxisSource nu (S.atlas.charts s).chart
  have hW : IsOpen W := hU.inter (S.atlas.charts s).offAxis_open
  have hEq : (fun z => actualNormalEndFrameExtension S hS s circle0 side anchor z 0)
      =ᵐ[volume.restrict W] X := ae_restrict_of_ae_restrict_of_subset inter_subset_left hae
  have hcont : ContinuousOn (fun z => actualNormalEndFrameExtension S hS s circle0 side anchor z 0) W := by
    intro y hy
    exact (actualNormalTimeLift_contDiffAt S hS s circle0 side anchor ⟨y,hy.2⟩
      (hUtail ⟨y,hy.2⟩ hy.1)).continuousAt.continuousWithinAt
  exact (Measure.eqOn_open_of_ae_eq hEq hW hcont (hX.continuousOn.mono inter_subset_left)
    ⟨hz,z.property⟩).symm


include hS in
/-- The literal original attached time is smooth on every full native
tail patch, including its normal axis. This is derived from the actual
parallel vector equation and actual metric duality; ordinary ambient
smoothness alone is never substituted for full-axis smoothness. -/
theorem actualNativeAttachedTime_full_smooth
    (s : Completion.Surface d) (circle0 : Circle) (side : Bool)
    (anchor : ↥(physicalEndOpen S.completion side))
    (U : Set (Model 4)) (hU : IsOpen U)
    (hUc : U ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (hUtail : ∀ z : ASDAdjoint.OffAxisSource nu (S.atlas.charts s).chart,
      z.val ∈ U → ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z ∈ actualPhysicalTailSet S side) :
    ContDiffOn ℝ ∞ (actualNativeAttachedTime S s) U := by
  obtain ⟨X,hX,hXae⟩ := actualNormalTimeLift_exists_full_smooth_representative
    S hS s circle0 side anchor U hU hUc hUtail
  let G := actualCoverMetricTensor nu (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s)
  let g : Fin 4 → Model 4 → ℝ := fun i z => G z (X z) (EuclideanSpace.basisFun (Fin 4) ℝ i)
  have hGs : ContDiff ℝ ∞ G := actualCoverMetricTensor_contDiff nu
    (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s) (hS.metric.2.1.2.1 s)
  have hgs (i : Fin 4) : ContDiffOn ℝ ∞ (g i) U :=
    (hGs.contDiffOn.clm_apply hX).clm_apply contDiffOn_const
  refine full_axis_smooth_of_smooth_gradient U hU (actualNativeAttachedTime S s) g
    ((actualNativeAttachedTime_continuous S s).mono hUc) ?_ hgs ?_
  · intro z hz
    let zo : ASDAdjoint.OffAxisSource nu (S.atlas.charts s).chart :=
      ⟨z,actualOffAxisSource_mem_of_normalProjection_ne_zero S.completion nu
        (S.atlas.charts s).chart z (hUc hz.1) hz.2⟩
    exact (actualNativeAttachedTime_contDiffAt_offaxis S s side zo (hUtail zo hz.1)).contDiffWithinAt
  · intro i z hz hn
    let zo : ASDAdjoint.OffAxisSource nu (S.atlas.charts s).chart :=
      ⟨z,actualOffAxisSource_mem_of_normalProjection_ne_zero S.completion nu
        (S.atlas.charts s).chart z (hUc hz) hn⟩
    have he := actualNormalTimeLift_smooth_rep_offaxis S hS s circle0 side anchor
      U hU hUtail X hX hXae zo hz
    change G z (X z) (EuclideanSpace.basisFun (Fin 4) ℝ i) = _
    rw [he]
    exact actualNativeAttachedTime_differential_offaxis S hS s circle0 side anchor zo
      (hUtail zo hz) (EuclideanSpace.basisFun (Fin 4) ℝ i)

#print axioms actualNativeAttachedTime_continuous
#print axioms actualNativeAttachedTime_contDiffAt_offaxis
#print axioms actualNativeAttachedTime_differential_offaxis
#print axioms actualNormalTimeLift_smooth_rep_offaxis
#print axioms actualNativeAttachedTime_full_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P036OriginalTargetDensity
