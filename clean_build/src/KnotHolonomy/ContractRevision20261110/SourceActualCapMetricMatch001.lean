import KnotHolonomy.ContractRevision20261110.SourceActualCapOriginalDownstairs001

/-!
The selected cap metric is compared with the SAME original metric on its
actual matching neighborhood V.  The proof uses the literal local inverse
of the punctured covering projection, its actual mfderiv, and the original
physical collar map.  W,V and g are precisely the fields of the already
constructed original metric/normalized-measure tuple.

No comparison on the whole old attachment collar is asserted.  The same-X
matched-cover theorem supplies the smaller positive overlap inside V.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set Function Filter Topology Manifold Bundle
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261110.SourceActualCapMetricMatch001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapCyclicCover
open SourceCapBranchedCarrier SourceCapBranchedTopology
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceCapFilledDeckSmooth SourceCapFullDiskTransition
open SourceCapPuncturedProjection SourceCapCoverChartReadback
open SourceCapPuncturedSpherePhysical SourceCapCommonCollarExtension SourceCapOriginalLocalVolume
open SourceActualCapInteriorCollar SourceActualCapPuncturedCollar SourceActualCapProductCoordinates
open SourceActualCapCollarMetric SourceActualBallSmoothInclusion SourceCapMatchedCollarMetric
open SourceActualCapProjectionMetric001 SourceActualCapProjectionMetricSmooth001

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capPuncturedClosedBallPoint (q : capPuncturedCollarOpen x d) : ClosedBall4 :=
  ⟨q.val,Metric.ball_subset_closedBall (capInteriorCollar_inside_ball x d
    (capPuncturedToInterior x d q))⟩

theorem capPuncturedClosedBallPoint_smooth :
    ContMDiff (𝓡 4) (𝓡∂ 4) ∞ (capPuncturedClosedBallPoint x d) := by
  apply (actualBall_contMDiff_iff_ambient (𝓡 4) _).mpr
  exact contMDiff_subtype_val

variable (n : ℕ) (hn : 0 < n)

variable {omega : ℝ} (S : ASDSetup.Raw d.disk n omega)

theorem capProjection_inverse_common
    (e : CapCyclicComplementCover x d n) (q : capPuncturedCollarOpen x d)
    (hq : capPuncturedClosedBallPoint x d q ∈
      (capProjectionLocalDiffeomorph x d n hn e).target) :
    letI := capFilledChartedSpace x d n hn
    let z := (capProjectionLocalDiffeomorph x d n hn e).symm (capPuncturedClosedBallPoint x d q)
    z ∈ capPuncturedSphereOpen x d n ∧
      capBranchedProjection x d n z = capPuncturedClosedBallPoint x d q := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  let f := capProjectionLocalDiffeomorph x d n hn e
  have hs : f.symm (capPuncturedClosedBallPoint x d q) ∈ (capFilledCoverChart x d n e).source := by
    rw [← capProjectionLocalDiffeomorph_source x d n hn e]
    exact f.map_target hq
  have hp : capBranchedProjection x d n (f.symm (capPuncturedClosedBallPoint x d q)) =
      capPuncturedClosedBallPoint x d q :=
    (capProjectionLocalDiffeomorph_value x d n hn e _ hs).symm.trans (f.right_inv hq)
  refine ⟨⟨capFilledCoverChart_source_cover x d n e _ hs,?_⟩,hp⟩
  change (capBranchedProjection x d n
    (f.symm (capPuncturedClosedBallPoint x d q))).val ∈
      (SourceActualCapSphereCollar.capSphereCollar x d).target
  rw [hp]
  exact q.property.1.1

theorem capExtendedSpherePhysical_same_original (anchor : Circle)
    (z : CapFilledCarrier x d n) (hz : z ∈ capPuncturedSphereOpen x d n)
    (q : capPuncturedCollarOpen x d)
    (hp : capBranchedProjection x d n z = capPuncturedClosedBallPoint x d q) :
    capExtendedSpherePhysical x d n hn S anchor z =
      capProductPhysicalPoint x d S.completion q := by
  rw [capExtendedSpherePhysical_value x d n hn S anchor ⟨z,hz⟩]
  apply congrArg (KnotHolonomy.ContractRevision20261020.NativeProductEndSmoothOneForm.nativeProductEndPoint
    S.completion true)
  apply Prod.ext
  · apply Subtype.ext
    change ((SourceActualCapSphereCollar.capSphereCollar x d).symm
      (capBranchedProjection x d n z).val).1 =
      ((SourceActualCapSphereCollar.capSphereCollar x d).symm q.val).1
    rw [hp]
    rfl
  · apply Subtype.ext
    change 2 + ((SourceActualCapSphereCollar.capSphereCollar x d).symm
      (capBranchedProjection x d n z).val).2 =
      2 + ((SourceActualCapSphereCollar.capSphereCollar x d).symm q.val).2
    rw [hp]
    rfl

variable
  (g : ∀ z : CapFilledCarrier x d n,
    E4 →L[ℝ] E4 →L[ℝ] ℝ)
  (hdeck : letI := capFilledChartedSpace x d n hn
    ∀ z : CapFilledCarrier x d n, ∀ u v : TangentSpace (𝓡∂ 4) z,
    g (capFilledPositiveDeck x d n z)
      (mfderiv (𝓡∂ 4) (𝓡∂ 4) (capFilledPositiveDeck x d n) z u)
      (mfderiv (𝓡∂ 4) (𝓡∂ 4) (capFilledPositiveDeck x d n) z v) = g z u v)
  (hS : S.GeometryConditions) (anchor : Circle)
  (W : Set (CapFilledCarrier x d n)) (V : Set ClosedBall4)
  (hg : ∀ z ∈ W, g z = capMatchedCollarTensor x d n hn S anchor z)
  (hVW : capBranchedProjection x d n ⁻¹' V ⊆ W)

include hdeck hS hg hVW in
theorem capDownstairsMetric_original_collar
    (q : capPuncturedCollarOpen x d) (hqV : capPuncturedClosedBallPoint x d q ∈ V)
    (u v : TangentSpace (𝓡 4) q) :
    capDownstairsMetric x d n hn g (capPuncturedClosedBallPoint x d q)
      (mfderiv (𝓡 4) (𝓡∂ 4) (capPuncturedClosedBallPoint x d) q u)
      (mfderiv (𝓡 4) (𝓡∂ 4) (capPuncturedClosedBallPoint x d) q v) =
        capMetricTensor x d S q u v := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  let y : SourceCapComplement x d := ⟨capPuncturedClosedBallPoint x d q,q.property.2⟩
  obtain ⟨e,he⟩ := capCyclicCoverProjection_surjective x d n y
  let f := capProjectionLocalDiffeomorph x d n hn e
  have heSource : capCoverInclusion x d n e ∈ f.source := by
    rw [capProjectionLocalDiffeomorph_source]
    exact capFilledCoverChart_mem_source x d n e
  have hq : capPuncturedClosedBallPoint x d q ∈ f.target := by
    have h := f.map_source heSource
    rw [capProjectionLocalDiffeomorph_value x d n hn e _
      (capFilledCoverChart_mem_source x d n e),capBranchedProjection_cover,he] at h
    exact h
  let L : capPuncturedCollarOpen x d → CapFilledCarrier x d n :=
    f.symm ∘ capPuncturedClosedBallPoint x d
  have hqData := capProjection_inverse_common x d n hn e q hq
  have hLq : L q ∈ capPuncturedSphereOpen x d n := hqData.1
  have hpq : capBranchedProjection x d n (L q) = capPuncturedClosedBallPoint x d q := hqData.2
  have hW : L q ∈ W := hVW (by change capBranchedProjection x d n (L q) ∈ V; rwa [hpq])
  have hI := (capPuncturedClosedBallPoint_smooth x d q).mdifferentiableAt (by simp)
  have hFc := (f.contMDiffOn_invFun _ hq).contMDiffAt (f.open_target.mem_nhds hq)
  have hF := hFc.mdifferentiableAt (by simp)
  have hL : MDifferentiableAt (𝓡 4) (𝓡∂ 4) L q := hF.comp q hI
  have hP := ((capExtendedSpherePhysical_smoothOn x d n hn S anchor _ hLq).contMDiffAt
    ((capPuncturedSphereOpen x d n).isOpen.mem_nhds hLq)).mdifferentiableAt (by simp)
  have hnear : {r : capPuncturedCollarOpen x d |
      capPuncturedClosedBallPoint x d r ∈ f.target} ∈ 𝓝 q :=
    (f.open_target.preimage (capPuncturedClosedBallPoint_smooth x d).continuous).mem_nhds hq
  have hphysical : capExtendedSpherePhysical x d n hn S anchor ∘ L =ᶠ[𝓝 q]
      capProductPhysicalPoint x d S.completion := by
    filter_upwards [hnear] with r hr
    have hrData := capProjection_inverse_common x d n hn e r hr
    exact capExtendedSpherePhysical_same_original x d n hn S anchor _ hrData.1 r hrData.2
  have hpoint := capExtendedSpherePhysical_same_original x d n hn S anchor (L q) hLq q hpq
  have hDL : (mfderiv (𝓡∂ 4) (𝓡 4) (capExtendedSpherePhysical x d n hn S anchor) (L q)).comp
      (mfderiv (𝓡 4) (𝓡∂ 4) L q) =
        mfderiv (𝓡 4) (𝓡 4) (capProductPhysicalPoint x d S.completion) q := by
    rw [← mfderiv_comp q hP hL,hphysical.mfderiv_eq]
    rfl
  calc
    _ = g (L q)
        (mfderiv (𝓡 4) (𝓡∂ 4) L q u)
        (mfderiv (𝓡 4) (𝓡∂ 4) L q v) := by
      rw [capDownstairsMetric_local_inverse x d n hn g hdeck e _ hq]
      change g (L q)
        (mfderiv (𝓡∂ 4) (𝓡∂ 4) f.symm (capPuncturedClosedBallPoint x d q)
          (mfderiv (𝓡 4) (𝓡∂ 4) (capPuncturedClosedBallPoint x d) q u))
        (mfderiv (𝓡∂ 4) (𝓡∂ 4) f.symm (capPuncturedClosedBallPoint x d q)
          (mfderiv (𝓡 4) (𝓡∂ 4) (capPuncturedClosedBallPoint x d) q v)) = _
      exact congrArg₂ (fun a b => g (L q) a b)
        (congrArg (fun A => A u) (mfderiv_comp q hF hI).symm)
        (congrArg (fun A => A v) (mfderiv_comp q hF hI).symm)
    _ = S.metricData.metric.tensor (capExtendedSpherePhysical x d n hn S anchor (L q))
        (mfderiv (𝓡∂ 4) (𝓡 4) (capExtendedSpherePhysical x d n hn S anchor) (L q)
          (mfderiv (𝓡 4) (𝓡∂ 4) L q u))
        (mfderiv (𝓡∂ 4) (𝓡 4) (capExtendedSpherePhysical x d n hn S anchor) (L q)
          (mfderiv (𝓡 4) (𝓡∂ 4) L q v)) :=
      actualCap_metric_pullback_on_common x d n hn S hS anchor g W hg (L q) hW hLq _ _
    _ = capMetricTensor x d S q u v := by
      rw [hpoint,capMetricTensor_apply]
      exact congrArg₂ (fun a b => S.metricData.metric.tensor
        (capProductPhysicalPoint x d S.completion q) a b)
          (congrArg (fun A => A u) hDL) (congrArg (fun A => A v) hDL)

#print axioms capProjection_inverse_common
#print axioms capExtendedSpherePhysical_same_original
#print axioms capDownstairsMetric_original_collar
end KnotHolonomy.ContractRevision20261110.SourceActualCapMetricMatch001
