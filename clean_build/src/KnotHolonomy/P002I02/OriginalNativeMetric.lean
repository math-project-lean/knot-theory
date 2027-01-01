import KnotHolonomy.P002I02.OriginalRegularMetric
import KnotHolonomy.P002I02.OriginalCoverMetricArrows
import KnotHolonomy.P002I02.OriginalNativeTangent

/-! The metric on the exact same full original Native atlas. Both cases
are literal original physical pullbacks. Smoothness, positivity, every
actual arrow, and every original cyclic deck transformation are proved.
No new metric, isometry premise, or covariance premise is introduced. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.P002I02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261117.SourceForward0306

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega)

def originalNativeMetricTensor : OriginalNativeChart S →
    Model 4 → Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ
  | Sum.inl p => originalFullCoverMetric S p
  | Sum.inr a => originalPreferredChartTensor S a

theorem originalNativeMetricTensor_smooth (hS : S.GeometryConditions)
    (i : OriginalNativeChart S) :
    ContDiffOn ℝ ∞ (originalNativeMetricTensor S i) (originalNativeDomain S i) := by
  cases i with
  | inl p => exact (originalFullCoverMetric_smooth S hS p).contDiffOn
  | inr a => exact originalPreferredChartTensor_smooth_regular S a

theorem originalNativeMetricTensor_symmetric (i : OriginalNativeChart S)
    (x u v : Model 4) :
    originalNativeMetricTensor S i x u v = originalNativeMetricTensor S i x v u := by
  cases i with
  | inl p => exact originalFullCoverMetric_symmetric S p x u v
  | inr a => exact originalPreferredChartTensor_symmetric S a x u v

theorem originalNativeMetricTensor_positive (i : OriginalNativeChart S)
    (x : Model 4) (hx : x ∈ originalNativeDomain S i) (v : Model 4) (hv : v ≠ 0) :
    0 < originalNativeMetricTensor S i x v v := by
  cases i with
  | inl p => exact originalFullCoverMetric_positive S p x v hv
  | inr a => exact originalPreferredChartTensor_positive_regular S a x hx v hv

/-- Literal original physical metric readback for both kinds of charts. -/
theorem originalNativeMetricTensor_eq_original (hS : S.GeometryConditions)
    (i : OriginalNativeChart S) (z : OriginalNativeOffAxis S i) (u v : Model 4) :
    originalNativeMetricTensor S i z.val u v =
      S.metricData.metric.tensor (originalNativePoint S i z)
        (originalNativeTangent S i z u) (originalNativeTangent S i z v) := by
  cases i with
  | inl p => exact originalFullCoverMetric_eq_original S hS p ⟨z.val, z.property⟩ u v
  | inr a => exact originalPreferredChartTensor_apply S a z.val u v

theorem originalNativeMetricTensor_arrow_offAxis (hS : S.GeometryConditions)
    (F : OriginalNativeArrow S) (z : OriginalNativeOffAxis S F.sourceChart)
    (hz : z.val ∈ F.change.source) (u v : Model 4) :
    originalNativeMetricTensor S F.targetChart (F.change z.val)
      (fderiv ℝ F.change z.val u) (fderiv ℝ F.change z.val v) =
      originalNativeMetricTensor S F.sourceChart z.val u v := by
  have hu := originalNativeTangent_arrow S F z hz u
  have hv := originalNativeTangent_arrow S F z hz v
  have ht := originalPhysicalMetric_transport S (originalNativeArrowPoint_base S F z hz).symm
    (originalNativeTangent S F.sourceChart z u) (originalNativeTangent S F.sourceChart z v)
  dsimp only at hu hv
  rw [hu, hv] at ht
  exact ((originalNativeMetricTensor_eq_original S hS F.targetChart
    (originalNativeArrowPoint S F z hz) (fderiv ℝ F.change z.val u)
      (fderiv ℝ F.change z.val v)).trans ht).trans
        (originalNativeMetricTensor_eq_original S hS F.sourceChart z u v).symm

theorem originalNativeMetricTensor_arrow (hS : S.GeometryConditions)
    (F : OriginalNativeArrow S) (x : Model 4) (hx : x ∈ F.change.source) (u v : Model 4) :
    originalNativeMetricTensor S F.targetChart (F.change x)
      (fderiv ℝ F.change x u) (fderiv ℝ F.change x v) =
      originalNativeMetricTensor S F.sourceChart x u v := by
  have hF := F.smooth.continuousOn
  have hdF := F.smooth.continuousOn_fderiv_of_isOpen F.change.open_source (by simp)
  have hGq : ContinuousOn (fun y => originalNativeMetricTensor S F.targetChart (F.change y))
      F.change.source :=
    (originalNativeMetricTensor_smooth S hS F.targetChart).continuousOn.comp hF
      (fun _ hy => F.target_subset (F.change.map_source hy))
  have hl : ContinuousOn (fun y => originalNativeMetricTensor S F.targetChart (F.change y)
      (fderiv ℝ F.change y u) (fderiv ℝ F.change y v)) F.change.source :=
    (hGq.clm_apply (hdF.clm_apply continuousOn_const)).clm_apply
      (hdF.clm_apply continuousOn_const)
  have hr : ContinuousOn (fun y => originalNativeMetricTensor S F.sourceChart y u v)
      F.change.source :=
    (((originalNativeMetricTensor_smooth S hS F.sourceChart).continuousOn.mono F.source_subset).clm_apply
      continuousOn_const).clm_apply continuousOn_const
  exact originalNativeOpenSource_eqOn_of_offAxis S F.sourceChart F.change.open_source
    F.source_subset hl hr
      (fun y hy => originalNativeMetricTensor_arrow_offAxis S hS F ⟨y, hy.2⟩ hy.1 u v) hx

theorem originalNativeMetricTensor_arrow_derivative (hS : S.GeometryConditions)
    (F : OriginalNativeArrow S) (x : Model 4) (hx : x ∈ F.change.source) (u v : Model 4) :
    originalNativeMetricTensor S F.targetChart (F.change x)
      (originalNativeArrowDerivative S F x u) (originalNativeArrowDerivative S F x v) =
      originalNativeMetricTensor S F.sourceChart x u v := by
  have hd := originalNativeArrowDerivative_eq S F x hx
  rw [fderivWithin_of_isOpen F.change.open_source hx] at hd
  change originalNativeMetricTensor S F.targetChart (F.change x)
    ((originalNativeArrowDerivative S F x).toContinuousLinearMap u)
    ((originalNativeArrowDerivative S F x).toContinuousLinearMap v) = _
  rw [hd]
  exact originalNativeMetricTensor_arrow S hS F x hx u v

theorem originalNativeMetricTensor_deck (hS : S.GeometryConditions)
    (i : OriginalNativeChart S) (g : ZMod (originalNativeOrder S i))
    (x : Model 4) (hx : x ∈ originalNativeDomain S i) (u v : Model 4) :
    originalNativeMetricTensor S i (originalNativeDeck S i g x)
      (originalNativeDeck S i g u) (originalNativeDeck S i g v) =
      originalNativeMetricTensor S i x u v := by
  cases i with
  | inl p =>
      obtain ⟨k, rfl⟩ := ZMod.intCast_surjective g
      change originalFullCoverMetric S p (originalNativeDeckLinear nu (k : ZMod nu) x)
        (originalNativeDeckLinear nu (k : ZMod nu) u)
        (originalNativeDeckLinear nu (k : ZMod nu) v) = originalFullCoverMetric S p x u v
      simp only [originalNativeDeckLinear_intCast]
      exact originalFullCoverMetric_deck S hS p k x hx u v
  | inr a => rfl

/-- Fully constructed metric on the exact original Native atlas, including
the singular axis. All analytic covariance fields are proved above. -/
def originalNativeMetric (hS : S.GeometryConditions) : NativeMetricData (originalNativeAtlas S) where
  tensor := originalNativeMetricTensor S
  smooth := originalNativeMetricTensor_smooth S hS
  symmetric := fun i x _ => originalNativeMetricTensor_symmetric S i x
  positive := originalNativeMetricTensor_positive S
  deck_covariant := originalNativeMetricTensor_deck S hS
  arrow_covariant := originalNativeMetricTensor_arrow_derivative S hS

#print axioms originalNativeMetricTensor_eq_original
#print axioms originalNativeMetricTensor_arrow
#print axioms originalNativeMetric

end KnotHolonomy.P002I02
