import KnotHolonomy.ContractRevision20261109.SourceOriginalCornerLocalVolume
import KnotHolonomy.ContractRevision20261109.SourceCapPhysicalSheetInjection
import KnotHolonomy.ContractRevision20261109.SourceCapMatchedCollarMetric

/-! Original S.measure on the actual cap's local covering sheets.
All analytic conditions of the parameter-volume theorem are supplied
by the SAME actual physical map and matched tensor. Remaining set
conditions specify where an actual local chart is being measured. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold Bundle MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
namespace KnotHolonomy.ContractRevision20261109.SourceCapOriginalLocalVolume
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapCyclicCover SourceCapBranchedCarrier SourceCapFilledChartedSpace
open SourceCapFilledSmoothManifold SourceCapPuncturedProjection SourceCapPuncturedSpherePhysical
open SourceCapCommonCollarExtension SourceCapAmbientSphereMetric SourceCapMatchedCollarMetric
open SourceCornerChartMeasure SourceCornerChartImageMeasure SourceOriginalCornerLocalVolume
open SourceCapPhysicalSheetInjection
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable {omega : ℝ} (S : ASDSetup.Raw d.disk n omega)
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

theorem actualCap_metric_pullback_on_common (hS : S.GeometryConditions) (k : Circle) :
    letI := capFilledChartedSpace x d n hn
    ∀ (g : ∀ z:CapFilledCarrier x d n,TangentSpace (𝓡∂ 4) z →L[ℝ]
      TangentSpace (𝓡∂ 4) z →L[ℝ] ℝ)
    (W : Set (CapFilledCarrier x d n))
    (hg : ∀ z∈W,g z=capMatchedCollarTensor x d n hn S k z)
    (z : CapFilledCarrier x d n) (hzW : z∈W) (hzC : z∈capPuncturedSphereOpen x d n)
    (u v : TangentSpace (𝓡∂ 4) z),
    g z u v=S.metricData.metric.tensor (capExtendedSpherePhysical x d n hn S k z)
      (mfderiv (𝓡∂ 4) (𝓡 4) (capExtendedSpherePhysical x d n hn S k) z u)
      (mfderiv (𝓡∂ 4) (𝓡 4) (capExtendedSpherePhysical x d n hn S k) z v) := by
  letI := capFilledChartedSpace x d n hn
  intro g W hg z hzW hzC u v
  rw [hg z hzW,capMatchedCollarTensor_on_common x d n hn S hS k z hzC]
  exact capAmbientSphereTensor_apply x d n hn S k z u v

theorem actualCap_originalS_sheet_parameter_volume (hS : S.GeometryConditions) (k : Circle) :
    letI := capFilledChartedSpace x d n hn
    ∀ (g : ∀ z:CapFilledCarrier x d n,TangentSpace (𝓡∂ 4) z →L[ℝ]
      TangentSpace (𝓡∂ 4) z →L[ℝ] ℝ)
    (σ : Measure (CapFilledCarrier x d n))
    (hσ : ∀ p,σ.restrict (chartAt (EuclideanHalfSpace 4) p).source=
      cornerChartMeasure (𝓡∂ 4) volume (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g p)
    (W : Set (CapFilledCarrier x d n))
    (hg : ∀ z∈W,g z=capMatchedCollarTensor x d n hn S k z)
    (p : CapFilledCarrier x d n) (e : CapCyclicComplementCover x d n)
    (a : ASDGeometry.Complement S.completion)
    (Q : Set E4) (hQ : MeasurableSet Q)
    (hQt : Q⊆cornerChartTarget (𝓡∂ 4) p) (hQi : Q⊆interior (range (𝓡∂ 4)))
    (hIm : MeasurableSet (cornerChartPoint (𝓡∂ 4) p '' Q))
    (hQW : ∀ w∈Q,cornerChartPoint (𝓡∂ 4) p w∈W)
    (hQsheet : ∀ w∈Q,cornerChartPoint (𝓡∂ 4) p w∈
      ((capPuncturedSphereOpen x d n : Set _) ∩ (capFilledCoverChart x d n e).source))
    (hsource : ∀ w∈Q,capExtendedSpherePhysical x d n hn S k
      (cornerChartPoint (𝓡∂ 4) p w)∈(extChartAt (𝓡 4) a).source),
    S.measure (capExtendedSpherePhysical x d n hn S k '' (cornerChartPoint (𝓡∂ 4) p '' Q))=
      σ (cornerChartPoint (𝓡∂ 4) p '' Q) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro g σ hσ W hg p e a Q hQ hQt hQi hIm hQW hQsheet hsource
  apply originalS_parameter_image_eq_metricMeasure S (𝓡∂ 4) hS g σ p (hσ p)
    (capExtendedSpherePhysical x d n hn S k) a Q hQ hQt hQi hIm hsource
  · intro u hu v hv he
    apply cornerChartPoint_injOn (𝓡∂ 4) p (hQt hu) (hQt hv)
    exact capExtendedSpherePhysical_injOn_sheet x d n hn S k e (hQsheet u hu) (hQsheet v hv) he
  · intro w hw
    exact (capExtendedSpherePhysical_smoothOn x d n hn S k _ (hQsheet w hw).1).contMDiffAt
      ((capPuncturedSphereOpen x d n).isOpen.mem_nhds (hQsheet w hw).1)
  · intro w hw u v
    exact actualCap_metric_pullback_on_common x d n hn S hS k g W hg _
      (hQW w hw) (hQsheet w hw).1 u v

#print axioms actualCap_originalS_sheet_parameter_volume
end KnotHolonomy.ContractRevision20261109.SourceCapOriginalLocalVolume
