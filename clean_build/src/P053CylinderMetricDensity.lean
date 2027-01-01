import P037ActualCylinderMetrics
import P037CylinderInverseDerivative
import I06956ActualMetricProjection

/-! The native Gram of each unchanged translated real cylinder is the
literal original fixed-boundary Gram times the raw-time metric one. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4096
open Set Function Manifold MeasureTheory
open scoped Topology Manifold ContDiff ENNReal

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053CylinderDensity
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open SourcePositiveMetricGram
open Geometry.GG41 Geometry.GG41Original Geometry.GG41Product Geometry.GG41ProductMeasure
open Geometry.GG41IncomingMeasure Geometry.GG41CollarMeasure Geometry.GG41IncomingCollarVolume
open Geometry.GG41IncomingPhysicalMeasure Geometry.GG41OutgoingPhysicalMeasure
open P037ActualNative P037OriginalProduct
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions) (anchor : Circle)
  (G : GG41OriginalSelection x d n S hn anchor)
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local instance : IsManifold 𝓘(ℝ,BoundaryCoord) ∞ (OutgoingBoundary x d n) :=
  outgoingBoundary_smoothAtlas x d n (NeZero.pos n)

 theorem incoming_domain (ia : IncomingChartIndex × ℝ) :
    incomingCylinderNativeAtlas.domain ia =
      {z : E4 | (originalProductCoordinates z).1 ∈ (incomingFixedBoundaryChart ia.1).target} := by
  ext z
  change (z ∈ (univ : Set E4) ∧ (originalProductCoordinates z).1 ∈
    (incomingFixedBoundaryChart ia.1).target ∧ (originalProductCoordinates z).2 ∈ (univ : Set ℝ)) ↔ _
  constructor
  · intro hz
    exact hz.2.1
  · intro hz
    exact ⟨mem_univ _,hz,mem_univ _⟩

 theorem outgoing_domain (ia : OutgoingChartIndex x d n hn × ℝ) :
    (outgoingCylinderNativeAtlas x d n hn).domain ia =
      {z : E4 | (originalProductCoordinates z).1 ∈ (outgoingFixedBoundaryChart x d n hn ia.1).target} := by
  ext z
  change (z ∈ (univ : Set E4) ∧ (originalProductCoordinates z).1 ∈
    (outgoingFixedBoundaryChart x d n hn ia.1).target ∧ (originalProductCoordinates z).2 ∈ (univ : Set ℝ)) ↔ _
  constructor
  · intro hz
    exact hz.2.1
  · intro hz
    exact ⟨mem_univ _,hz,mem_univ _⟩

 theorem incoming_footprint (ia : IncomingChartIndex × ℝ) :
    incomingCylinderNativeAtlas.projection ia '' incomingCylinderNativeAtlas.domain ia =
      (incomingFixedBoundaryChart ia.1).source ×ˢ (univ : Set ℝ) := by
  change (incomingCylinderChartE4 ia).symm '' (incomingCylinderChartE4 ia).target = _
  calc
    _ = (incomingCylinderChartE4 ia).source := (incomingCylinderChartE4 ia).symm.toOpenPartialHomeomorph.image_source_eq_target
    _ = _ := incomingCylinderChartE4_source ia

 theorem outgoing_footprint (ia : OutgoingChartIndex x d n hn × ℝ) :
    (outgoingCylinderNativeAtlas x d n hn).projection ia ''
      (outgoingCylinderNativeAtlas x d n hn).domain ia =
      (outgoingFixedBoundaryChart x d n hn ia.1).source ×ˢ (univ : Set ℝ) := by
  change (outgoingCylinderChartE4 x d n hn ia).symm '' (outgoingCylinderChartE4 x d n hn ia).target = _
  calc
    _ = (outgoingCylinderChartE4 x d n hn ia).source :=
      (outgoingCylinderChartE4 x d n hn ia).symm.toOpenPartialHomeomorph.image_source_eq_target
    _ = _ := outgoingCylinderChartE4_source x d n hn ia

 theorem incoming_tensor (ia : IncomingChartIndex × ℝ) (z : E4)
    (hz : z ∈ incomingCylinderNativeAtlas.domain ia) :
    (P037CylinderMetric.incomingCylinder x d n hn S hS).tensor ia z =
      e4ProductForm (incomingFixedBoundaryForm x d S hn ia.1 (originalProductCoordinates z).1) := by
  ext v w
  change P037MetricGluing.realProductForm
    (incomingNativeBoundaryTensor x d S hn ((incomingCylinderChartE4 ia).symm z).1)
    (mfderiv (𝓡 4) SphereTimeModel (incomingCylinderChartE4 ia).symm z v)
    (mfderiv (𝓡 4) SphereTimeModel (incomingCylinderChartE4 ia).symm z w) = _
  rw [incomingCylinder_inverse_derivative ia z v hz,incomingCylinder_inverse_derivative ia z w hz]
  rfl

 theorem outgoing_tensor (ia : OutgoingChartIndex x d n hn × ℝ) (z : E4)
    (hz : z ∈ (outgoingCylinderNativeAtlas x d n hn).domain ia) :
    (P037CylinderMetric.outgoingCylinder x d n hn S anchor G).tensor ia z =
      e4ProductForm (outgoingFixedBoundaryForm x d n hn G.g ia.1 (originalProductCoordinates z).1) := by
  have hb : (originalProductCoordinates z).1 ∈ (outgoingFixedBoundaryChart x d n hn ia.1).target := hz.2.1
  have he := ((outgoingFixedBoundaryChart_native_smooth x d n hn ia.1).2
    _ hb).mdifferentiableWithinAt (by simp)
  have he' := he.mdifferentiableAt ((outgoingFixedBoundaryChart x d n hn ia.1).open_target.mem_nhds hb)
  ext v w
  change P037MetricGluing.realProductForm
    (outgoingBoundaryMetric x d n hn G.g ((outgoingCylinderChartE4 x d n hn ia).symm z).1)
    (mfderiv (𝓡 4) OutgoingNativeProductModel (outgoingCylinderChartE4 x d n hn ia).symm z v)
    (mfderiv (𝓡 4) OutgoingNativeProductModel (outgoingCylinderChartE4 x d n hn ia).symm z w) = _
  rw [outgoingCylinder_inverse_derivative x d n hn ia z v hz,
    outgoingCylinder_inverse_derivative x d n hn ia z w hz]
  exact congrArg (fun t : ℝ => t + (originalProductCoordinates v).2 * (originalProductCoordinates w).2)
    (outgoingFixedBoundaryForm_native_pullback x d n hn G.g ia.1 (originalProductCoordinates z).1
      (originalProductCoordinates v).1 (originalProductCoordinates w).1 he')

 theorem incoming_density (ia : IncomingChartIndex × ℝ) (z : E4)
    (hz : z ∈ incomingCylinderNativeAtlas.domain ia) :
    ENNReal.ofReal (I06956.metricDensity (P037CylinderMetric.incomingCylinder x d n hn S hS) ia z) =
      incomingFixedBoundaryDensity x d S hn ia.1 (originalProductCoordinates z).1 := by
  change ENNReal.ofReal (SourcePositiveMetricGram.metricDensity
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    ((P037CylinderMetric.incomingCylinder x d n hn S hS).tensor ia z)) = _
  apply (congrArg (fun T : E4 →L[ℝ] E4 →L[ℝ] ℝ => ENNReal.ofReal
    (SourcePositiveMetricGram.metricDensity (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis T))
    (incoming_tensor x d n hn S hS ia z hz)).trans
  rw [e4ProductForm_density]
  change ENNReal.ofReal (Real.sqrt (boundaryGram (incomingFixedBoundaryForm x d S hn ia.1 (originalProductCoordinates z).1)).det) =
    ENNReal.ofReal (Real.sqrt |(boundaryGram (incomingFixedBoundaryForm x d S hn ia.1 (originalProductCoordinates z).1)).det|)
  have hzq : (originalProductCoordinates z).1 ∈ (incomingFixedBoundaryChart ia.1).target :=
    (mem_setOf_eq.mp ((incoming_domain ia).subset hz))
  rw [abs_of_pos (incomingFixedBoundaryGram_positive x d S hn ia.1 (originalProductCoordinates z).1 hzq)]

 theorem outgoing_density (ia : OutgoingChartIndex x d n hn × ℝ) (z : E4)
    (hz : z ∈ (outgoingCylinderNativeAtlas x d n hn).domain ia) :
    ENNReal.ofReal (I06956.metricDensity (P037CylinderMetric.outgoingCylinder x d n hn S anchor G) ia z) =
      outgoingFixedBoundaryDensity x d n hn G.g ia.1 (originalProductCoordinates z).1 := by
  change ENNReal.ofReal (SourcePositiveMetricGram.metricDensity
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    ((P037CylinderMetric.outgoingCylinder x d n hn S anchor G).tensor ia z)) = _
  exact (congrArg (fun T : E4 →L[ℝ] E4 →L[ℝ] ℝ => ENNReal.ofReal
    (SourcePositiveMetricGram.metricDensity (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis T))
    (outgoing_tensor x d n hn S anchor G ia z hz)).trans
    (outgoingE4FixedBoundary_density x d n S hn anchor G ia.1 _ hz.2.1)

#print axioms incoming_tensor
#print axioms outgoing_tensor
#print axioms incoming_density
#print axioms outgoing_density
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053CylinderDensity
end
