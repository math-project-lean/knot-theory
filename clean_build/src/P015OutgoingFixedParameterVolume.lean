import P015OutgoingFixedParameterMetric
import P015OutgoingFixedParameterInterior

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option linter.style.haveILetI false
open Set Function MeasureTheory
open scoped ContDiff Topology Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41OutgoingPhysicalMeasure
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.Dots.SharedGeometry
open GG41Original GG41Product GG41ProductMeasure GG41CollarMeasure

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor) (hS : S.GeometryConditions)
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩
include hS

/-- The unchanged original cap σ on every measurable subset of a complete
fixed native boundary × raw-time chart has the actual original Gram density. -/
theorem sameOutgoingMetricVolume_fixedChart_image
    (i : OutgoingChartIndex x d n hn) (Q : Set E4) (hQ : MeasurableSet Q)
    (hsub : Q ⊆ (outgoingFixedCapParameter x d n hn B.gamma B.gamma_pos B.gamma_lt_width.le i).source) :
    B.sigma (outgoingFixedCapParameter x d n hn B.gamma B.gamma_pos B.gamma_lt_width.le i '' Q) =
      ∫⁻ w in Q, outgoingFixedBoundaryDensity x d n hn B.g i (originalProductCoordinates w).1 := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI := outgoingBoundaryChartedSpace x d n hn
  have he := outgoingFixedCapParameter_smoothOn x d n hn B.gamma B.gamma_pos B.gamma_lt_width.le i
    (sameOutgoingAcceptedProductCap_smooth x d n S hn anchor B hS)
  rw [originalCornerPartialChart_measure_image (modelWithCornersEuclideanHalfSpace 4)
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis B.g volume B.sigma
    (sameOutgoingMetricVolume_chart x d n S hn anchor B)
    (outgoingFixedCapParameter x d n hn B.gamma B.gamma_pos B.gamma_lt_width.le i) he
    (outgoingFixedCapParameter_interior x d n hn B.gamma B.gamma_pos B.gamma_lt_width.le i)
    Q hQ hsub]
  apply setLIntegral_congr_fun hQ
  intro w hw
  exact outgoingFixedCapParameter_density x d n S hn anchor B hS i w (hsub hw)

#print axioms sameOutgoingMetricVolume_fixedChart_image

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41OutgoingPhysicalMeasure
