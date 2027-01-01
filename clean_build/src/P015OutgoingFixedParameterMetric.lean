import P015OutgoingFixedParameterDerivative
import P015OutgoingFullGeometry
import P015OutgoingFixedBoundaryPullback
import P015OutgoingFixedDensity
import P015OutgoingPhysicalMeasureAccess
import P015CornerPartialChartMeasure

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function MeasureTheory Filter
open scoped ContDiff Topology Manifold ENNReal
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41OutgoingPhysicalMeasure
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourcePositiveMetricGram
open KnotHolonomy.Dots.SharedGeometry
open GG41Original GG41Product GG41ProductMeasure GG41CollarMeasure
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor) (hS : S.GeometryConditions)
include hS

/-- The actual cap chart tensor in the complete accepted fixed parameter is
exactly the original fixed boundary form plus unit raw-time metric. -/
theorem outgoingFixedCapParameterTensor_product
    (i : OutgoingChartIndex x d n hn) (w : E4)
    (hw : w ∈ (outgoingFixedCapParameter x d n hn B.gamma B.gamma_pos B.gamma_lt_width.le i).source) :
    letI := capFilledChartedSpace x d n hn
    actualCornerParameterTensor (modelWithCornersEuclideanHalfSpace 4) B.g
      (outgoingFixedCapParameter x d n hn B.gamma B.gamma_pos B.gamma_lt_width.le i) w =
      e4ProductForm (outgoingFixedBoundaryForm x d n hn B.g i (originalProductCoordinates w).1) := by
  letI := capFilledChartedSpace x d n hn
  letI := outgoingBoundaryChartedSpace x d n hn
  let a : outgoingFixedParameterSource x d n hn B.gamma i :=
    ⟨w,by rwa [outgoingFixedCapParameter_source] at hw⟩
  let q := outgoingFixedParameterProduct x d n hn B.gamma i a
  let e := outgoingFixedCapParameter x d n hn B.gamma B.gamma_pos B.gamma_lt_width.le i
  let F := outgoingAcceptedProductCap x d n B.gamma B.gamma_lt_width.le
  let J := modelWithCornersSelf ℝ BoundaryCoord
  have hF := sameOutgoingAcceptedProductCap_smooth x d n S hn anchor B hS
  have htarget := (outgoingFixedParameterSource_mem x d n hn B.gamma i a).1
  have hi := (outgoingFixedBoundaryChart_native_inverse_smoothAt x d n hn i
    (originalProductCoordinates a.val).1 htarget).mdifferentiableAt (by simp)
  ext u v
  let uP : GG41Product.Model :=
    (mfderiv J J (outgoingFixedBoundaryChart x d n hn i).symm
      (originalProductCoordinates a.val).1 (originalProductCoordinates u).1,(originalProductCoordinates u).2)
  let vP : GG41Product.Model :=
    (mfderiv J J (outgoingFixedBoundaryChart x d n hn i).symm
      (originalProductCoordinates a.val).1 (originalProductCoordinates v).1,(originalProductCoordinates v).2)
  have hdu := outgoingFixedCapParameter_derivative x d n hn B.gamma B.gamma_pos B.gamma_lt_width.le i a u hF
  have hdv := outgoingFixedCapParameter_derivative x d n hn B.gamma B.gamma_pos B.gamma_lt_width.le i a v hF
  have hpoint : e a.val = F q := outgoingFixedCapParameter_apply x d n hn B.gamma B.gamma_pos B.gamma_lt_width.le i a
  have hm := sameOutgoingAccepted_metric_both_slots x d n S hn anchor B hS q uP vP
  have hb := outgoingFixedBoundaryForm_native_pullback x d n hn B.g i
    (originalProductCoordinates a.val).1 (originalProductCoordinates u).1 (originalProductCoordinates v).1 hi
  change B.g (e a.val)
      (mfderiv (𝓡 4) (modelWithCornersEuclideanHalfSpace 4) e a.val u)
      (mfderiv (𝓡 4) (modelWithCornersEuclideanHalfSpace 4) e a.val v) =
    outgoingFixedBoundaryForm x d n hn B.g i (originalProductCoordinates a.val).1
      (originalProductCoordinates u).1 (originalProductCoordinates v).1 +
      (originalProductCoordinates u).2*(originalProductCoordinates v).2
  rw [hpoint]
  exact (congrArg₂ (fun a b : E4 => B.g (F q) a b) hdu hdv).trans
    (hm.trans (congrArg (fun r : ℝ => r+(originalProductCoordinates u).2*(originalProductCoordinates v).2) hb))

/-- Exact absolute Gram density of the unchanged original sigma chart. -/
theorem outgoingFixedCapParameter_density
    (i : OutgoingChartIndex x d n hn) (w : E4)
    (hw : w ∈ (outgoingFixedCapParameter x d n hn B.gamma B.gamma_pos B.gamma_lt_width.le i).source) :
    letI := capFilledChartedSpace x d n hn
    ENNReal.ofReal (metricDensity (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (actualCornerParameterTensor (modelWithCornersEuclideanHalfSpace 4) B.g
        (outgoingFixedCapParameter x d n hn B.gamma B.gamma_pos B.gamma_lt_width.le i) w)) =
      outgoingFixedBoundaryDensity x d n hn B.g i (originalProductCoordinates w).1 := by
  letI := capFilledChartedSpace x d n hn
  have h := outgoingFixedCapParameterTensor_product x d n S hn anchor B hS i w hw
  have htarget : (originalProductCoordinates w).1 ∈ (outgoingFixedBoundaryChart x d n hn i).target := by
    have hs : w ∈ outgoingFixedParameterSource x d n hn B.gamma i := by
      rwa [outgoingFixedCapParameter_source] at hw
    exact (outgoingFixedParameterSource_mem x d n hn B.gamma i ⟨w,hs⟩).1
  exact (congrArg (fun A : E4 →L[ℝ] E4 →L[ℝ] ℝ =>
    ENNReal.ofReal (metricDensity (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis A)) h).trans
      (outgoingE4FixedBoundary_density x d n S hn anchor B i _ htarget)

#print axioms outgoingFixedCapParameterTensor_product
#print axioms outgoingFixedCapParameter_density
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41OutgoingPhysicalMeasure
