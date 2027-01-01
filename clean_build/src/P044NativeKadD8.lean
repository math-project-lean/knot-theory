import P044NativeKad

/-! The ordinary PH01 density uses the SAME D8 metric on the true
ordinaryPoint differential, with its original signed physical volume. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 400000
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P044NativeKadD8
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDSectors
open ASDNormalConventions ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus NativeMetricCoordinates
open KnotHolonomy.ContractRevision20261029.NativeCurvatureTraceFourForm
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open Geometry.GG02.NormalizedFamily809 Geometry.GG02.Reentry983 Geometry.GG02.Reentry984
open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open GG08Reentry1032 GG08Reentry1034 GG08Reentry1040
open NativeNormalCoverSignedDensity NativeNormalCoverTangentBasis
open NativeCurvatureTraceBounds NativeAdjointModelIdentification
open Geometry.GG02.Reentry996
open P044GlobalKad P044ReferenceKappa P044NativeKad
open NativeNormalCoverMetricGram NativeNormalFullCoverOrientation NativeNormalCoverLeviCivita
open NativeNormalCoverMetricRegularity NativeSmoothNormalCoverMetric NativeEuclideanMetricTensor
open P026OriginalContext GG28Construction P026Ordinary P026OrdinaryCurvature P030Original

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

variable (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
variable (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
local notation "P" => P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction

include hS in
/-- The full normal-chart D8 metric on the same gauge-transported
basis used in the quarter polynomial, including the axis. -/
theorem normalD8_metric (i : Q.D7.native.Chart) (p : Completion.Surface d.disk)
    (a : retained949Domain x d n S p)
    (hi : Q.D7.charts.finite.index i = .inr (.inr (.inl ⟨p,a⟩)))
    (z u v : E4) :
    let L := retained950NativeGauge (retained984Weight x d n S p a.val)
    Q.D8.metric.tensor i z (L u) (L v) =
      actualCoverMetricTensor n (S.metricData.surfaceMetrics p)
        (S.metricData.normalConnections p) (L.symm z) u v := by
  let L := retained950NativeGauge (retained984Weight x d n S p a.val)
  dsimp only
  rw [P026SelectedDerivative.retained_metric_read x d S hS hn Q.g Q.D7 Q.D8 i p a hi]
  dsimp only [P026SelectedDerivative.retainedOriginalGauge]
  simp only [ContinuousLinearEquiv.symm_apply_apply]
  rw [actualEuclideanMetricTensor_apply]
  unfold actualAtlasCoverSmoothMetric
  rw [actualSmoothNormalCoverMetric_tensor]
  simp only [ContinuousLinearEquiv.apply_symm_apply]

/-- Exactly the same D8 Gram and the original full-cover orientation
produce the denominator of the actual native normal scalar. -/
def normalD8SignedVolume (i : Q.D7.native.Chart) (p : Completion.Surface d.disk)
    (a : retained949Domain x d n S p) (z : E4) : ℝ :=
  let L := retained950NativeGauge (retained984Weight x d n S p a.val)
  actualNormalFullCoverOrientationSign S.completion n (S.atlas.charts p).chart (L.symm z) *
    Real.sqrt (Matrix.of (fun j k : Fin 4 => Q.D8.metric.tensor i z
      (L (EuclideanSpace.basisFun (Fin 4) ℝ j))
      (L (EuclideanSpace.basisFun (Fin 4) ℝ k)))).det

include hS in
theorem normalD8SignedVolume_eq (i : Q.D7.native.Chart) (p : Completion.Surface d.disk)
    (a : retained949Domain x d n S p)
    (hi : Q.D7.charts.finite.index i = .inr (.inr (.inl ⟨p,a⟩))) (z : E4) :
    normalD8SignedVolume x d n S anchor hn Q i p a z =
      actualNormalCoverSignedDensity S p
        ((retained950NativeGauge (retained984Weight x d n S p a.val)).symm z) := by
  let L := retained950NativeGauge (retained984Weight x d n S p a.val)
  have hgram : (Matrix.of (fun j k : Fin 4 => Q.D8.metric.tensor i z
      (L (EuclideanSpace.basisFun (Fin 4) ℝ j))
      (L (EuclideanSpace.basisFun (Fin 4) ℝ k)))) =
      actualCoverMetricGram n (S.metricData.surfaceMetrics p)
        (S.metricData.normalConnections p) (L.symm z) := by
    ext j k
    exact normalD8_metric x d n S hS anchor hn Q i p a hi z _ _
  exact congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ =>
    actualNormalFullCoverOrientationSign S.completion n (S.atlas.charts p).chart (L.symm z) *
      Real.sqrt M.det) hgram

theorem normalDensity_same_D8 (i : Q.D7.native.Chart) (p : Completion.Surface d.disk)
    (a : retained949Domain x d n S p)
    (hi : Q.D7.charts.finite.index i = .inr (.inr (.inl ⟨p,a⟩))) (z : E4) :
    normalDensity x d n S hS hAb pos anchor hn Q hReduction i p a z =
      ((1/(8*Real.pi^2):ℝ) *
        quarterCurvatureSix x d n S hS hAb pos anchor hn Q hReduction i z
          (fun j => retained950NativeGauge (retained984Weight x d n S p a.val)
            (EuclideanSpace.basisFun (Fin 4) ℝ j))) /
        normalD8SignedVolume x d n S anchor hn Q i p a z := by
  rw [normalD8SignedVolume_eq x d n S hS anchor hn Q i p a hi]
  rfl

#print axioms normalD8_metric
#print axioms normalD8SignedVolume_eq
#print axioms normalDensity_same_D8
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P044NativeKadD8
