import P030PH01RetainedSix
import P026GG31RetainedReadback

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 20000
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
open Set Function MeasureTheory Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P030Original
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceNativeAdjointTrace
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus
  NativeWeakCurvatureConstruction NativeAdjointModelIdentification NativeSharpCommutatorBound
open ASDNormalConventions ASDCharacteristicNumbers
open P026OriginalContext GG28Construction P026Connection P026Hodge
open Geometry.GG02.NormalizedFamily809 Geometry.GG02.Reentry983 Geometry.GG02.Reentry984
open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809 Geometry.GG13Physical
open KnotHolonomy.Dots.Development.SingularAnalysis SU2HilbertTrace
open KnotHolonomy.Analysis.SU2AngularConnection

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
variable (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
local notation "P" => P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction
local notation "F" => selectedFibre x d n S hS hAb anchor hn Q.D7
local notation "E" => selectedCoordinates x d n S hS hAb anchor hn Q.D7



open KnotHolonomy.ContractRevision20261029.NativeCurvatureTraceFourForm
open KnotHolonomy.ContractRevision20261020
open NativeNormalCoverTangentBasis NativeReferenceCoverEnergy NativeNormalCoverLeviCivita
open NativeNormalCoverMetricRegularity
open NativeMetricCoordinates

/-- The exact D7 retained normalized coordinates feed the same original
retained covering tangent map; this is a basis, not a selected frame axiom. -/
def retainedOriginalPhysicalBasis
    (p : Completion.Surface d.disk) (a : retained949Domain x d n S p)
    (z : OffAxisSource (G := S.completion) n (S.atlas.charts p).chart) :
    Module.Basis (Fin 4) ℝ
      (TangentSpace (𝓡 4) (coverPoint n (S.atlas.charts p).chart z)) :=
  let L := retained950NativeGauge (retained984Weight x d n S p a.val)
  let D := LinearEquiv.ofBijective (coverTangent n (S.atlas.charts p).chart z).toLinearMap
    (actualAtlasCoverTangent_bijective S hS p z)
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map (L.symm.toLinearEquiv.trans D)

theorem retainedOriginalPhysicalBasis_apply
    (p : Completion.Surface d.disk) (a : retained949Domain x d n S p)
    (z : OffAxisSource (G := S.completion) n (S.atlas.charts p).chart) (j : Fin 4) :
    retainedOriginalPhysicalBasis x d n S hS p a z j =
      coverTangent n (S.atlas.charts p).chart z
        ((retained950NativeGauge (retained984Weight x d n S p a.val)).symm
          (EuclideanSpace.basisFun (Fin 4) ℝ j)) := rfl

/- Independently compare the literal D8 metric, not any old replacement
metric, on both tangent slots of that same original point and basis. -/
include hS in
theorem retainedD8_metric_on_true_tangents
    (i : Q.D7.native.Chart) (p : Completion.Surface d.disk)
    (a : retained949Domain x d n S p)
    (hi : Q.D7.charts.finite.index i = .inr (.inr (.inl ⟨p,a⟩)))
    (z : OffAxisSource (G := S.completion) n (S.atlas.charts p).chart) (u v : E4) :
    let L := retained950NativeGauge (retained984Weight x d n S p a.val)
    Q.D8.metric.tensor i (L z.val) u v =
      S.metricData.metric.tensor (coverPoint n (S.atlas.charts p).chart z)
        (coverTangent n (S.atlas.charts p).chart z (L.symm u))
        (coverTangent n (S.atlas.charts p).chart z (L.symm v)) := by
  let L := retained950NativeGauge (retained984Weight x d n S p a.val)
  have hD8 := P026SelectedDerivative.retained_metric_read x d S hS hn Q.g Q.D7 Q.D8
    i p a hi (L z.val) u v
  dsimp only [P026SelectedDerivative.retainedOriginalGauge] at hD8
  rw [L.symm_apply_apply z.val] at hD8
  exact hD8.trans ((actualAtlasCover_metric S hS p z (L.symm u) (L.symm v)).symm)

def retainedD8Gram (i : Q.D7.native.Chart) (p : Completion.Surface d.disk)
    (a : retained949Domain x d n S p)
    (z : OffAxisSource (G := S.completion) n (S.atlas.charts p).chart) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  let L := retained950NativeGauge (retained984Weight x d n S p a.val)
  Matrix.of (fun j k => Q.D8.metric.tensor i (L z.val)
    (EuclideanSpace.basisFun (Fin 4) ℝ j) (EuclideanSpace.basisFun (Fin 4) ℝ k))

theorem retainedD8Gram_eq_actualPhysical
    (i : Q.D7.native.Chart) (p : Completion.Surface d.disk) (a : retained949Domain x d n S p)
    (hi : Q.D7.charts.finite.index i = .inr (.inr (.inl ⟨p,a⟩)))
    (z : OffAxisSource (G := S.completion) n (S.atlas.charts p).chart) :
    (NativeMetricCoordinates.actualMetricBilinear S.metricData.metric (coverPoint n (S.atlas.charts p).chart z)).toMatrix
      (retainedOriginalPhysicalBasis x d n S hS p a z) =
        retainedD8Gram x d n S anchor hn Q i p a z := by
  ext j k
  simp only [LinearMap.BilinForm.toMatrix_apply, retainedOriginalPhysicalBasis_apply]
  exact (retainedD8_metric_on_true_tangents x d n S hS anchor hn Q i p a hi z
    (EuclideanSpace.basisFun (Fin 4) ℝ j) (EuclideanSpace.basisFun (Fin 4) ℝ k)).symm

/-- This normalized chart volume takes the sign from the ORIGINAL physical
top alternating form on the true transported basis, never a presumed +1. -/
def retainedD8SignedVolume (i : Q.D7.native.Chart) (p : Completion.Surface d.disk)
    (a : retained949Domain x d n S p)
    (z : OffAxisSource (G := S.completion) n (S.atlas.charts p).chart) : ℝ :=
  nativeScalarOrientationSign
      (orientationForm S.completion (coverPoint n (S.atlas.charts p).chart z)
        (retainedOriginalPhysicalBasis x d n S hS p a z)) *
      Real.sqrt (retainedD8Gram x d n S anchor hn Q i p a z).det

/-- The selected native signed denominator is exactly the original
physical metric volume on that same genuine basis. -/
theorem retainedD8SignedVolume_eq_original
    (i : Q.D7.native.Chart) (p : Completion.Surface d.disk) (a : retained949Domain x d n S p)
    (hi : Q.D7.charts.finite.index i = .inr (.inr (.inl ⟨p,a⟩)))
    (z : OffAxisSource (G := S.completion) n (S.atlas.charts p).chart) :
    retainedD8SignedVolume x d n S hS anchor hn Q i p a z =
      nativeHodgeBasisVolume S.completion S.metricData.metric
        (coverPoint n (S.atlas.charts p).chart z)
        (retainedOriginalPhysicalBasis x d n S hS p a z) := by
  rw [nativeHodgeBasisVolume_eq_signedDensity,
    retainedD8Gram_eq_actualPhysical x d n S hS anchor hn Q i p a hi z] <;> rfl

def retainedPH01SignedDensity (i : Q.D7.native.Chart) (p : Completion.Surface d.disk)
    (a : retained949Domain x d n S p)
    (z : OffAxisSource (G := S.completion) n (S.atlas.charts p).chart) : ℝ :=
  let L := retained950NativeGauge (retained984Weight x d n S p a.val)
  ((1 / (8 * Real.pi^2) : ℝ) *
    quarterCurvatureSix x d n S hS hAb pos anchor hn Q hReduction i (L z.val)
      (EuclideanSpace.basisFun (Fin 4) ℝ)) /
    retainedD8SignedVolume x d n S hS anchor hn Q i p a z

/-- First retained physical PH01 application: actual original D32 quarter
curvature sum divided by the signed actual D8 Gram volume equals the same
represented S.reference's kappa density at its literal coverPoint. -/
theorem retainedPH01SignedDensity_eq_reference
    (Fref : ASDClosedGraph.TwoForm S.bundle)
    (hFref : ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val Fref)
    (i : Q.D7.native.Chart) (p : Completion.Surface d.disk)
    (a : retained949Domain x d n S p)
    (hi : Q.D7.charts.finite.index i = .inr (.inr (.inl ⟨p,a⟩)))
    (z : OffAxisSource (G := S.completion) n (S.atlas.charts p).chart)
    (hz : retained950NativeGauge (retained984Weight x d n S p a.val) z.val ∈ Q.D7.native.domain i) :
    retainedPH01SignedDensity x d n S hS hAb pos anchor hn Q hReduction i p a z =
      ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric Fref
        (coverPoint n (S.atlas.charts p).chart z) := by
  let B := retainedOriginalPhysicalBasis x d n S hS p a z
  have hbas : (B : Fin 4 → TangentSpace (𝓡 4) (coverPoint n (S.atlas.charts p).chart z)) =
      (fun j => coverTangent n (S.atlas.charts p).chart z
        ((retained950NativeGauge (retained984Weight x d n S p a.val)).symm
          (EuclideanSpace.basisFun (Fin 4) ℝ j))) :=
    funext (retainedOriginalPhysicalBasis_apply x d n S hS p a z)
  have huv := quarterCurvatureSix_retained_physical x d n S hS hAb pos anchor hn Q hReduction
      Fref hFref i p a hi z hz (EuclideanSpace.basisFun (Fin 4) ℝ)
  dsimp only at huv
  rw [← hbas] at huv
  have hm := retainedD8Gram_eq_actualPhysical x d n S hS anchor hn Q i p a hi z
  have ho := curvatureKappaDensity_any_basis S.bundle S.metricData.metric Fref
      (coverPoint n (S.atlas.charts p).chart z) B
  symm
  exact ho.trans (by
    unfold physicalCurvatureC2FourForm retainedPH01SignedDensity retainedD8SignedVolume
    simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, huv, ← hm] <;> rfl)

#print axioms retainedOriginalPhysicalBasis
#print axioms retainedD8_metric_on_true_tangents
#print axioms retainedD8Gram_eq_actualPhysical
#print axioms retainedD8SignedVolume_eq_original
#print axioms retainedPH01SignedDensity_eq_reference
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P030Original
