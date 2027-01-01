import ReferenceFields
import P044ReferenceAxis
import P044NativeSurface

/-! C0306-371, original PH04: original represented reference existence,
all-chart recovery of the actual GG32 native tensor, the complete physical
compensation, and uniqueness only after existence. Every field uses the
same original a, S, bundle, metric, measure, and canonical Fref choice. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open EndpointIndexContracts
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeOriginalSolutionCurvature
open KnotHolonomy.ContractRevision20261025 NativeNormalCurvatureGluing
open P044Recovery P044Compensated P044ReferenceAxis

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
local notation "OriginalA" => Knot036.ReferenceFields.OriginalSolution S.bundle S.adjoint S.atlas
  S.metricData.metric S.measure S.reference S.nativeAdjoint S.order
local notation "Fref" => Knot036.ReferenceFields.referenceCurvature S.bundle S.adjoint S.atlas S.metricData.metric
  S.measure S.reference S.nativeAdjoint S.order

/-- The theta-defined original global surface scalar is identified with
its actual projected ambient-minus-normal compensation for each late
original solution, after that solution supplies represented existence. -/
theorem native_original_eq_reference (a : OriginalA) :
    P044NativeSurface.nativeOriginalSurfaceCurvature x d n S hS =
      referenceAxisCurvature S hS := by
  funext p
  apply ContinuousMultilinearMap.ext
  intro v
  rw [P044NativeSurface.nativeOriginalSurfaceCurvature_apply]
  exact coverTensor_axis_readback S hS (Fref a)
    (Knot036.ReferenceFields.referenceCurvature_represents S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint S.order a)
    p p (S.atlas.covers_surface p) v

/-- The complete original PH04 contract. The two axis constructions are
not inputs: the actual recovered tensor and physical compensated surface
form are fixed definitions, and their existence/readback is proved. -/
structure PH04Data : Prop where
  represented : ∀ a : OriginalA,
    ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val (Fref a)
  offAxisReadback : ∀ (a : OriginalA) (s : Completion.Surface d.disk)
    (z : OffAxisSource (G := S.completion) n (S.atlas.charts s).chart) (v w : Model 4),
    Geometry.GG32Original.retainedBilinear S hS s z.val v w =
      (S.atlas.charts s).fiberIsometry z
        (Fref a (coverPoint n (S.atlas.charts s).chart z)
          ![coverTangent n (S.atlas.charts s).chart z v,
            coverTangent n (S.atlas.charts s).chart z w])
  axisExists : ∀ a : OriginalA,
    AxisCurvatureRelation S (Fref a) (referenceAxisCurvature S hS)
  allChartReadback : ∀ (a : OriginalA) (s p : Completion.Surface d.disk)
    (hp : Completion.surfaceMap d.disk p ∈ (S.atlas.charts s).chart.chart.target),
    letI := S.completion.ambientCharts
    letI := S.completion.surfaceCharts
    let coord := fun r : Completion.Surface d.disk =>
      (S.atlas.charts s).chart.chart.symm (Completion.surfaceMap d.disk r)
    ∀ (v w : TangentSpace (𝓡 2) p),
      modelMatrix (Geometry.GG32Original.retainedBilinear S hS s (coord p)
        (mfderiv (𝓡 2) 𝓘(ℝ, Model 4) coord p v)
        (mfderiv (𝓡 2) 𝓘(ℝ, Model 4) coord p w)) 0 0 =
          referenceAxisCurvature S hS p ![v,w]
  nativeAxisMatch : ∀ a : OriginalA,
    P044NativeSurface.nativeOriginalSurfaceCurvature x d n S hS =
      referenceAxisCurvature S hS
  physicalCompensation : ∀ p : Completion.Surface d.disk,
    letI := S.completion.surfaceCharts
    ∀ v : Fin 2 → TangentSpace (𝓡 2) p,
      referenceAxisCurvature S hS p v =
        Complex.I * ((physicalSurfaceProjectedCurvature S hS p v -
          x.omega * actualNormalCurvature S p v : ℝ) : ℂ)
  uniqueAfterExistence : ∀ (a : OriginalA) (Omega : SurfaceCurvature S.completion),
    AxisCurvatureRelation S (Fref a) Omega → Omega = referenceAxisCurvature S hS

def PH04Data.ofOriginal : PH04Data x d n S hS where
  represented := Knot036.ReferenceFields.referenceCurvature_represents S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference S.nativeAdjoint S.order
  offAxisReadback := P044Reference.original_reference_retained_readback S hS
  axisExists := original_reference_axis_relation S hS
  allChartReadback := fun a => retainedBilinear_axis_readback S hS (Fref a)
    (Knot036.ReferenceFields.referenceCurvature_represents S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint S.order a)
  nativeAxisMatch := native_original_eq_reference x d n S hS
  physicalCompensation := referenceAxisCurvature_apply S hS
  uniqueAfterExistence := original_axis_eq_reference S hS

/-- The literal original PH04 producer. -/
theorem original_axis_reference_match : PH04Data x d n S hS := PH04Data.ofOriginal x d n S hS

#print axioms native_original_eq_reference
#print axioms PH04Data.ofOriginal
#print axioms original_axis_reference_match
end KnotHolonomy.ContractRevision20261117.SourceForward0306
