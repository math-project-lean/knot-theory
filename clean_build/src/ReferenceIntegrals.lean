import ReferenceFields
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Heat.PH02
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Heat.PH06

/-! The original ambient density, signed surface integral and axis relation
for the same actual E21 solution and the same paired physical data. -/

noncomputable section

namespace Knot036.ReferenceIntegrals

open Set Function Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDSectors
open EndpointIndexContracts ASDNormalConventions ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceOpenCollarGluing SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open SourceActualTwoCapShrunkCover
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open P037SameWitness P044SurfaceExtension P044CompactSource P044GlobalColour
open P044Compensated P044CompactIntegral P044SurfaceParents P044Retained
open GP031045V2 GP031047 GP031050
open _root_.Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

universe u

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (pos : PositiveNormalConvention S) (anchor : Circle)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance : MeasurableSpace (Completion.Ambient d.disk) := borel _
local instance : BorelSpace (Completion.Ambient d.disk) := ⟨rfl⟩
local instance : MeasurableSpace (Complement S.completion) := borel _
local instance : BorelSpace (Complement S.completion) := ⟨rfl⟩
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ChartedSpace (EuclideanHalfSpace 2) (PuncturedSource d.disk) :=
  puncturedSource_chartedSpace d.disk

variable (paired : Paired x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)

local notation "ActualA" => KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S
local notation "Fref" => KnotHolonomy.ContractRevision20261021.ActualSolutionCurvature.referenceCurvature S
local notation "Kref" => fun a => ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric (Fref a)
local notation "Q" => paired.Q
local notation "Kad" => P044NativeKad.k_ad x d n S hS hAb pos anchor hn Q hReduction
local notation "Omega" => referenceAxisCurvature S hS
local notation "chern" => chernForm x d n S hS hAb
local notation "signedIntegral" => integral_Sigma x d n S chern

local notation "AmbientIntegral[" a "]" =>
  (Integrable Kad (Q).mu ∧ Integrable (Kref a) S.measure ∧
    (∫ y, Kad y ∂(Q).mu) = ∫ q, Kref a q ∂S.measure)

local notation "SignedSurfaceIntegral" =>
  (IntegrableForm x d n S chern ∧
    SurfaceIntegrability S.completion Omega ∧
    C x d n S hS hAb = signedIntegral ∧
    signedIntegral = fullSurfaceMonopoleIntegral S.completion Omega / 2 ∧
    signedIntegral =
      ((∫ p, monopoleDensity S.completion Omega p ∂properSourceAreaMeasure d.disk) +
        (∫ z in endParameterRegion, endMonopoleDensity S.completion Omega false z) +
        (∫ z in endParameterRegion, endMonopoleDensity S.completion Omega true z)) / 2)

/-- PH02 for the represented reference curvature of the actual solution. -/
theorem ambient (a : ActualA) : AmbientIntegral[a] :=
  _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.reference_ambient_integral
    x d n hn S hS hAb pos anchor paired hReduction (ReferenceFields.ofActual S a)

section Surface
attribute [local instance] quotientTopology

include hn pos anchor paired hReduction in
/-- PH06 with the core integral and both signed end integrals. -/
theorem surface (a : ActualA) : SignedSurfaceIntegral :=
  _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.signed_full_surface_integral
    x d n hn S hS hAb pos anchor paired hReduction (ReferenceFields.ofActual S a)

end Surface

/-- PH04 existence for the same actual represented reference curvature. -/
theorem axis (a : ActualA) : AxisCurvatureRelation S (Fref a) Omega :=
  @_root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.PH04Data.axisExists
    x d n S hS
    (_root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.PH04Data.ofOriginal
      x d n S hS)
    (ReferenceFields.ofActual S a)

/-- A represented axis form agrees with the same PH04 reference axis. -/
theorem axis_unique (a : ActualA) (omegaAxis : SurfaceCurvature S.completion)
    (hAxis : AxisCurvatureRelation S (Fref a) omegaAxis) : omegaAxis = Omega :=
  @_root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.PH04Data.uniqueAfterExistence
    x d n S hS
    (_root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.PH04Data.ofOriginal
      x d n S hS)
    (ReferenceFields.ofActual S a) omegaAxis hAxis

section ReferenceData
attribute [local instance] quotientTopology

/-- The three physical conclusions specialized to one late actual solution. -/
theorem reference_data (a : ActualA) :
    AmbientIntegral[a] ∧ SignedSurfaceIntegral ∧ AxisCurvatureRelation S (Fref a) Omega :=
  ⟨ambient x d n hn S hS hAb pos anchor paired hReduction a,
    surface x d n hn S hS hAb pos anchor paired hReduction a,
    axis x d n S hS a⟩

end ReferenceData

end Knot036.ReferenceIntegrals
