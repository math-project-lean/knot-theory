import TE09TangentSmooth
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE09ActualTangent
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualIncomingUnknotCollar001 SourceActualCapInteriorCollar
open SourceActualCapSphereCoordinates SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261029.ActualNegativeCollarDerivative
open KnotHolonomy.ContractRevision20261110.SourceOriginalAxisAmbientOrientation
open Geometry.GP01
open GP031045V2 GP031044Record GP031046 GP031047 GP031048 GP031049 GP031050 GP031051
open GP031045Divisor
open SourceActualSeifertCap SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
attribute [local instance] quotientTopology
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.Geometry.SurfaceLocalGeometry
open SourceActualTwoCapDivisor001 GP031045ReadbackV2 GP031052
open Geometry.GG02
open SourceActualIncomingBallNative001 SourceNativeComplexCover Incoming809
open GP031060
open Geometry.GG02.FieldTransport809 Geometry.GG02.NormalizedFamily809 Geometry.GG02.FullFamily809
open Geometry.GG06.Rescue809
open KnotHolonomy.FullContracts20261013.ASDGeometry
open GP031062 GP031063 Geometry.GG02.Outgoing809
open SourceCapBranchedCarrier SourceActualCapCyclicCover SourceActualCapNormalCharts
open GP031057 GP031059 GP031065 GP031061
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
  (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n)
  (D7 : GG07Data x d n S hn)

local instance : ChartedSpace TE09.Plane (OriginalSigma x d S.completion) :=
  originalSigmaChartedSpace x d S.completion
local instance : ChartedSpace KnotHolonomy.Dots.SharedGeometry.E4
    (ActualTwoCapAttachment x d S.completion) :=
  GP031066SharedAtlas.actualPieceChartedSpace x d S.completion
local instance : IsManifold 𝓘(ℝ, TE09.Plane) ∞ (OriginalSigma x d S.completion) :=
  (GP031067.actual_closed_surface_law x d n S).2.1

/-- The original GP03 orientation, retaining its exact original surface and all calibration laws. -/
def originalOrientation : SmoothOrientation (n := 2) (OriginalSigma x d S.completion) :=
  Classical.choose (GP03.actual x d n S hn D7).positiveOrientation

theorem originalOrientation_ray (y : OriginalSigma x d S.completion)
    (w : Fin 2 → TangentSpace 𝓘(ℝ, TE09.Plane) y) :
    0 < (originalOrientation x d n S hn D7).topForm y w ↔
      actualSigmaRay x d S.completion (actual_same_completion x d n S) y w :=
  (Classical.choose_spec (GP03.actual x d n S hn D7).positiveOrientation).1 y w

/-- Positive ordinary coordinates constructed on the literal original surface. -/
def baseAtlas : TE09.PositiveBaseAtlas (OriginalSigma x d S.completion) :=
  TE09.positiveBaseAtlas (originalOrientation x d n S hn D7)

/-- The actual original tangent fibers, with chart-derivative frames and positive transition maps. -/
def tangentAtlas : TE09.OrientedBundleAtlas
    (TangentSpace 𝓘(ℝ, TE09.Plane) : OriginalSigma x d S.completion → Type _) :=
  TE09.orientedTangentAtlas (originalOrientation x d n S hn D7)

theorem positive_chart_original_ray (i : (baseAtlas x d n S hn D7).Index)
    (y : OriginalSigma x d S.completion)
    (hy : y ∈ ((baseAtlas x d n S hn D7).chart i).1.source) :
    actualSigmaRay x d S.completion (actual_same_completion x d n S) y
      (fun k => (((baseAtlas x d n S hn D7).chart i).tangentFrame y).symm
        (EuclideanSpace.basisFun (Fin 2) ℝ k)) := by
  apply (originalOrientation_ray x d n S hn D7 y _).mp
  exact TE09.positiveBaseAtlas_calibrated (originalOrientation x d n S hn D7) i y hy

/-- Native total-space smoothness of a section of the literal original tangent bundle. -/
theorem tangent_section_smooth
    (s : ∀y : OriginalSigma x d S.completion, TangentSpace 𝓘(ℝ, TE09.Plane) y)
    (hs : (tangentAtlas x d n S hn D7).Smooth s) :
    ContMDiff 𝓘(ℝ, TE09.Plane) 𝓘(ℝ, TE09.Plane).tangent ∞ (TE09.tangentSectionMap s) :=
  TE09.orientedTangentAtlas_contMDiff_section (originalOrientation x d n S hn D7) s hs

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE09ActualTangent

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.TE09.orientedTangentAtlas
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.TE09ActualTangent.tangentAtlas
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.TE09ActualTangent.positive_chart_original_ray
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.TE09ActualTangent.tangent_section_smooth
