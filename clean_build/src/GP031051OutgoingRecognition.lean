import GP031051OutgoingInverse
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031051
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
local notation "V4" => KnotHolonomy.Dots.SharedGeometry.E4
local notation "V3" => EuclideanSpace ℝ (Fin 3)
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031044Record
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031046
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031047
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031048
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031049
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031050
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045Divisor
open SourceActualSeifertCap SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)


open SourceActualCapAttachment

open KnotHolonomy.Geometry.SurfaceLocalGeometry
open Manifold
open scoped Manifold ContDiff
local notation "IP" => 𝓘(ℝ,Plane)

local notation "I4" => 𝓘(ℝ,V4)

theorem outgoingOriginalXRecognition {E T Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace T] (J : ModelWithCorners ℝ E T) [TopologicalSpace Z] [ChartedSpace T Z]
    (P : GP01Data x d G) (h : Z → outgoingParameterOpen x d) (hc : Continuous h)
    (hs : letI := actualPieceChartedSpace x d G
          ContMDiff J I4 ∞ (fun z => (pushedOutgoingToFull x d G (h z)).val)) :
    ContMDiff J boundaryModel ∞ h := by
  let := actualPieceChartedSpace x d G
  let := actualOrdinaryIsManifold x d G P
  let e := outgoingPieceDiffeomorph x d G P
  let f := outgoingParameterToCap x d
  have hp : ContMDiff J I4 ∞ (fun z => e (f (h z))) := (ContMDiff.subtypeVal_comp_iff _ _).mp hs
  have hr : ContMDiff J I4 ∞ (fun z => f (h z)) := by
    have H := e.symm.contMDiff.comp hp
    simpa only [Function.comp_def,Diffeomorph.symm_apply_apply] using H
  have he : ContMDiff J I4 ∞ (fun z => (sourceCap x d).map (h z).val) := contMDiff_subtype_val.comp hr
  apply (ContMDiff.subtypeVal_comp_iff _ _).mp
  exact fun z => outgoingSmoothRecognition x d J h z hc.continuousAt (he z)
#print axioms outgoingOriginalXRecognition
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031051
