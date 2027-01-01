import GP031061ActualSigmaPositiveFrameExistsV3
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031061
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031042RadialV2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031042Band
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043Outgoing
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043OverlapV2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031044Record
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045Divisor
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031046
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031047
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031048
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031049
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031050
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031051
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031052
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031053
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031054
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031055

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031056

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031058

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031059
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
open Geometry.GP01
open SourceActualSeifertCap SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open SourceUnknotNormalCoordinates
open Geometry.GG01.IncomingSign
open KnotHolonomy.Dots.Development.FlatCorrespondence
local notation "J" => SurfaceAngleTimeModel
local notation "RP" => 𝓘(ℝ,ℝ×ℝ)


local notation "V2" => EuclideanSpace ℝ (Fin 2)
local notation "I2" => 𝓡 2


open KnotHolonomy.Geometry.SurfaceLocalGeometry

open Filter Topology
open scoped Topology
set_option quotPrecheck false
local notation "S" => (sourceCapSurface x).core.carrier
local notation "SC" => OpenPartialHomeomorph S HalfPlane





open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
def planeAreaForm : Plane [⋀^Fin 2]→L[ℝ] ℝ :=
  let A := cartesianArea.compLinearMap planeXY
  { toContinuousMultilinearMap := { toMultilinearMap:=A.toMultilinearMap
                                    cont:= by
                                      change Continuous (fun w : Fin 2→Plane=> cartesianArea (fun i => planeXY (w i)))
                                      simp_rw [cartesianArea_value]
                                      unfold planeXY
                                      fun_prop }
    map_eq_zero_of_eq' := A.map_eq_zero_of_eq' }
theorem planeAreaForm_apply (w : SigmaFrame) : planeAreaForm w=cartesianArea (fun i=>planeXY (w i)) := rfl
def signedPlaneOrientation (r : ℝ) (hr : r≠0) : SmoothOrientation (n:=2) Plane where
  topForm := fun _=>r • planeAreaForm
  nonvanishing _ := by
    intro he
    have eq := congrArg (fun A : Plane [⋀^Fin 2]→L[ℝ] ℝ=>A (signedPlaneTest 1)) he
    simpa [ContinuousAlternatingMap.smul_apply,planeAreaForm_apply,signedPlaneTest_value] using (show False from by
      have hz : r*1=0 := by simpa [ContinuousAlternatingMap.smul_apply,smul_eq_mul,planeAreaForm_apply,signedPlaneTest_value] using (show (r • planeAreaForm) (signedPlaneTest 1)= (0:ℝ) from eq)
      exact hr (by simpa using hz))
  coefficients_smooth a := by
    have hm (z : Plane) : (mfderiv I2 I2 (⇑(extChartAt I2 a).symm) z : Plane →L[ℝ] Plane) = ContinuousLinearMap.id ℝ Plane := mfderiv_id
    have cc (z : Plane) : chartFrame a z=(fun i=>EuclideanSpace.basisFun (Fin 2) ℝ i) := by funext i; unfold chartFrame; rw [hm]; rfl
    refine (contDiffOn_const (c:=(r • planeAreaForm) (fun i=>EuclideanSpace.basisFun (Fin 2) ℝ i))).congr ?_
    intro z hz; rw [cc]; rfl
#print axioms signedPlaneOrientation
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031061
