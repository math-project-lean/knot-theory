import SelectedChartCurvatureOfCoefficients
noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 11000

open Set
open Filter
open Topology
open MeasureTheory
open scoped ContDiff Topology BigOperators

namespace Knot036.Chart

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013
open FloerObjects
open ASDGeometry
open ASDAdjoint
open ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts
open SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110
open SourceActualTwoCapGluing001
open SourceActualTwoCapCompact001
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG02
open Geometry.GG26CanonicalFibre
open GG28Construction
open P037SameWitness
open NativeFiniteJets

universe u

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n) (w : Paired x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)

attribute [local instance] actualChartSpace actualChartMeasurable actualChartBorel actualChartTopT2
local notation "Q" => w.Q
local notation "A" => w.Q.D7.native
local notation "F" => selectedFibre x d n S hS hAb anchor hn w.Q.D7
local notation "N" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "H" => P030ExactHodge.originalSelectedHodge x d n S hS hAb anchor hn w.Q
local notation "g" => w.Q.D8.metric
local notation "Conn" => Analytic.W04.originalConnection x d n S hS hAb anchor hn w.Q
local notation "SI" => P038Geometry.originalPhysicalSourceInverse x d n S hS hAb pos anchor hn w.Q hR
local notation "PT" => P038Geometry.originalPhysicalTarget x d n S hS hAb pos anchor hn w.Q hR
local notation "TF" => P038Geometry.originalTargetFrame x d n S hS hAb pos anchor hn w.Q hR
local notation "Pr" => P038Commutator.originalPrimal x d n S hS hAb pos anchor hn w.Q hR
local notation "Sym" => P038Commutator.originalSymbol x d n S hS hAb pos anchor hn w.Q hR
local notation "L" => chartOp x d n S hS hAb pos anchor hn w hR

open Gaussian
local notation "PS" => P038Geometry.originalPhysicalSource x d n S hS hAb pos anchor hn w.Q hR
local notation "clr" => Geometry.GG37.nativeColour (A) (F) (N).D28.native


open P026Connection
open P030Original
local notation "cut" => P026Connection.selectedCoefficients x d S hS hAb anchor hn w.Q.D7

local notation "cc" => chartConnection x d n S hS hAb pos anchor hn w hR

private theorem six_first_column (p : Fin 6) :
    unit (diracPairFirst p) = EuclideanSpace.basisFun (Fin 4) ℝ (pairFirst p) := by
  rw [EuclideanSpace.basisFun_apply]
  fin_cases p <;> rfl

private theorem six_second_column (p : Fin 6) :
    unit (diracPairSecond p) = EuclideanSpace.basisFun (Fin 4) ℝ (pairSecond p) := by
  rw [EuclideanSpace.basisFun_apply]
  fin_cases p <;> rfl

private theorem six_field_columns (C : Connection RGB) (z v w a b : Plane)
    (hv : v = a) (hw : w = b) :
    colourMatrix (connectionField C z v w) = colourMatrix (connectionField C z a b) := by
  rw [hv, hw]

def chart_six (i : (A).Chart) (z : Plane) (hz : z ∈ (A).domain i) (p : Fin 6) :=
  let R := P038Geometry.actualTangentFrameCLE (g) i z
  let D := P038Geometry.actualTangentFrame (g) i z
  let h := (actual_jacobian x d n S anchor hn w.Q i z hz).2.1
  let hl := (congrArg R (six_first_column p)).trans (h (pairFirst p))
  let hr := (congrArg R (six_second_column p)).trans (h (pairSecond p))
  let hf := six_field_columns ((cc) i) z _ _ _ _ hl hr
  let hcurv := chart_curvature x d n S hS hAb pos anchor hn w hR i z hz
    (D (pairFirst p)) (D (pairSecond p))
  hf.trans ((congrArg colourMatrix hcurv).trans (colourMatrix_recolour ((clr) i) _))

#print axioms chart_six
end Knot036.Chart
end
