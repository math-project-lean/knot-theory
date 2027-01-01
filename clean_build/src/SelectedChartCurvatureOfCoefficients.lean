import P053KernelApplication
import SelectedChartConnectionOfCoefficients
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

private theorem curvature_coeff_read {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    (T : Y ≃ₗᵢ[ℝ] RGB) (C : Connection Y) (U : Set Plane)
    (hu : IsOpen U) (hs : ContDiffOn ℝ ∞ C U)
    (z : Plane) (hz : z ∈ U) (v w : Plane) (L : Y →L[ℝ] Y)
    (he : ∀ p, L p = connectionField C z v w p) :
    connectionField (readConnection T C) z v w = recolour T L := by
  have hd := (hs.contDiffAt (hu.mem_nhds hz)).differentiableAt (by simp)
  exact (readConnection_curvature T C z hd v w).trans
    (congrArg (recolour T) (ContinuousLinearMap.ext (fun p => (he p).symm)))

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

def chart_curvature (i : (A).Chart) (z : Plane) (hz : z ∈ (A).domain i)
    (v u : Plane) :=
  curvature_coeff_read ((clr) i) ((cut) i) ((A).domain i) ((A).domain_open i)
    (selectedCoefficients_smooth x d S hS hAb anchor hn w.Q.D7 i) z hz v u
    (selectedAdjoint x d n S hS hAb pos anchor hn w.Q hR i
       ((N).D32.curvature i z ![v,u])).toContinuousLinearMap
    (GG32Data.dA_wedge_A (N).D32 i z hz v u)

#print axioms chart_curvature
end Knot036.Chart
end
