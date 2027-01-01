import P053KernelApplication
import ActualJacobian
import TwistedMatrix
import FixedColour
import ActualSix

set_option linter.unusedSectionVars false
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

private theorem skew_connected {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    (T : Y ≃ₗᵢ[ℝ] RGB) (C : Connection Y) (U : Set Plane)
    (hs : ContDiffOn ℝ ∞ C U)
    (hsk : ∀ z ∈ U, ∀ v p q, inner ℝ (C z v p) q + inner ℝ p (C z v q) = 0) :
    ContDiffOn ℝ ∞ (readConnection T C) U ∧
    ∀ z ∈ U, ∀ v, (readConnection T C z v).adjoint = -readConnection T C z v := by
  refine ⟨readConnection_smooth T C U hs,readConnection_skew T C U ?_⟩
  intro z hz v
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro p q
  change inner ℝ (-(C z v p)) q = inner ℝ p (C z v q)
  rw [inner_neg_left]
  exact neg_eq_of_add_eq_zero_right (hsk z hz v p q)

universe u

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n) (w : Paired x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)

local instance actualChartSpace : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance actualChartMeasurable : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance actualChartBorel : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance actualChartTopT2 : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion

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

def chartConnection (i : (A).Chart) : Connection RGB :=
  readConnection ((clr) i) ((cut) i)

local notation "cc" => chartConnection x d n S hS hAb pos anchor hn w hR

theorem connection_good (i : (A).Chart) :
    ContDiffOn ℝ ∞ ((cc) i) ((A).domain i) ∧
    ∀ z ∈ (A).domain i, ∀ v, (((cc) i z) v).adjoint = -((cc) i z) v := by
  p053_kernel_application (@skew_connected.{u} ((F) i) inferInstance inferInstance inferInstance)
    [((clr) i), ((cut) i), ((A).domain i),
     selectedCoefficients_smooth x d S hS hAb anchor hn w.Q.D7 i,
     selectedCoefficients_skew x d S hS hAb anchor hn w.Q.D7 i]

#print axioms chartConnection
#print axioms connection_good
end Knot036.Chart
end
