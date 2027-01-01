import SilentPhysicalDeck036
import RecoverSource036
import OrdinaryExtension036
import FlatDualColumn036
import RecoverTarget036
import FlatDeckIdentity036
import ClosedFormula
import ErasedTerm036
import SourceParallel036
import TangentZeros036
import ConeSlope036
import ClearSheet036
import TangentLocal036
import ActualFrameSplit036
noncomputable section


set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
set_option debug.skipKernelTC false
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 10600

open Set Filter Topology MeasureTheory
open scoped Topology ContDiff

namespace Knot036.Chart

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG02 Geometry.GG26CanonicalFibre GG28Construction
open P036OriginalTargetDensity P037SameWitness

universe u

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n) (w : Paired x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  {reducible : Bool → Prop}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
  (mu : Bool → ℝ)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion

local notation "A" => w.Q.D7.native
open P039OriginalChannelDensity
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion
open Knot036.Chains OX07 SC24 SC20Actual CategoryTheory
local notation "X₀" => ActualTwoCapAttachment x d S.completion

theorem physical_linear : isLinearAtlas (A) := by
  intro i j
  by_cases he : j = 0
  · subst j
    exact ⟨ContinuousLinearMap.id ℝ _,fun z hz => by k036_done (A).deck_zero i z hz⟩
  · exact ⟨turnBy ((A).order i) j,original_turn x d n S anchor hn w i j he⟩

def original_closed_comparison : OX04DRInput (A) (Knot036.Forms.original_lift w.Q.D7.laws) :=
  extend_prism w.Q.D7.laws (physical_linear x d n S anchor hn w) _

theorem all_original_cycles (u₀ : ((ordinarySSet (M:=X₀)).chainComplex rationalCoeff).homology 4) :
    ∃ z : ((nativeSSet (A)).chainComplex rationalCoeff).cycles 4,
      (((ordinarySSet (M:=X₀)).chainComplex rationalCoeff).homologyπ 4).hom
        (nativeCycleImage (A) 4 z) = u₀ :=
  native_four w.Q.D7.laws (physical_linear x d n S anchor hn w) u₀

#print axioms physical_linear
#print axioms original_closed_comparison
#print axioms all_original_cycles
end Knot036.Chart
end
