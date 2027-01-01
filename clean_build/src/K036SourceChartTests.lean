import K036ExplicitApplication
import Synthesis
import SourceMatch
import ClosedTargetFrame
import BothSlices

set_option linter.unusedSectionVars false

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option debug.skipKernelTC false
set_option maxHeartbeats 2150000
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
open Geometry.GG02 Geometry.GG26CanonicalFibre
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
local notation "CC" => P043N01CompactReceiver.compactChannel x d n S hS hAb pos anchor hn w hphi mu hR
local notation "inv" => P038Geometry.originalPhysicalSourceInverse x d n S hS hAb pos anchor hn w.Q hR


open P043NativeChannelCores P039OriginalChannelDensity

local notation "V12" => (EuclideanSpace ℝ (Fin 12))
local notation "ν" a:arg => volume.restrict ((A).domain a)
local notation "input" => (CC).sourceInsertion 0
local notation "Space" => (CC).SourceSpace 0
local notation "Core" => (CC).SourceCore
local notation "rows" => srcRows x d n S hS hAb pos anchor hn w hR hphi mu
local notation "slice" => source_slice x d n S hS hAb pos anchor hn w hR hphi mu
-- Resolve the Hilbert-space instances on a variable channel.  In the
-- concrete applications below only the domain, maps and vectors change.
section
universe p q
variable (D : OriginalNativeAnalyticChannel.{p,q}) (U : Set E4)
attribute [local instance] P043OriginalCompletionInstances.nativeSourceComplete

private abbrev srcSynthesisAt
    (R : D.SourceSpace 0 →L[ℝ] Lp V12 2 (volume.restrict U)) :
    Lp V12 2 (volume : Measure E4) →L[ℝ] D.SourceSpace 0 :=
  synthesis volume U R

private abbrev srcBoundsAt
    (R : D.SourceSpace 0 →L[ℝ] Lp V12 2 (volume.restrict U))
    (P : Lp V12 2 (volume : Measure E4) →L[ℝ] D.SourceSpace 0) : Prop :=
  ‖R‖ ≤ 1 ∧ ‖P‖ ≤ 1

private theorem srcBoundsOfRead
    (R : D.SourceSpace 0 →L[ℝ] Lp V12 2 (volume.restrict U)) (h : ‖R‖ ≤ 1) :
    srcBoundsAt D U R (srcSynthesisAt D U R) :=
  ⟨h, synthesis_bound volume U R h⟩

private abbrev srcReadAt
    (R : D.SourceSpace 0 →L[ℝ] Lp V12 2 (volume.restrict U))
    (a : D.SourceSpace 0) (f : E4 → V12) : Prop :=
  (R a : E4 → V12) =ᵐ[volume.restrict U] f

private abbrev srcTestAt
    (P : Lp V12 2 (volume : Measure E4) →L[ℝ] D.SourceSpace 0)
    (a : D.SourceSpace 0) (b : Lp V12 2 (volume : Measure E4))
    (f v : E4 → V12) : Prop :=
  Integrable (fun z => inner ℝ (f z) (v z)) (volume.restrict U) ∧
    inner ℝ a (P b) = ∫ z in U, inner ℝ (f z) (v z)

private theorem srcTestOfRead
    (R : D.SourceSpace 0 →L[ℝ] Lp V12 2 (volume.restrict U))
    (a : D.SourceSpace 0) (b : Lp V12 2 (volume : Measure E4))
    (f v : E4 → V12) (hf : srcReadAt D U R a f)
    (hv : (b : E4 → V12) =ᵐ[volume.restrict U] v) :
    srcTestAt D U (srcSynthesisAt D U R) a b f v :=
  synthesis_test volume U R a b f v hf hv

end

def srcRead (i : (A).Chart) := Classical.choose (slice i)
local notation "read" => srcRead x d n S hS hAb pos anchor hn w hR hphi mu

def srcPut (i : (A).Chart) :=
  k036_call (srcSynthesisAt (CC)) [(A).domain i, read i]
local notation "put" => srcPut x d n S hS hAb pos anchor hn w hR hphi mu

theorem src_bound (i : (A).Chart) :
    k036_call (srcBoundsAt (CC)) [(A).domain i, read i, put i] := by
  k036_bind (srcBoundsOfRead (CC)) from_slots
    [(A).domain i, read i, (Classical.choose_spec (slice i)).1]

theorem src_read (i : (A).Chart) (s : Core) :
    k036_call (srcReadAt (CC))
      [(A).domain i, read i, k036_call (input) [s], k036_call (rows) [i, s]] := by
  k036_bind (Classical.choose_spec (slice i)).2.1 from_slots [s]

theorem src_test (i : (A).Chart) (s : Core) (b : Lp V12 2 (volume : Measure E4))
    (v : E4 → V12) (hv : (b : E4 → V12) =ᵐ[ν i] v) :
    k036_call (srcTestAt (CC))
      [(A).domain i, put i, k036_call (input) [s], b, k036_call (rows) [i, s], v] := by
  have hf := k036_call (src_read x d n S hS hAb pos anchor hn w hR hphi mu) [i, s]
  k036_bind (srcTestOfRead (CC)) from_slots
    [(A).domain i, read i, k036_call (input) [s], b, k036_call (rows) [i, s], v, hf, hv]

#print axioms srcRead
#print axioms srcPut
#print axioms src_bound
#print axioms src_read
#print axioms src_test
end Knot036.Chart
end
