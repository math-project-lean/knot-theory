import K036ExplicitApplication
import PointPDE036
import RecoverSource036
import RecoverTarget036
import SilentPhysicalNatural036
import NaturalFrame036
import ClearSheet036
import ReadTangent036
import AreaDomain036
import SilentSourceParallel036
import FlatActualModelRow036
import FlatActualHeat036
import ReadFlatHarmonic036

set_option linter.unusedSectionVars false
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

namespace Knot036.Clear
open Knot036.Chart Knot036.Trivial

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
local notation "CC" => clearChannel x d n S hS hAb pos anchor hn w hR hphi mu
local notation "F" => selectedFibre x d n S hS hAb anchor hn w.Q.D7
local notation "R₀" => (clearTensor x d n S hS hAb pos anchor hn w hR).ordered 0
local notation "R₂" => (clearTensor x d n S hS hAb pos anchor hn w hR).alternating 2


open NativeFiniteJets NativeInvariantSmoothing
local notation "T" => P038Geometry.originalPhysicalTarget x d n S hS hAb pos anchor hn w.Q hR
local notation "BL" => clearLaws x d n S hS hAb pos anchor hn w hR hphi mu
local notation "P" => k036_call (Knot036.NativeGraph.plain (CC)) [(BL)]
local notation "rt" => flat_tgtRows x d n S hS hAb pos anchor hn w hR hphi mu

open P043NativeChannelCores
attribute [local instance] P043OriginalCompletionInstances.nativeSourceComplete
  P043OriginalCompletionInstances.nativeTargetComplete
local notation "src" => flat_srcPut x d n S hS hAb pos anchor hn w hR hphi mu
local notation "tgt" => flat_tgtPut x d n S hS hAb pos anchor hn w hR hphi mu
local notation "piece" => k036_call (Knot036.NativeGraph.graphPiece (CC)) [(P)]
local notation "F0" => (fun j => NativeOrdered 4 0 ((F) j))
local notation "F2" => (fun j => NativeAlternating 4 2 ((F) j))
local notation "RT" => _root_.P038.NativeProductTransport.transport (A) F0 F2
  (R₀).toNativeLinearTransport (R₂).toNativeLinearTransport

open P039OriginalChannelDensity
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion

local notation "grid" => flat_actual_row x d n S hS hAb pos anchor hn w hR hphi mu

open Knot036.Harmonic


section
variable {σ τ : Type*} [AddCommGroup σ] [Module ℝ σ] [AddCommGroup τ] [Module ℝ τ]
  (p : Knot036.Excision.Piece σ τ)

private theorem closedSourceLift (y : p.X) (hi : Function.Injective p.J)
    (h : ∃ s, p.J (p.src s) = p.J y) : ∃ s, p.src s = y :=
  h.elim fun s hs => ⟨s, hi hs⟩

private theorem closedTargetRead (r : ModelRow p) (t : τ)
    (hv : ∀ s, inner ℝ (p.tgt t) (p.tgt (p.d s)) = 0)
    (f : Plane → Fibre)
    (h₁ : (r.T.adjoint (p.tgt t) : Plane → Fibre) =ᵐ[volume.restrict r.U] f)
    (h₂ : f =ᵐ[volume.restrict r.U] r.g t) :
    ∀ z ∈ r.U, reverseOp r.A r.B (r.g t) z = 0 := by
  have hz (y : p.X) : inner ℝ (p.tgt t) (p.D y) = 0 := by
    have hc : Continuous (fun a : p.X => inner ℝ (p.tgt t) (p.D a)) :=
      continuous_const.inner p.D.continuous
    have hd : range p.src ⊆ {a : p.X | inner ℝ (p.tgt t) (p.D a) = 0} := by
      rintro _ ⟨s, rfl⟩
      change inner ℝ (p.tgt t) (p.D (p.src s)) = 0
      rw [p.read s]
      exact hv s
    exact closure_minimal hd (isClosed_eq hc continuous_const) (p.source_dense y)
  exact nul_dual r.U r.A r.B r.localPair.opened r.localPair.smoothA r.localPair.smoothB
    (r.T.adjoint (p.tgt t)) (r.g t) ⟨r.target.smooth t, h₁.trans h₂⟩
    (target_nul r.localPair (p.tgt t) hz)
end

theorem kernel_core (x₀ : (piece).X) (hx : (piece).D x₀ = 0) :
    ∃ s, (piece).src s = x₀ := by
  have hr := k036_call (flat_kernel_read x d n S hS hAb pos anchor hn w hR hphi mu) [x₀, hx]
  have hs := k036_call (recover_source x d n S hS hAb pos anchor hn w hR hphi mu)
    [(piece).J x₀, hr]
  have hi := (flat_trace_index x d n S hS hAb pos anchor hn w hR hphi mu).2.2.1
  k036_bind (closedSourceLift (piece)) from_slots [x₀, hi, hs]

theorem coker_core (v : (piece).Y) (hv : ∀ x₀, inner ℝ v ((piece).D x₀) = 0) :
    ∃ t, (piece).tgt t = v := by
  have hr := k036_call (flat_coker_read x d n S hS hAb pos anchor hn w hR hphi mu) [v, hv]
  k036_bind (recover_target x d n S hS hAb pos anchor hn w hR hphi mu) from_slots [v, hr]

theorem target_read_equation (t : (CC).TargetCore)
    (hv : ∀ s, inner ℝ ((piece).tgt t) ((piece).tgt ((P) s)) = 0)
    (l : Label (A)) :
    let r := (grid) (l,0)
    ∀ z ∈ r.U, reverseOp r.A r.B ((rt) (patch (A) l) t) z = 0 := by
  let r := (grid) (l,0)
  let i := patch (A) l
  let R := flat_tgtRead x d n S hS hAb pos anchor hn w hR hphi mu i
  let v := (CC).targetInsertion 0 t
  have hrr := synthesis_adj_read ((A).domain i) ((A).domain_open i) R v
  have ht := k036_call (flat_tgt_read x d n S hS hAb pos anchor hn w hR hphi mu) [i, t]
  k036_bind (closedTargetRead (piece)) from_slots [r, t, hv, (R v : Plane → Fibre), hrr, ht]

#print axioms kernel_core
#print axioms coker_core
#print axioms target_read_equation
end Knot036.Clear
end
