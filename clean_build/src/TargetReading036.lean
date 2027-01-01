import LineField036
import TraceSlots036
import Helmholtz036
import ClosedTargetValues
import FlatClosedTargetValues036

set_option linter.unusedSectionVars false
noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3650000
set_option debug.skipKernelTC false
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 18000

open Set Filter Topology MeasureTheory Function
open scoped Topology ContDiff

namespace Knot036.Coh
open Knot036.Chart Knot036.Trivial Knot036.Clear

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
local notation "N" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "R₀" => (clearTensor x d n S hS hAb pos anchor hn w hR).ordered 0
local notation "R₂" => (clearTensor x d n S hS hAb pos anchor hn w hR).alternating 2
local notation "H" => P030ExactHodge.originalSelectedHodge x d n S hS hAb anchor hn w.Q


open NativeFiniteJets NativeInvariantSmoothing
local notation "g" => w.Q.D8.metric

local notation "BL" => clearLaws x d n S hS hAb pos anchor hn w hR hphi mu
local notation "P" => Knot036.NativeGraph.plain (CC) (BL)
local notation "rt" => flat_tgtRows x d n S hS hAb pos anchor hn w hR hphi mu

open P043NativeChannelCores
attribute [local instance] P043OriginalCompletionInstances.nativeSourceComplete
  P043OriginalCompletionInstances.nativeTargetComplete
local notation "F0" => (fun j => NativeOrdered 4 0 ((F) j))
local notation "F2" => (fun j => NativeAlternating 4 2 ((F) j))
local notation "FT" => (fun j => (F0) j × (F2) j)
local notation "RT" => _root_.P038.NativeProductTransport.transport (A) F0 F2
  (R₀).toNativeLinearTransport (R₂).toNativeLinearTransport

open P039OriginalChannelDensity
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion


open Knot036.Coh Knot036.Clear Knot036.Gaussian Knot036.Cutoff
open NativeTargetJets NativeExteriorJets I13OriginalNormalizedConjugation
open KnotHolonomy.P007I13.GaugeTrace GG29Construction
open P053E28 P043ChannelMeasureTransport
open scoped RealInnerProductSpace
local notation "Bₐ" => (N).D28.native
local notation "R₁" => (clearTensor x d n S hS hAb pos anchor hn w hR).ordered 1
local notation "Sc" => (ActualNativeCores.Scalar (A) (F) (neutral (Bₐ)) (R₀))
local notation "Grad" => scalarGradient (Bₐ) (R₀) (R₁) w.Q.D7.laws
local notation "RFr" => P038Geometry.actualTangentFrameCLE (g)
local notation "HH" => P038Geometry.originalHalfDensity x d n S anchor hn w.Q
local notation "μ₀" i:arg => volume.restrict ((A).domain i)

local notation "Q₀" => zeroTwo (CC)
local notation "One" => (ActualNativeCores.Source (A) (F) (neutral (Bₐ)) (R₁))

private theorem cancel_target {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (R : Frame4) (p q : Y) (u v : NativeAlternating 4 2 Y)
    (h a : ℝ)
    (ha : a = h ^ 2 * (inner ℝ p q + (1/2 : ℝ) * ∑ k : Fin 2 → Fin 4,
      inner ℝ (u (fun j => R (unit (k j)))) (v (fun j => R (unit (k j))))))
    (hu : u = 0) :
    a = h ^ 2 * inner ℝ p q := by
  rw [ha,hu]
  simp

theorem target_reading (f : Sc) (s : One)
    (i : (A).Chart) (z : E4) (hz : z ∈ (A).domain i) :
    inner ℝ ((rt) i ((Q₀) f) z) ((rt) i ((P) s) z) =
      (HH) i z ^ 2 * inner ℝ (f.val i z Fin.elim0) (((P) s).1.val i z Fin.elim0) := by
  let t := (P) s
  let u : (FT) i := (f.val i z,0)
  let v : (FT) i := (t.1.val i z,t.2.val.val i z)
  have hu : (H).star i z u.2 = u.2 := map_zero _
  have hv : (H).star i z v.2 = v.2 := by k036_done t.2.property i z hz
  have he := target_slots x d n S hS hAb pos anchor hn w hR i z hz u v hu hv
  k036_done cancel_target ((RFr) i z) (u.1 Fin.elim0) (v.1 Fin.elim0) u.2 v.2
    ((HH) i z) _ he rfl

theorem pure_grad (f : Sc) :
    (P) ((Grad) f) = (Q₀) (((P) ((Grad) f)).1) := by
  have h := scalarGradient_read (Bₐ) (R₀) (R₁) w.Q.D7.laws f
  have ha := gradient_alt (Bₐ) (R₀) (R₁) f ((Grad) f) h (g)
  have ht := fun (i : (A).Chart) z hz => ha i z hz (native_torsion (A) (g) i z hz)
  k036_bind (plain_pure (CC) (BL) ((Grad) f)) from_slots [ht]

#print axioms target_reading
#print axioms pure_grad
end Knot036.Coh
end
